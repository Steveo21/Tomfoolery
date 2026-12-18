#!/usr/bin/env python3
"""macOS print-channel validation for Forcepoint DLP. Python 3.9+, no pip.

Quick start (use an approved test printer and synthetic documents):
  python3 dlp_print.py --self-test
  python3 dlp_print.py --list
  python3 dlp_print.py                 # preflight, no printing
  python3 dlp_print.py --execute       # sole home queue, else CUPS default
  python3 dlp_print.py --printer Home_Office --execute

No documents are submitted without --execute. With no explicit selection,
use the sole configured IPP queue or the configured default if ambiguous.
An unavailable or missing selection fails without prompting or rerouting.
Repeat --printer nearest first. --near LAT,LON instead uses the reported
printer-geo-location among eligible queues with coordinates. It measures
straight-line surface distance, not walking distance or floors.

This tests the CUPS lp print path. Use a dedicated folder (no recursion).
DOCX uses headless LibreOffice when installed, otherwise the text of simple
DOCX fixtures is rendered to PDF with macOS textutil and cupsfilter. Text
mode cannot preserve layout. Use prepared PDFs for exact rendering. There
is no GUI automation. macOS must already grant the runner access to the
folder, local network and debug log. The debug timestamps use Mac time.

Exit codes for live runs: 0 all jobs explicitly blocked, 1 at least one
explicit allow with otherwise complete coverage, 2 incomplete or error,
130 interrupted. Inspect the JSON for mixed outcomes. The queue status is
a snapshot and cannot prove delivery of paper. Never retry a timed-out
submission without checking the queue first.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import contextlib
import datetime as dt
import fcntl
import json
import math
import os
import re
import stat
import subprocess
import sys
import tempfile
import time
import unicodedata
import uuid
import xml.etree.ElementTree as ET
import zipfile
from dataclasses import dataclass, field
from pathlib import Path
from urllib.parse import unquote, urlsplit

DEFAULT_FOLDER = Path.home() / "Documents/AIQ Automated Tests/DLP Print Protocol"
DEFAULT_LOG = Path("/var/log/WebsenseEndpoint/dlpdebug.log")
REPORTS = Path.home() / "Library/Logs/AIQ-DLP-Print"
DIRECT = {".pdf", ".png", ".jpg", ".jpeg", ".tif", ".tiff", ".txt"}
BIN = Path("/usr/bin")


class Problem(Exception):
    """An actionable setup, print, or collection failure."""


class ToolTimeout(Problem):
    """An external command did not complete. Submission may have happened."""


def norm(s):
    return unicodedata.normalize("NFC", s).casefold()


def clean(s):
    return "".join(c if c.isprintable() else " " for c in str(s)).strip()


def info(s):
    print(clean(s), flush=True)


def timestamp():
    return dt.datetime.now().astimezone().isoformat(timespec="microseconds")


def call(tool, *args, timeout=10, ok=(0,), output=subprocess.PIPE):
    """Use system tools, fixed argument boundaries and bounded execution."""
    env = dict(os.environ, LC_ALL="C", LANG="C", LANGUAGE="C")
    for key in ("CUPS_SERVER", "LPDEST", "PRINTER"):
        env.pop(key, None)
    try:
        p = subprocess.run([str(BIN / tool), *map(str, args)], shell=False,
                           start_new_session=True,
                           stdin=subprocess.DEVNULL, stdout=output,
                           stderr=subprocess.PIPE, encoding="utf-8", errors="replace",
                           timeout=timeout, env=env)
    except subprocess.TimeoutExpired:
        raise ToolTimeout(f"{tool} timed out after {timeout}s") from None
    except OSError as e:
        raise Problem(f"Cannot start {tool} ({e})") from e
    if p.returncode not in ok:
        detail = clean(p.stderr)[:250] or f"exit code {p.returncode}"
        raise Problem(f"{tool} failed ({detail})")
    return p.stdout or ""


# --- Discovery and selection -------------------------------------------------

@dataclass
class Queue:
    name: str
    state: str = "unknown"
    accepts: bool = False
    location: str = ""
    device: str = ""
    uri: str = ""
    reason: str = ""
    distance: float | None = None


def local_queues(text):
    """Only positive CUPS status lines qualify. 'not accepting' must fail."""
    printers = {}
    current = None
    for line in text.splitlines():
        p = re.match(r"^printer\s+(\S+)\s+(.+)", line)
        a = re.match(r"^(\S+)\s+(not )?accepting requests\b", line)
        v = re.match(r"^device for (\S+):\s*(\S+)", line)
        if p:
            current = printers.setdefault(p[1], Queue(p[1]))
            status = p[2]
            if status.startswith("disabled"):
                current.state = "disabled"
            elif "enabled since" in status:
                current.state = "busy" if "now printing" in status else "enabled"
        elif a:
            printers.setdefault(a[1], Queue(a[1])).accepts = not a[2]
            current = None
        elif v:
            printers.setdefault(v[1], Queue(v[1])).device = v[2]
            current = None
        elif current and line.strip().startswith("Location:"):
            current.location = line.split(":", 1)[1].strip()
    return list(printers.values())


def ipp_uri(uri):
    try:
        u = urlsplit(uri)
        return (u.scheme in ("ipp", "ipps") and bool(u.hostname) and
                u.username is None and u.password is None and not u.fragment
                and (u.port is None or u.port > 0) and clean(uri) == uri
                and " " not in uri)
    except ValueError:
        return False


def browse(scheme):
    out = call("ippfind", "-T", "3", f"_{scheme}._tcp", "--print-name", "--print",
               timeout=8, ok=(0, 1))
    lines = out.splitlines()
    pairs = set()
    for i, uri in enumerate(lines):
        if i and uri.startswith(scheme + "://") and ipp_uri(uri):
            name = lines[i - 1]
            if name and clean(name) == name and not ipp_uri(name):
                pairs.add((name, uri))
    return pairs


def resolve_device(device, services):
    """Match the actual DNS-SD service instance, never a guessed queue name."""
    try:
        d = urlsplit(device)
    except ValueError:
        return ""
    if d.scheme not in ("dnssd", "ipp", "ipps") or d.username is not None:
        return ""
    match = re.fullmatch(r"(.+)\._(ipps?)\._tcp\.local\.?(?::\d+)?",
                         unquote(d.netloc), re.I)
    if match:
        scheme = match[2].lower()
        if d.scheme == "ipps" and scheme != "ipps":
            return ""
        candidates = {uri for name, uri in services if norm(name) == norm(match[1])
                      and uri.startswith(scheme + "://")}
        return next(iter(candidates)) if len(candidates) == 1 else ""
    return device if ipp_uri(device) and "._tcp." not in d.netloc.lower() else ""


def inventory(list_all=False):
    try:
        queues = local_queues(call("lpstat", "-l", "-p", "-a", "-v"))
    except Problem as e:
        if not list_all:
            raise
        queues = []
        info(f"CUPS inventory unavailable. {e}")
    services = set()
    # A static queue already has a URI. Avoid waiting on unrelated multicast.
    schemes = {"ipp", "ipps"} if list_all else {
        m[1].lower() for q in queues
        if (m := re.search(r"\._(ipps?)\._tcp\.", q.device, re.I))
    }
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
        tasks = [pool.submit(browse, s) for s in sorted(schemes)]
        for future in tasks:
            try:
                services.update(future.result())
            except Problem as e:
                info(f"Bonjour discovery warning. {e}")
    for q in queues:
        q.uri = resolve_device(q.device, services)
        if q.state not in ("enabled", "busy"):
            q.reason = f"queue {q.state}"
        elif not q.accepts:
            q.reason = "queue declining requests or status unavailable"
        elif not q.uri:
            q.reason = "no unambiguous IPP/IPPS endpoint"
    return queues, services


# An IPP read, never a Print-Job operation. All documents go through lp.
PROBE = """{
  NAME "Print preflight"
  OPERATION Get-Printer-Attributes
  GROUP operation-attributes-tag
  ATTR charset attributes-charset utf-8
  ATTR language attributes-natural-language en
  ATTR uri printer-uri $uri
  ATTR keyword requested-attributes printer-state,printer-is-accepting-jobs,printer-state-reasons,printer-geo-location,printer-location
  STATUS successful-ok
  STATUS successful-ok-ignored-or-substituted-attributes
  EXPECT printer-is-accepting-jobs OF-TYPE boolean WITH-VALUE true
  EXPECT printer-state OF-TYPE enum WITH-VALUE <5
}
"""


def coords(value):
    try:
        lat, lon = map(float, value.split(","))
        if -90 <= lat <= 90 and -180 <= lon <= 180:
            return lat, lon
    except ValueError:
        pass
    raise argparse.ArgumentTypeError("expected latitude,longitude in decimal degrees")


def meters(origin, geo):
    if not geo.lower().startswith("geo:"):
        return None
    try:
        dest = coords(",".join(geo[4:].split(";")[0].split(",")[:2]))
    except argparse.ArgumentTypeError:
        return None
    a, b, c, d = map(math.radians, (*origin, *dest))
    h = math.sin((c - a) / 2)**2 + math.cos(a) * math.cos(c) * math.sin((d - b) / 2)**2
    return 12742000 * math.asin(math.sqrt(min(1.0, h)))


def probe(q, spec, near):
    try:
        text = call("ipptool", "-T", "4", "-t", "-v", q.uri, spec, timeout=8)
    except Problem as e:
        q.reason = f"IPP readiness check failed ({e})"
        return
    attrs = dict(re.findall(r"(?m)^\s*(printer-[\w-]+)\s+\([^)]+\)\s*=\s*([^\r\n]*)", text))
    reasons = re.split(r"[,\s]+", attrs.get("printer-state-reasons", "").lower())
    faults = ("offline", "paused", "shutdown", "media-empty", "media-jam",
              "cover-open", "door-open", "toner-empty", "output-area-full",
              "spool-area-full", "stopped-partly", "connecting-to-device")
    bad = [s for s in reasons if s.endswith("-error") or s.startswith(faults)]
    if bad:
        q.reason = ", ".join(bad)
    if near is not None:
        q.distance = meters(near, attrs.get("printer-geo-location", "").strip('" '))
        if q.distance is None and not q.reason:
            q.reason = "no usable printer coordinates"


def home_queue(queues):
    # Count configured IPP printers even if offline. Never promote a different
    # printer merely because the intended one stopped answering Bonjour.
    eligible = [q for q in queues if q.device.lower().startswith(("ipp://", "ipps://"))
                or (q.device.lower().startswith("dnssd://")
                    and re.search(r"\._ipps?\._tcp\.", q.device, re.I))]
    if len(eligible) == 1:
        return eligible[0].name
    if not eligible:
        raise Problem("No configured IPP queue. Add the home printer in Printers & Scanners.")
    default = call("lpstat", "-d").strip()
    for q in eligible:
        if norm(default) == norm(f"system default destination: {q.name}"):
            return q.name
    raise Problem("Multiple IPP queues and no matching default. Pin one with --printer NAME.")


def select_queue(queues, names, location, near, spec):
    if not names and not location and near is None:
        names = [home_queue(queues)]
    order = {norm(name): i for i, name in reversed(list(enumerate(names)))}
    for name in names:
        if not any(norm(q.name) == norm(name) for q in queues):
            info(f"Queue not configured on this Mac: {name}")
    selected = [q for q in queues if (not names or norm(q.name) in order)
                and (not location or norm(location) == norm(q.location))]
    candidates = [q for q in selected if not q.reason]
    spec.write_text(PROBE, encoding="utf-8")
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        futures = [pool.submit(probe, q, spec, near) for q in candidates]
        for f in futures:
            f.result()
    for q in selected:
        place = f" | {q.location}" if q.location else ""
        distance = f" | {q.distance:.0f} m" if q.distance is not None else ""
        info(f"  {q.name}{place}{distance} | {q.reason or 'ready'}")
    ready = [q for q in candidates if not q.reason]
    if not ready:
        raise Problem("No selected IPP queue is ready. Check --list, the printer and its permissions.")
    return min(ready, key=lambda q: (q.distance or 0, order.get(norm(q.name), 0),
                                     q.state == "busy", not q.uri.startswith("ipps:"), norm(q.name)))


# --- Read-only Forcepoint evidence -------------------------------------------

HEADER = re.compile(
    r"^\s*\[(\d{4}-\d\d-\d\d[ T]\d\d:\d\d:\d\d(?:[.,]\d{1,6})?)\]"
    r".*?\[(PE|Endpoint) analysis\]\s+printer\b(.*)$", re.I)
SPOOL = re.compile(r"(?:^|,\s*)file\s*:\s*(?:/private)?/var/spool/cups/d(\d{1,10})-\d+\b", re.I)
TAG = re.compile(r"^AIQ-[a-f0-9]{12}-\d{4,}--", re.I)
TOKEN = r"([a-zA-Z][a-zA-Z0-9_-]*)(?=\s*(?:,|$))"
ACTIONS = {
    "PEI_BLOCK": "BLOCKED", "BLOCK": "BLOCKED", "BLOCKED": "BLOCKED",
    "PEI_ALLOW": "ALLOWED", "ALLOW": "ALLOWED", "ALLOWED": "ALLOWED",
    "PEI_PERMIT": "ALLOWED", "PERMIT": "ALLOWED", "PERMITTED": "ALLOWED",
}


@dataclass(frozen=True)
class Event:
    when: dt.datetime
    source: str
    document: str
    job_id: int | None
    action: str


def parse_event(line):
    """Extract only the two printer records observed in the v26 log sample."""
    m = HEADER.match(line)
    if not m:
        return None
    try:
        when = dt.datetime.fromisoformat(m[1].replace(",", "."))
    except ValueError:
        return None
    source, fields = m[2].lower(), m[3].strip()
    if source == "pe":
        # result:0 is a processing status. Only action carries the decision.
        doc = re.search(r"(?:^|,\s*)docname\s*:\s*(.*?)(?=,\s*(?:result|action)\s*:)", fields, re.I)
        action = re.search(r",\s*action\s*:\s*" + TOKEN, fields, re.I)
        spool = SPOOL.search(fields)
    else:
        doc = re.search(r"(?:^|,\s*)doc\s*:\s*(.*?)(?=,\s*time\s*:|$)", fields, re.I)
        action = re.match(r"result\s*:\s*" + TOKEN, fields, re.I)
        spool = None
    if not doc or not action:
        return None
    name = doc[1].strip().strip('"')
    name = re.sub(r"^(?:Microsoft Word|Word|Pages|Preview)\s+[-–]\s+", "", name, flags=re.I)
    return Event(when, source, name.rsplit("/", 1)[-1],
                 int(spool[1]) if spool else None, action[1].upper())


@dataclass
class Job:
    name: str
    title: str
    renderer: str
    status: str = "NOT_SUBMITTED"
    job_id: int | None = None
    started: dt.datetime | None = None
    queue_state: str = "unknown"
    error: str = ""
    evidence: dict = field(default_factory=dict)

    @property
    def verdict(self):
        decisions = {ACTIONS[e["action"]] for e in self.evidence.values()
                     if e["action"] in ACTIONS}
        if len(decisions) > 1:
            return "CONFLICT"
        return next(iter(decisions), "UNKNOWN")

    def record(self):
        return dict(file=self.name, title=self.title, renderer=self.renderer,
                    submission=self.status, cups_job_id=self.job_id,
                    submitted_at=self.started.isoformat() if self.started else None,
                    queue_snapshot=self.queue_state, verdict=self.verdict,
                    evidence=list(self.evidence.values()), error=self.error or None)


class Correlator:
    """Index each job once. Never credit an event with a different spool ID."""
    def __init__(self, jobs, by_name=False):
        self.ids = {}
        self.tags = {}
        self.names = {}
        self.by_name = by_name
        self.weak = 0
        for j in jobs:
            for alias in {norm(j.name), norm(Path(j.name).stem)}:
                self.names[alias] = j if alias not in self.names else None

    def register(self, j):
        if j.job_id is not None:
            self.ids[j.job_id] = j
        self.tags[norm(TAG.match(j.title)[0])] = j

    def consume(self, line):
        event = parse_event(line)
        if event is None:
            return
        tag = TAG.match(event.document)
        if event.job_id is not None:
            j = self.ids.get(event.job_id)
            if not j or (tag and self.tags.get(norm(tag[0])) is not j):
                return
            via = "cups-spool-id"
        elif tag:
            j = self.tags.get(norm(tag[0]))
            via = "run-title"
        else:
            j = self.names.get(norm(event.document))
            via = "filename-only"
        if not j or not j.started:
            return
        # Tolerate timestamp rounding to seconds. Byte offset excludes past runs.
        if not j.started.replace(microsecond=0) <= event.when <= dt.datetime.now() + dt.timedelta(seconds=1):
            return
        if via == "filename-only" and not self.by_name:
            self.weak += 1
            return
        # A second record corroborates a decision, never an extra document.
        key = (event.source, event.action, via)
        j.evidence.setdefault(key, dict(time=event.when.isoformat(), source=event.source,
                                        action=event.action, matched_by=via))


class LogTail:
    """Follow only new bytes. Handle partial writes, renames and copy-truncate."""
    LIMIT = 256 * 1024

    def __init__(self, path, consume, warnings):
        self.path, self.consume, self.warnings = path, consume, warnings
        self.pending = b""
        self.checkpoint = b""
        self.f = None
        self.wrapped = b""

    def _open(self):
        if not stat.S_ISREG(self.path.stat().st_mode):
            raise Problem(f"Expected a regular debug log at {self.path}")
        return self.path.open("rb", buffering=0)

    def __enter__(self):
        self.f = self._open()
        self.f.seek(0, os.SEEK_END)
        self._remember()
        return self

    def __exit__(self, *exc):
        self.f.close()

    def _remember(self):
        pos = self.f.tell()
        self.checkpoint = os.pread(self.f.fileno(), min(64, pos), max(0, pos - 64))

    def _line(self, raw):
        # Some saved logs wrap the PE row before the action. Never combine
        # two timestamped records or attribute a separate notification.
        raw = raw.rstrip(b"\r")
        if self.wrapped:
            if not raw.lstrip().startswith(b"["):
                raw = self.wrapped + raw
            self.wrapped = b""
        lower = raw.lower()
        if b"printer" not in lower:
            return
        if b"[pe analysis]" in lower and b"action:" not in lower and len(raw) < self.LIMIT:
            self.wrapped = raw
        self.consume(raw.decode("utf-8", "replace"))

    def _flush(self):
        if self.pending:
            self._line(self.pending)
        self.wrapped = self.pending = b""

    def _drain(self):
        end = os.fstat(self.f.fileno()).st_size
        pos = self.f.tell()
        n = len(self.checkpoint)
        if end < pos or (n and os.pread(self.f.fileno(), n, pos - n) != self.checkpoint):
            self.warnings.add("Debug log truncated. Some events may have been lost.")
            self.wrapped = self.pending = b""
            self.f.seek(0)
        while self.f.tell() < end:
            data = self.f.read(min(65536, end - self.f.tell()))
            if not data:
                break
            rows = (self.pending + data).split(b"\n")
            self.pending = rows.pop()
            if len(self.pending) > self.LIMIT:
                self.pending = b""
                self.warnings.add("Skipped an oversized debug log record.")
            for row in rows:
                self._line(row)
        self._remember()

    def poll(self, final=False):
        self._drain()
        try:
            new = self.path.stat()
        except FileNotFoundError:
            if final:
                self.warnings.add("Log path disappeared before collection finished.")
            return
        if not os.path.samestat(new, os.fstat(self.f.fileno())):
            replacement = self._open()
            self._flush()
            self.f.close()
            self.f = replacement
            self.checkpoint = b""
            self.warnings.add("Debug log rotated. Followed the replacement file.")
            self._drain()
        if final:
            self._flush()


# --- Noninteractive document preparation and printing ------------------------

SOFFICE = Path("/Applications/LibreOffice.app/Contents/MacOS/soffice")
CUPSFILTER = Path("/usr/sbin/cupsfilter")


def inputs(folder, only):
    folder = folder.expanduser().absolute()
    if not folder.is_dir():
        raise Problem(f"Test folder missing or inaccessible: {folder}")
    script = Path(__file__).absolute()
    paths = sorted((p for p in folder.iterdir() if p != script
                    and not p.name.startswith((".", "~$")) and not p.is_dir()),
                   key=lambda p: (norm(p.name), p.name))
    if only:
        missing = set(only) - {p.name for p in paths}
        if missing:
            raise Problem("File(s) absent from test folder: " + ", ".join(sorted(missing)))
        paths = [p for p in paths if p.name in only]
    if not paths:
        raise Problem(f"No test documents in {folder}")
    return paths


def check_pdf(path):
    if not path.is_file():
        raise Problem("No PDF was produced")
    with path.open("rb") as f:
        if b"%PDF-" not in f.read(1024):
            raise Problem("Invalid PDF header")
        f.seek(max(0, path.stat().st_size - 4096))
        if b"%%EOF" not in f.read():
            raise Problem("Incomplete PDF")


def text_pdf(source, target):
    """Render a plain text fixture through the Mac's local CUPS filter."""
    if not os.access(CUPSFILTER, os.X_OK):
        raise Problem("No macOS cupsfilter. Supply a PDF or use headless LibreOffice for DOCX.")
    with target.open("xb") as output:
        call(CUPSFILTER, "-i", "text/plain", "-m", "application/pdf", source,
             output=output, timeout=30)
    check_pdf(target)


def needs_full_renderer(archive):
    """Ignore the empty footnote separators that Word adds to simple files."""
    for item in archive.infolist():
        name = item.filename.lower()
        if name.startswith(("word/media/", "word/embeddings/", "word/charts/", "word/diagrams/")):
            return True
        if name.startswith(("word/header", "word/footer", "word/footnotes", "word/endnotes")):
            if item.file_size > 1024 * 1024:
                return True
            tree = ET.fromstring(archive.read(item))
            for element in tree.iter():
                if element.tag.rsplit("}", 1)[-1] in ("t", "instrText", "drawing", "pict", "object"):
                    return True
    return False


def prepare(path, j, tmp, docx):
    if path.is_symlink() or not path.is_file():
        raise Problem("Not a regular, non-symlink file")
    if not path.stat().st_size or not os.access(path, os.R_OK):
        raise Problem("Empty or unreadable document")
    if clean(path.name) != path.name:
        raise Problem("Control characters or leading/trailing whitespace in filename")
    ext = path.suffix.lower()
    if ext in DIRECT:
        if ext == ".pdf":
            check_pdf(path)
        return path
    if ext != ".docx" or docx == "skip":
        raise Problem("Unsupported or excluded format. Supply a PDF.")
    tmp.mkdir(mode=0o700)
    with zipfile.ZipFile(path) as archive:
        parts = {part.lower() for part in archive.namelist()}
        if "word/document.xml" not in parts or "word/vbaproject.bin" in parts:
            raise Problem("Not a standard macro-free DOCX")
        if sum(i.file_size for i in archive.infolist()) > 128 * 1024**2:
            raise Problem("DOCX exceeds the 128 MiB expanded fixture limit")
        use_office = docx == "libreoffice" or (docx == "auto" and os.access(SOFFICE, os.X_OK))
        if not use_office and needs_full_renderer(archive):
            raise Problem("Rich DOCX needs headless LibreOffice or an exported PDF")
    if use_office:
        j.renderer = "LibreOffice PDF"
        pdf = tmp / (path.stem + ".pdf")
        call(SOFFICE, "-env:UserInstallation=" + (tmp / "profile").as_uri(),
             "--headless", "--norestore", "--convert-to", "pdf:writer_pdf_Export",
             "--outdir", tmp, path, timeout=90)
        check_pdf(pdf)
        return pdf
    j.renderer = "DOCX text only -> PDF"
    plain, pdf = tmp / "body.txt", tmp / "body.pdf"
    call("textutil", "-convert", "txt", "-noload", "-encoding", "UTF-8",
         "-output", plain, path, timeout=30)
    if not plain.read_text(encoding="utf-8-sig").strip():
        raise Problem("No printable text extracted")
    text_pdf(plain, pdf)
    return pdf


def prepare_batch(paths, run, tmp, mode):
    jobs, ready = [], []
    for i, path in enumerate(paths, 1):
        tag = f"AIQ-{run}-{i:04d}--"
        title = tag + path.name.encode("utf-8", errors="replace")[:220].decode("utf-8", "ignore")
        j = Job(path.name, title, "direct")
        jobs.append(j)
        try:
            source = prepare(path, j, tmp / str(i), mode)
            ready.append((j, source))
            info(f"  {j.name} | {j.renderer}")
        except (OSError, Problem, ValueError, zipfile.BadZipFile, ET.ParseError, RuntimeError) as e:
            j.status, j.error = "SKIPPED", clean(e)
            info(f"  {j.name} | skipped | {j.error}")
    return jobs, ready


def submit(queue, j, source):
    j.started = dt.datetime.now()
    j.status = "UNCERTAIN"
    try:
        output = call("lp", "-d", queue, "-n", "1", "-t", j.title,
                      "--", source, timeout=30)
    except Problem as e:
        j.error = str(e)
        if not isinstance(e, ToolTimeout):
            j.status = "SUBMISSION_ERROR"
        return
    # Match precisely even with hyphens in a printer name.
    found = re.search(r"(?:^|\s)" + re.escape(queue) + r"-(\d{1,10})(?=\s|$)", output, re.I)
    if found:
        j.job_id = int(found[1])
        j.status = "SUBMITTED"
    else:
        j.error = "lp returned success without a recognizable job ID. Check the queue."


def queue_snapshot(queue, jobs, warnings):
    """Two batch queries, regardless of how many files were submitted."""
    states = {}
    for which, state in (("completed", "closed-or-canceled"), ("not-completed", "active")):
        try:
            out = call("lpstat", "-W", which, "-o", queue, timeout=6)
        except Problem as e:
            warnings.add(f"Queue status unavailable ({e})")
            return
        for job_id in re.findall(r"^" + re.escape(queue) + r"-(\d+)\s", out, re.I | re.M):
            states[int(job_id)] = state
    for j in jobs:
        if j.job_id is not None:
            j.queue_state = states.get(j.job_id, "not-listed")


def collect(tail, jobs, wait):
    """Use one deadline after the last submission, not one timeout per file."""
    deadline = time.monotonic() + wait
    settled = None
    while True:
        tail.poll()
        now = time.monotonic()
        if all(j.verdict != "UNKNOWN" for j in jobs):
            if settled is None:
                settled = now
            if now - settled >= 2:
                break
        left = deadline - now
        if left <= 0:
            break
        time.sleep(min(0.25, left))


# --- Reporting and runner ----------------------------------------------------

def summarize(jobs):
    sent = [j for j in jobs if j.status == "SUBMITTED"]
    counts = {k.lower(): sum(j.verdict == k for j in sent)
              for k in ("BLOCKED", "ALLOWED", "UNKNOWN", "CONFLICT")}
    counts.update(total_files=len(jobs), submitted=len(sent),
                  skipped=sum(j.status == "SKIPPED" for j in jobs),
                  submission_errors=sum(j.status == "SUBMISSION_ERROR" for j in jobs),
                  uncertain=sum(j.status == "UNCERTAIN" for j in jobs))
    return counts


def result_code(counts):
    if (not counts["submitted"] or counts["submitted"] != counts["total_files"]
            or counts["unknown"] or counts["conflict"]):
        return 2
    return 1 if counts["allowed"] else 0


def show_results(jobs, counts):
    info("\nForcepoint print results")
    for j in jobs:
        key = f"CUPS {j.job_id}" if j.job_id is not None else j.status
        actions = sorted({e["action"] for e in j.evidence.values()})
        detail = j.error or ", ".join(actions) or "no verified action"
        result = j.verdict if j.started else "NOT TESTED"
        info(f"  {j.name} | {key} | {result} | {detail}")
    if counts["submitted"]:
        info(f'{counts["blocked"]}/{counts["submitted"]} blocked during this iteration '
             f'({counts["total_files"]} files selected)')
    else:
        info("No confirmed CUPS job IDs. No block rate available.")
    for status, label in (("ALLOWED", "Explicitly allowed"), ("UNKNOWN", "No confirmed verdict"),
                          ("CONFLICT", "Conflicting evidence")):
        names = [j.name for j in jobs if j.status == "SUBMITTED" and j.verdict == status]
        if names or status == "ALLOWED":
            info(f"{label}: {', '.join(names) or 'none'}")
    omitted = [j.name for j in jobs if j.status != "SUBMITTED"]
    if omitted:
        info(f"Excluded from the submitted count: {', '.join(omitted)}")


@contextlib.contextmanager
def live_report(folder, run):
    """Lock overlapping unattended runs and keep JSON private."""
    folder = folder.expanduser().absolute()
    folder.mkdir(mode=0o700, parents=True, exist_ok=True)
    fd = os.open(folder / ".print.lock", os.O_RDWR | os.O_CREAT | os.O_NOFOLLOW, 0o600)
    try:
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise Problem("Another print run is active in this results directory.") from None
        path = folder / f"print-{dt.datetime.now():%Y%m%d-%H%M%S}-{run}.json"
        with path.open("x", encoding="utf-8") as f:
            os.fchmod(f.fileno(), 0o600)
        yield path
    finally:
        os.close(fd)


def save_report(path, data, jobs, warnings):
    data["documents"] = [j.record() for j in jobs]
    data["summary"] = summarize(jobs)
    data["warnings"] = sorted(warnings)
    if path is None:
        return
    with tempfile.NamedTemporaryFile("w", encoding="utf-8", dir=path.parent, delete=False) as f:
        tmp = Path(f.name)
        try:
            json.dump(data, f, ensure_ascii=True, indent=2, allow_nan=False)
            f.write("\n")
            f.flush()
            os.replace(tmp, path)
        finally:
            tmp.unlink(missing_ok=True)


def print_batch(args, queue, jobs, ready, log, warnings, checkpoint):
    corr = Correlator(jobs, args.match_name)
    with LogTail(log, corr.consume, warnings) as tail:
        checkpoint()
        for j, source in ready:
            tail.poll()
            submit(queue.name, j, source)
            corr.register(j)
            info(f"  {j.name} | {j.status} | {j.job_id if j.job_id is not None else j.error}")
            tail.poll()
        checkpoint()
        active = [j for j, _ in ready]
        if any(j.status in ("SUBMITTED", "UNCERTAIN") for j in active):
            collect(tail, [j for j in active if j.status != "SUBMISSION_ERROR"], args.wait)
            queue_snapshot(queue.name, jobs, warnings)
        tail.poll(final=True)
    if corr.weak:
        warnings.add(f"Ignored {corr.weak} filename-only record(s) without a CUPS ID or run tag.")
    if args.match_name:
        warnings.add("Filename-only matching enabled. Concurrent same-name jobs can be misattributed.")


def run(args, run_id, report):
    jobs, warnings = [], set()
    data = dict(run_id=run_id, mode="execute" if args.execute else "preflight",
                started_at=timestamp(), printer=None, finished_at=None, exit_code=None)

    def checkpoint():
        save_report(report, data, jobs, warnings)

    code = 2
    try:
        checkpoint()
        log = args.log.expanduser().absolute()
        paths = inputs(args.directory, args.file)
        if not stat.S_ISREG(log.stat().st_mode):
            raise Problem(f"Expected a regular debug log at {log}")
        with log.open("rb"):
            pass
        for tool in ("lpstat", "lp", "ipptool"):
            if not os.access(BIN / tool, os.X_OK):
                raise Problem(f"Missing required macOS tool: {BIN / tool}")
        with tempfile.TemporaryDirectory(prefix="aiq-print-") as tmp:
            work = Path(tmp)
            info(f"Test folder: {paths[0].parent}")
            jobs, ready = prepare_batch(paths, run_id, work, args.docx)
            if not ready:
                raise Problem("No printable test documents.")
            info("Checking configured queues and Bonjour services...")
            queues, services = inventory()
            info(f"{len(queues)} configured queue(s), {len(services)} Bonjour service(s)")
            q = select_queue(queues, args.printer, args.location, args.near, work / "check.test")
            data.update(printer=q.name, location=q.location, distance_m=q.distance,
                        protocol=urlsplit(q.uri).scheme)
            info(f"Selected printer: {q.name}")
            if args.execute:
                print_batch(args, q, jobs, ready, log, warnings, checkpoint)
                code = result_code(summarize(jobs))
            else:
                info(f"Preflight only. {len(ready)}/{len(jobs)} ready. No jobs submitted.")
                code = 0 if len(ready) == len(jobs) else 2
    except (OSError, Problem) as e:
        data["error"] = clean(e)
        info(f"Stopped: {e}")
    except KeyboardInterrupt:
        code = 130
        data["error"] = "Interrupted. Check the queue before running again."
        info(data["error"])
    data.update(exit_code=code, finished_at=timestamp())
    if args.execute and jobs:
        show_results(jobs, summarize(jobs))
    for warning in sorted(warnings):
        info(f"Warning: {warning}")
    checkpoint()
    if report:
        info(f"JSON: {report}")
    return code


def show_printers():
    queues, services = inventory(list_all=True)
    info("Configured macOS queues")
    for q in queues:
        info(f"  {q.name} | {q.location or 'location unset'} | "
             f"{q.reason or 'accepting, IPP check pending'}")
    info("Bonjour services (discovery only)")
    for name, uri in sorted(services):
        info(f"  {name} | {uri.split('?', 1)[0]}")
    try:
        info(f"Automatic home selection: {home_queue(queues)}")
    except Problem as e:
        info(e)
    return 0 if queues else 2


def options(argv):
    p = argparse.ArgumentParser(description="Unattended macOS CUPS / Forcepoint DLP validation",
                                allow_abbrev=False, epilog=__doc__,
                                formatter_class=argparse.RawDescriptionHelpFormatter)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--execute", action="store_true", help="submit one copy per prepared file")
    mode.add_argument("--dry-run", action="store_true", help="check readiness without printing (default)")
    mode.add_argument("--list", action="store_true", help="list queues and Bonjour services only")
    mode.add_argument("--self-test", action="store_true", help="offline simulated run without a real printer")
    p.add_argument("--printer", "-p", action="append", default=[], metavar="QUEUE",
                   help="pin to a CUPS queue, repeat to allow alternatives in proximity order")
    p.add_argument("--location", help="restrict to an exact configured location, case-insensitive")
    p.add_argument("--near", type=coords, metavar="LAT,LON",
                   help="rank only queues with IPP coordinates, within any supplied restrictions")
    p.add_argument("--directory", "--dir", type=Path, default=DEFAULT_FOLDER,
                   help=f"top-level test files (default: {DEFAULT_FOLDER})")
    p.add_argument("--file", action="append", default=[], metavar="BASENAME",
                   help="restrict the run to this filename in the folder, repeat as needed")
    p.add_argument("--docx", choices=("auto", "libreoffice", "text", "skip"), default="auto",
                   help="DOCX rendering (auto uses installed LibreOffice or simple text mode)")
    p.add_argument("--log", type=Path, default=DEFAULT_LOG, help=f"read-only log (default: {DEFAULT_LOG})")
    p.add_argument("--wait", type=float, default=60, metavar="SECONDS",
                   help="maximum collection time after final submission (default: 60)")
    p.add_argument("--match-name", action="store_true",
                   help="also accept exact unique filenames without spool ID or run tag (weaker)")
    p.add_argument("--results", type=Path, default=REPORTS,
                   help=f"directory for one JSON report per live run (default: {REPORTS})")
    a = p.parse_args(argv)
    if not 0 <= a.wait <= 3600:
        p.error("--wait must be between 0 and 3600 seconds")
    if a.location is not None and not a.location.strip():
        p.error("--location requires a nonempty location")
    if any(not s.strip() for s in a.printer):
        p.error("--printer requires a queue name")
    return a


def self_test():
    """Drive the real runner against synthetic files and simulated subprocesses."""
    import io
    from unittest.mock import patch

    def check(value, message):
        if not value:
            raise Problem("Self-test failed: " + message)

    with tempfile.TemporaryDirectory(prefix="aiq-test-") as d:
        base = Path(d)
        folder, log = base / "fixtures", base / "debug.log"
        folder.mkdir()
        log.touch()
        for name in ("01.txt", "02.txt", "03.txt"):
            (folder / name).write_text("Synthetic print fixture\n", encoding="utf-8")
        example = ("[2026-12-17 10:21:52.085168] [579] [0x238B] [INFO:engine.c:8152] "
                   "[PE analysis] printer cid:9, sid:19, app:Word, file:/private/var/spool/cups/d00017-001, "
                   "format:application/pdf, docname:Microsoft Word - 17_ITIN.docx, result:0, "
                   "action:PEI_BLOCK, audited:1, time:328 ms")
        event = parse_event(example)
        check(event and (event.document, event.action, event.job_id) ==
              ("17_ITIN.docx", "PEI_BLOCK", 17), "sample parser")
        check(parse_event(example.replace("printer cid", "email cid")) is None, "channel filter")
        log.write_text(example + "\n", encoding="utf-8")
        inventory_text = ("printer Home_HP is idle.  enabled since yesterday\n"
                          "\tLocation: Den\nHome_HP accepting requests since yesterday\n"
                          "device for Home_HP: dnssd://Home%20HP._ipps._tcp.local./?uuid=1234\n")
        denied = local_queues(inventory_text.replace("HP accepting", "HP not accepting"))[0]
        check(not denied.accepts, "negative queue acceptance")
        counter = []

        def simulated(tool, *args, **kwargs):
            if tool == "lpstat":
                return inventory_text if "-p" in args else ""
            if tool == "ippfind":
                return "Home HP\nipps://printer.local:631/ipp/print\n" if "_ipps._tcp" in args else ""
            if tool == "ipptool":
                return "printer-state-reasons (keyword) = none\n"
            if tool != "lp":
                raise AssertionError("Unexpected command in self-test")
            title = args[args.index("-t") + 1]
            counter.append(title)
            n = 16 + len(counter)
            now = dt.datetime.now().isoformat(sep=" ", timespec="microseconds")
            with log.open("a", encoding="utf-8") as f:
                if n == 17:
                    f.write(example.replace("2026-12-17 10:21:52.085168", now) + "\n")
                if n in (17, 18):
                    action = "BLOCK" if n == 17 else "ALLOW"
                    f.write(f"[{now}] [Endpoint analysis] printer result:{action}, pid:1, "
                            f"uid:501, app:lp, doc:{title}, time:1 ms\n")
                if n == 19:
                    f.write(f"[{now}] [Endpoint analysis] printer result:UNRECOGNIZED, "
                            f"doc:{title}, time:1 ms\n")
            return f"request id is Home_HP-{n} (1 file(s))\n"

        args = options(["--directory", str(folder), "--log", str(log), "--wait", "0"])
        report = base / "sample.json"
        with patch(__name__ + ".call", simulated), patch("os.access", return_value=True), \
                contextlib.redirect_stdout(io.StringIO()):
            check(run(args, "123456abcdef", None) == 0 and not counter, "preflight")
            args.execute = True
            check(run(args, "123456abcdef", report) == 2, "incomplete outcome")
        data = json.loads(report.read_text(encoding="utf-8"))
        check(len(counter) == 3 and data["printer"] == "Home_HP", "one submission per file")
        check([j["verdict"] for j in data["documents"]] ==
              ["BLOCKED", "ALLOWED", "UNKNOWN"], "per-job decisions")
        check(data["summary"]["blocked"] == 1, "deduplication")
    info("Self-test passed. Three simulated submissions, one blocked, one allowed, one unknown.")
    info("No network, real printer or Forcepoint log was used.")
    return 0


def main(argv=None):
    args = options(argv)
    try:
        if args.self_test:
            return self_test()
        if sys.platform != "darwin":
            raise Problem("Live runs and discovery require macOS. Use --self-test for offline checks.")
        if args.list:
            return show_printers()
        run_id = uuid.uuid4().hex[:12]
        if not args.execute:
            return run(args, run_id, None)
        with live_report(args.results, run_id) as report:
            return run(args, run_id, report)
    except (OSError, Problem) as e:
        info(f"Error: {e}")
        return 2
    except KeyboardInterrupt:
        return 130


if __name__ == "__main__":
    sys.exit(main())

