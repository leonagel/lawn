"""Check a Lean draft against `lawn` and collect its messages.

A draft defines `Draft.theory`. To read the checked theory back, the checker
appends `#lawn_export Draft.theory` and parses its `LAWN-EXPORT` message. That
line is the checker's, so its messages are not shown as the draft's.
"""

from __future__ import annotations

import hashlib
import json
import subprocess
import threading
from pathlib import Path

import libraries
import safety

ROOT = Path(__file__).resolve().parent.parent
WORK = ROOT / "web" / ".work"
EXPORT_LINE = "#lawn_export Draft.theory"
_lock = threading.Lock()


def build_library() -> tuple[bool, str]:
    """Build `Lawn` so drafts can import it."""
    proc = subprocess.run(["lake", "build", "Lawn"], cwd=ROOT, capture_output=True, text=True)
    return proc.returncode == 0, (proc.stdout + proc.stderr)[-4000:]


def _classify(msg: dict) -> str:
    """error, disagreement, warning or info. A disagreement is a failed
    `#ledger … expect`: the formal verdict differs from the predicted one."""
    if msg["severity"] == "error" and msg["source"].startswith("#ledger") and \
            msg["text"].startswith("expected "):
        return "disagreement"
    return {"error": "error", "warning": "warning"}.get(msg["severity"], "info")


def _counts(messages: list[dict]) -> dict[str, int]:
    counts: dict[str, int] = {}
    for m in messages:
        counts[m["kind"]] = counts.get(m["kind"], 0) + 1
    return counts


def check(source: str, timeout: int = 180) -> dict:
    """Check `source`. Returns
    `{ok, messages: [{line, endLine, kind, text, source}], counts, stderr, export}`,
    where `export` is the theory's structure (or None if it couldn't be read)."""
    blocked = safety.problems(source, libraries.allowed_imports())
    if blocked:
        messages = [{"line": b["line"], "endLine": b["line"], "severity": "error", "kind": "error",
                     "text": b["text"], "source": "(not sent to Lean)"} for b in blocked]
        return {"ok": False, "messages": messages, "counts": _counts(messages), "stderr": "",
                "export": None, "blocked": True}

    lines = source.rstrip("\n").split("\n")
    full = "\n".join(lines) + "\n\n" + EXPORT_LINE + "\n"
    export_line = len(lines) + 2
    WORK.mkdir(parents=True, exist_ok=True)
    path = WORK / ("Draft_" + hashlib.sha256(full.encode()).hexdigest()[:12] + ".lean")
    path.write_text(full)
    with _lock:
        try:
            proc = subprocess.run(["lake", "env", "lean", "--json", str(path)], cwd=ROOT,
                                  capture_output=True, text=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            return {"ok": False, "messages": [], "counts": {}, "export": None,
                    "stderr": f"Lean timed out after {timeout}s"}

    messages, stray, export, export_error = [], [], None, ""
    for raw in proc.stdout.splitlines():
        try:
            m = json.loads(raw)
        except json.JSONDecodeError:
            stray.append(raw)
            continue
        line = (m.get("pos") or {}).get("line", 0)
        text = m.get("data", "").rstrip()
        if line >= export_line:
            if text.startswith("LAWN-EXPORT "):
                export = json.loads(text[len("LAWN-EXPORT "):])
            elif m.get("severity") == "error":
                export_error = text
            continue
        msg = {"line": line, "endLine": (m.get("endPos") or {}).get("line", line),
               "severity": m.get("severity"), "text": text,
               "source": lines[line - 1].strip() if 0 < line <= len(lines) else ""}
        msg["kind"] = _classify(msg)
        messages.append(msg)
    if export is None and not any(m["kind"] == "error" for m in messages):
        messages.append({"line": len(lines), "endLine": len(lines), "severity": "error",
                         "kind": "error", "source": EXPORT_LINE,
                         "text": "Couldn't read the theory back. The draft must define "
                                 "`theory : Theory` inside `namespace Draft`."
                                 + (f"\n\n{export_error}" if export_error else "")})
    messages.sort(key=lambda m: m["line"])
    counts = _counts(messages)
    return {"ok": counts.get("error", 0) == 0, "messages": messages, "counts": counts,
            "stderr": "\n".join(stray + [proc.stderr]).strip()[-4000:], "export": export}


def structural_errors(result: dict) -> list[dict]:
    """Errors other than disagreements: what the formalizer should repair."""
    return [m for m in result["messages"] if m["kind"] == "error"]
