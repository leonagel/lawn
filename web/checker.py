"""Check a Lean source file against `lawn` and collect its messages."""

from __future__ import annotations

import hashlib
import json
import subprocess
import threading
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
WORK = ROOT / "web" / ".work"
_lock = threading.Lock()


def build_library() -> tuple[bool, str]:
    """Build `Lawn` so drafts can import it."""
    proc = subprocess.run(["lake", "build", "Lawn"], cwd=ROOT, capture_output=True, text=True)
    return proc.returncode == 0, (proc.stdout + proc.stderr)[-4000:]


def _classify(msg: dict, source_lines: list[str]) -> str:
    """error, disagreement, warning or info. A disagreement is a failed
    `#ledger … expect`: the formal verdict differs from the predicted one."""
    sev = msg.get("severity")
    line = msg["line"]
    text = source_lines[line - 1] if 0 < line <= len(source_lines) else ""
    if sev == "error" and text.lstrip().startswith("#ledger") and \
            msg["text"].startswith("expected "):
        return "disagreement"
    return {"error": "error", "warning": "warning"}.get(sev, "info")


def check(source: str, timeout: int = 180) -> dict:
    """Run Lean on `source`. Returns
    `{ok, messages: [{line, endLine, kind, text, source}], counts, stderr}`."""
    WORK.mkdir(parents=True, exist_ok=True)
    name = "Draft_" + hashlib.sha256(source.encode()).hexdigest()[:12] + ".lean"
    path = WORK / name
    path.write_text(source)
    with _lock:
        try:
            proc = subprocess.run(["lake", "env", "lean", "--json", str(path)], cwd=ROOT,
                                  capture_output=True, text=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            return {"ok": False, "messages": [], "counts": {},
                    "stderr": f"Lean timed out after {timeout}s"}
    lines = source.splitlines()
    messages, stray = [], []
    for raw in proc.stdout.splitlines():
        try:
            m = json.loads(raw)
        except json.JSONDecodeError:
            stray.append(raw)
            continue
        line = m.get("pos", {}).get("line", 0)
        msg = {
            "line": line,
            "endLine": (m.get("endPos") or {}).get("line", line),
            "severity": m.get("severity"),
            "text": m.get("data", "").rstrip(),
            "source": lines[line - 1].strip() if 0 < line <= len(lines) else "",
        }
        msg["kind"] = _classify(msg, lines)
        messages.append(msg)
    messages.sort(key=lambda m: m["line"])
    counts: dict[str, int] = {}
    for m in messages:
        counts[m["kind"]] = counts.get(m["kind"], 0) + 1
    ok = proc.returncode == 0 or counts.get("error", 0) == 0
    return {"ok": ok and counts.get("error", 0) == 0, "messages": messages, "counts": counts,
            "stderr": "\n".join(stray + [proc.stderr]).strip()[-4000:]}


def structural_errors(result: dict) -> list[dict]:
    """Errors other than disagreements: what the formalizer should repair."""
    return [m for m in result["messages"] if m["kind"] == "error"]
