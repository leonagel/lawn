"""lawn web: draft theories with Claude, check them with Lean.

    web/.venv/bin/python web/server.py [--port 8765]

Serves the UI on http://127.0.0.1:8765 (localhost only). Endpoints:

    POST /api/formalize  {text}                                   → {job}
    POST /api/revise     {text, theory, instruction, edited_lean} → {job}
    GET  /api/jobs/<id>                                           → {status, log, result | error}
    POST /api/render     {theory}                                 → {lean} | {error}
    POST /api/check      {lean}                                   → check result
    GET  /api/examples                                            → [{name, text}]
    GET  /api/auth[?refresh]                                      → credential status
    POST /api/auth       {api_key}                                → validate and save the key
    POST /api/auth/forget                                         → delete the saved key

POST requests must carry `X-Lawn: 1`.
"""

from __future__ import annotations

import argparse
import json
import mimetypes
import sys
import threading
import time
import uuid
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import auth  # noqa: E402
import checker  # noqa: E402
import formalize  # noqa: E402
import leangen  # noqa: E402

STATIC = HERE / "static"
EXAMPLES = HERE / "examples"

_jobs: dict[str, dict] = {}
_jobs_lock = threading.Lock()


def _start_job(fn) -> str:
    job_id = uuid.uuid4().hex[:12]
    job = {"status": "running", "log": [], "started": time.time()}
    with _jobs_lock:
        _jobs[job_id] = job

    def progress(msg: str) -> None:
        job["log"].append({"t": round(time.time() - job["started"], 1), "msg": msg})

    def work() -> None:
        try:
            job["result"] = fn(progress)
            job["status"] = "done"
        except formalize.FormalizerError as e:
            job["error"], job["status"] = str(e), "failed"
        except Exception as e:  # surface anything unexpected to the UI
            job["error"], job["status"] = f"{type(e).__name__}: {e}", "failed"

    threading.Thread(target=work, daemon=True).start()
    return job_id


def _examples() -> list[dict]:
    out = []
    for p in sorted(EXAMPLES.glob("*.txt")):
        out.append({"name": p.stem.replace("_", " ").capitalize(), "text": p.read_text()})
    return out


class Handler(BaseHTTPRequestHandler):
    server_version = "lawn-web"

    def log_message(self, fmt, *args):  # quieter console
        if "/api/jobs/" not in (args[0] if args else ""):
            sys.stderr.write("  " + fmt % args + "\n")

    def _send(self, code: int, body: bytes, ctype: str) -> None:
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(body)

    def _json(self, obj, code: int = 200) -> None:
        self._send(code, json.dumps(obj).encode(), "application/json")

    def _body(self) -> dict:
        n = int(self.headers.get("Content-Length") or 0)
        return json.loads(self.rfile.read(n) or b"{}")

    def do_GET(self):
        path = self.path.split("?")[0]
        if path.startswith("/api/jobs/"):
            job = _jobs.get(path.rsplit("/", 1)[-1])
            if job is None:
                return self._json({"error": "unknown job"}, 404)
            return self._json({k: v for k, v in job.items() if k != "started"})
        if path == "/api/examples":
            return self._json(_examples())
        if path == "/api/auth":
            return self._json(auth.status(refresh="refresh" in self.path))
        file = (STATIC / (path.lstrip("/") or "index.html")).resolve()
        if not str(file).startswith(str(STATIC)) or not file.is_file():
            return self._send(404, b"not found", "text/plain")
        ctype = mimetypes.guess_type(file.name)[0] or "application/octet-stream"
        self._send(200, file.read_bytes(), ctype + ("; charset=utf-8" if ctype.startswith("text") else ""))

    def do_POST(self):
        path = self.path.split("?")[0]
        # Only the UI sends this header. Browsers won't let another site add it
        # to a cross-origin request without a CORS preflight, which we never
        # answer, so other pages can't drive this server.
        if self.headers.get("X-Lawn") != "1":
            return self._json({"error": "missing X-Lawn header"}, 403)
        try:
            body = self._body()
        except json.JSONDecodeError:
            return self._json({"error": "invalid JSON"}, 400)
        if path == "/api/auth":
            try:
                return self._json(auth.save_key(body.get("api_key", "")))
            except ValueError as e:
                return self._json({"error": str(e)}, 400)
        if path == "/api/auth/forget":
            return self._json(auth.forget_key())
        if path == "/api/formalize":
            text = body.get("text", "").strip()
            if not text:
                return self._json({"error": "Enter some text to formalize."}, 400)
            return self._json({"job": _start_job(lambda p: formalize.run(text, p))})
        if path == "/api/revise":
            if not body.get("theory"):
                return self._json({"error": "Nothing to revise yet."}, 400)
            return self._json({"job": _start_job(lambda p: formalize.run(
                body.get("text", ""), p, theory=body["theory"],
                instruction=body.get("instruction", ""),
                edited_lean=body.get("edited_lean", "")))})
        if path == "/api/render":
            try:
                return self._json({"lean": leangen.render(body.get("theory") or {})})
            except (leangen.FormalizationError, KeyError, TypeError) as e:
                return self._json({"error": str(e)}, 400)
        if path == "/api/check":
            return self._json(checker.check(body.get("lean", "")))
        self._json({"error": "not found"}, 404)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--port", type=int, default=8765)
    args = ap.parse_args()
    print("Building the lawn library…", flush=True)
    ok, log = checker.build_library()
    if not ok:
        print(log)
        sys.exit("`lake build Lawn` failed; fix the build first.")
    httpd = ThreadingHTTPServer(("127.0.0.1", args.port), Handler)
    print(f"lawn web on http://127.0.0.1:{args.port}", flush=True)
    httpd.serve_forever()


if __name__ == "__main__":
    main()
