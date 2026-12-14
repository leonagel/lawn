"""Credentials for the Claude API.

The client takes credentials from the first of:

1. an API key saved from the web UI, in `~/.config/lawn/credentials.json`
   (mode 0600, outside the repo);
2. the SDK's own resolution: `ANTHROPIC_API_KEY`, `ANTHROPIC_AUTH_TOKEN`, or
   an `ant auth login` profile.

`status()` checks them by fetching the model's metadata, which costs no tokens.
"""

from __future__ import annotations

import json
import os
import threading
from pathlib import Path

import anthropic

MODEL = "claude-opus-5-5"
CONFIG = Path(os.environ.get("XDG_CONFIG_HOME", Path.home() / ".config")) / "lawn" / "credentials.json"

_lock = threading.Lock()
_client: anthropic.Anthropic | None = None
_status: dict | None = None


def saved_key() -> str:
    try:
        return json.loads(CONFIG.read_text()).get("api_key", "")
    except (OSError, ValueError):
        return ""


def _source() -> str:
    if saved_key():
        return "API key saved in lawn"
    if os.environ.get("ANTHROPIC_API_KEY"):
        return "ANTHROPIC_API_KEY"
    if os.environ.get("ANTHROPIC_AUTH_TOKEN"):
        return "ANTHROPIC_AUTH_TOKEN"
    return "ant auth login profile"


def _mask(key: str) -> str:
    return f"…{key[-4:]}" if len(key) > 8 else ""


def client() -> anthropic.Anthropic:
    """The shared client, built from the current credentials."""
    global _client
    with _lock:
        if _client is None:
            key = saved_key()
            _client = anthropic.Anthropic(api_key=key) if key else anthropic.Anthropic()
        return _client


def _probe(c: anthropic.Anthropic) -> tuple[bool, str]:
    """Do these credentials work? Fetches model metadata (no tokens)."""
    try:
        c.models.retrieve(MODEL)
        return True, ""
    except anthropic.AuthenticationError:
        return False, "The credentials were rejected."
    except anthropic.PermissionDeniedError:
        return False, f"The credentials work but can't use {MODEL}."
    except anthropic.NotFoundError:
        return False, f"{MODEL} isn't available to these credentials."
    except anthropic.APIConnectionError:
        return False, "Couldn't reach the Claude API. Check the network connection."
    except anthropic.APIStatusError as e:
        return False, f"Claude API error ({e.status_code}): {e.message}"
    except Exception as e:  # no credentials at all: the SDK can't build a request
        return False, "No credentials found." if "auth" in str(e).lower() or "api_key" in str(e) else str(e)


def status(refresh: bool = False) -> dict:
    """`{connected, source, key_hint, detail}`."""
    global _status
    if _status is not None and not refresh:
        return _status
    source = _source()
    try:
        ok, detail = _probe(client())
    except Exception as e:  # constructing the client failed
        ok, detail = False, "No credentials found." if "auth" in str(e).lower() or "api_key" in str(e) else str(e)
    _status = {"connected": ok, "source": source if ok or saved_key() else "",
               "key_hint": _mask(saved_key()), "detail": detail, "model": MODEL}
    return _status


def _reset() -> None:
    global _client, _status
    with _lock:
        _client, _status = None, None


def save_key(key: str) -> dict:
    """Validate `key` and save it. Returns the new status, or raises ValueError."""
    key = key.strip()
    if not key:
        raise ValueError("Paste an API key first.")
    ok, detail = _probe(anthropic.Anthropic(api_key=key))
    if not ok:
        raise ValueError(detail)
    CONFIG.parent.mkdir(parents=True, exist_ok=True)
    fd = os.open(CONFIG, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "w") as f:
        json.dump({"api_key": key}, f)
    os.chmod(CONFIG, 0o600)
    _reset()
    return status(refresh=True)


def forget_key() -> dict:
    """Delete the saved key and fall back to the environment or `ant` profile."""
    try:
        CONFIG.unlink()
    except FileNotFoundError:
        pass
    _reset()
    return status(refresh=True)
