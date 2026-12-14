"""Formalize plain-text legal analysis into a lawn theory with Claude.

Claude returns a theory as JSON (structured output against
`schema.THEORY_SCHEMA`). It is rendered to Lean and checked. If the theory
doesn't render or Lean reports structural errors, Claude is asked to repair it,
up to `MAX_REPAIRS` times. Failed `#ledger … expect` checks are not repaired:
they mean the formal result differs from Claude's prediction, and the person
should see that.
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Callable

import anthropic

import checker
import leangen
from schema import THEORY_SCHEMA

MODEL = "claude-opus-5-5"
MAX_REPAIRS = 2
HERE = Path(__file__).resolve().parent

_example = (HERE / "examples" / "statute_of_frauds.json").read_text().strip()
SYSTEM = (HERE / "prompt.md").read_text().replace("{{EXAMPLE}}", _example)

Progress = Callable[[str], None]


class FormalizerError(Exception):
    """A failure to show the person, in plain words."""


_client: anthropic.Anthropic | None = None


def client() -> anthropic.Anthropic:
    global _client
    if _client is None:
        _client = anthropic.Anthropic()
    return _client


def _ask(user_content: str, progress: Progress) -> dict:
    """One Claude call. Returns the theory JSON."""
    progress("Claude is reading and formalizing…")
    chars = 0
    try:
        with client().beta.messages.stream(
            model=MODEL,
            max_tokens=64000,
            betas=["server-side-fallback-2026-07-01"],
            fallbacks="default",
            system=[{"type": "text", "text": SYSTEM, "cache_control": {"type": "ephemeral"}}],
            output_config={
                "effort": "high",
                "format": {"type": "json_schema", "schema": THEORY_SCHEMA},
            },
            messages=[{"role": "user", "content": user_content}],
        ) as stream:
            for event in stream:
                if event.type == "content_block_delta" and event.delta.type == "text_delta":
                    before = chars // 2000
                    chars += len(event.delta.text)
                    if chars // 2000 > before:
                        progress(f"Claude is writing the theory ({chars:,} characters)…")
            message = stream.get_final_message()
    except anthropic.AuthenticationError:
        raise FormalizerError(
            "No valid Claude credentials. Run `ant auth login`, or set ANTHROPIC_API_KEY, "
            "then restart the server.") from None
    except anthropic.PermissionDeniedError as e:
        raise FormalizerError(f"The credentials can't use {MODEL}: {e.message}") from None
    except anthropic.RateLimitError:
        raise FormalizerError("Rate limited by the Claude API. Wait a moment and try again.") from None
    except anthropic.BadRequestError as e:
        raise FormalizerError(f"The Claude API rejected the request: {e.message}") from None
    except anthropic.APIStatusError as e:
        raise FormalizerError(f"Claude API error ({e.status_code}): {e.message}") from None
    except anthropic.APIConnectionError:
        raise FormalizerError("Couldn't reach the Claude API. Check the network connection.") from None
    except TypeError as e:
        # The zero-argument client found no credentials at all.
        if "api_key" in str(e) or "auth" in str(e).lower():
            raise FormalizerError(
                "No Claude credentials found. Run `ant auth login`, or set ANTHROPIC_API_KEY, "
                "then restart the server.") from None
        raise

    if message.stop_reason == "refusal":
        raise FormalizerError("Claude declined to formalize this text.")
    if message.stop_reason == "max_tokens":
        raise FormalizerError("The theory was too long to finish. Try a shorter text.")
    text = "".join(b.text for b in message.content if b.type == "text")
    try:
        return json.loads(text)
    except json.JSONDecodeError as e:
        raise FormalizerError(f"Claude returned malformed JSON: {e}") from None


def _tagged(tag: str, body: str) -> str:
    return f"<{tag}>\n{body.strip()}\n</{tag}>"


def _render_and_check(theory: dict, progress: Progress) -> tuple[str, dict | None, list[str]]:
    """Lean source, check result, and the structural problems to repair."""
    try:
        lean = leangen.render(theory)
    except leangen.FormalizationError as e:
        return "", None, [str(e)]
    progress("Lean is checking the theory…")
    result = checker.check(lean)
    problems = [f"line {m['line']} ({m['source']}): {m['text']}"
                for m in checker.structural_errors(result)]
    if not result["messages"] and result["stderr"]:
        problems.append(result["stderr"])
    return lean, result, problems


def run(text: str, progress: Progress, *, theory: dict | None = None,
        instruction: str = "", edited_lean: str = "") -> dict:
    """Formalize `text`, or revise `theory` according to `instruction`.

    Returns `{theory, lean, check, repairs}`."""
    if theory is None:
        prompt = "Formalize the following text as a lawn theory.\n\n" + _tagged("text", text)
    else:
        parts = [
            "Revise this lawn theory as requested and return the complete revised theory.",
            _tagged("text", text),
            _tagged("current_theory", json.dumps(theory, indent=1)),
        ]
        if edited_lean:
            parts.append("The person edited the generated Lean by hand. Carry their edits into "
                         "the revised theory.\n" + _tagged("edited_lean", edited_lean))
        parts.append(_tagged("request", instruction or "Improve the formalization."))
        prompt = "\n\n".join(parts)

    current = _ask(prompt, progress)
    repairs = 0
    while True:
        lean, result, problems = _render_and_check(current, progress)
        if not problems or repairs >= MAX_REPAIRS:
            break
        repairs += 1
        progress(f"Repairing {len(problems)} problem(s), attempt {repairs} of {MAX_REPAIRS}…")
        current = _ask("\n\n".join([
            "This lawn theory doesn't check. Fix the problems below and return the complete "
            "corrected theory. Change only what the problems require.",
            _tagged("text", text),
            _tagged("current_theory", json.dumps(current, indent=1)),
            _tagged("problems", "\n".join(problems)),
        ]), progress)
    return {"theory": current, "lean": lean, "check": result, "repairs": repairs,
            "unrepaired": problems}
