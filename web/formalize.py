"""Formalize a case (facts and legal questions) into a lawn theory, in Lean.

Claude writes the Lean file directly (structured output: `{"lean": …}`). The
file is safety-checked and then checked by Lean. If Lean reports structural
errors, Claude is asked to repair the file, up to `MAX_REPAIRS` times. Failed
`#ledger … expect` checks are not repaired: they mean the formal result
differs from Claude's prediction, and the person should see that.
"""

from __future__ import annotations

import json
import re
from pathlib import Path
from typing import Callable

import anthropic

import auth
import checker
import libraries
import view

MODEL = auth.MODEL
MAX_REPAIRS = 2
HERE = Path(__file__).resolve().parent

_example = (HERE / "examples" / "statute_of_frauds.lean").read_text().strip()
SYSTEM = (HERE / "prompt.md").read_text().replace("{{EXAMPLE}}", _example)

Progress = Callable[[str], None]


class FormalizerError(Exception):
    """A failure to show the person, in plain words."""


OUTPUT_SCHEMA = {
    "type": "object",
    "additionalProperties": False,
    "required": ["lean"],
    "properties": {"lean": {"type": "string", "description": "The complete Lean file."}},
}


def _ask(user_content: str, progress: Progress, libs: list[dict]) -> str:
    """One Claude call. Returns the Lean file."""
    progress("Claude is reading and formalizing…")
    chars = 0
    try:
        with auth.client().beta.messages.stream(
            model=MODEL,
            max_tokens=64000,
            betas=["server-side-fallback-2026-07-01"],
            fallbacks="default",
            system=[
                {"type": "text", "text": SYSTEM, "cache_control": {"type": "ephemeral"}},
                {"type": "text", "text": libraries.prompt_section(libs),
                 "cache_control": {"type": "ephemeral"}},
            ],
            output_config={
                "effort": "high",
                "format": {"type": "json_schema", "schema": OUTPUT_SCHEMA},
            },
            messages=[{"role": "user", "content": user_content}],
        ) as stream:
            for event in stream:
                if event.type == "content_block_delta" and event.delta.type == "text_delta":
                    before = chars // 2000
                    chars += len(event.delta.text)
                    if chars // 2000 > before:
                        progress(f"Claude is writing Lean ({chars:,} characters)…")
            message = stream.get_final_message()
    except anthropic.AuthenticationError:
        raise FormalizerError(
            "Claude rejected the credentials. Connect Claude (top right) to sign in "
            "or paste an API key.") from None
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
                "Claude isn't connected yet. Use Connect Claude (top right) to sign in "
                "or paste an API key.") from None
        raise

    if message.stop_reason == "refusal":
        raise FormalizerError("Claude declined to formalize this text.")
    if message.stop_reason == "max_tokens":
        raise FormalizerError("The theory was too long to finish. Try a shorter text.")
    text = "".join(b.text for b in message.content if b.type == "text")
    try:
        lean = json.loads(text)["lean"]
    except (json.JSONDecodeError, KeyError, TypeError) as e:
        raise FormalizerError(f"Claude's reply couldn't be read: {e}") from None
    # Tolerate a Markdown fence around the file.
    fenced = re.match(r"^\s*```(?:lean4?)?\s*\n(.*?)\n```\s*$", lean, re.S)
    return (fenced.group(1) if fenced else lean).strip() + "\n"


def _tagged(tag: str, body: str) -> str:
    return f"<{tag}>\n{body.strip()}\n</{tag}>"


def case_text(facts: str, questions: str) -> str:
    """The text that law may be quoted from."""
    return f"{facts}\n\n{questions}"


def _check(lean: str, progress: Progress, text: str) -> tuple[dict, list[str]]:
    """Check result, and the structural problems to repair (including law that
    isn't traceable to the text or a library)."""
    progress("Lean is checking the theory…")
    result = checker.check(lean, case_text=text)
    problems = [(f"line {m['line']} ({m['source']}): " if m["line"] else "") + m["text"]
                for m in checker.structural_errors(result)]
    if not result["messages"] and result["stderr"]:
        problems.append(result["stderr"])
    return result, problems


def _case(facts: str, questions: str) -> str:
    return _tagged("facts", facts) + "\n\n" + _tagged("questions", questions)


def _findings(result: dict) -> str:
    """Errors and disagreements from a check, for Claude to read."""
    keep = [m for m in result.get("messages", []) if m["kind"] in ("error", "disagreement")]
    return "\n\n".join(f"line {m['line']} ({m['source']}) [{m['kind']}]:\n{m['text'][:1500]}"
                        for m in keep) or "No errors; every prediction matched."


def run(facts: str, questions: str, progress: Progress, *, lean: str = "",
        instruction: str = "", last_check: dict | None = None,
        library_ids: list[str] | None = None) -> dict:
    """Formalize the case, or, given `lean`, revise it according to `instruction`.
    `library_ids` are the libraries the draft may build on.

    Returns `{lean, check, view, repairs, unrepaired}`."""
    try:
        libs = libraries.get(library_ids or [])
    except libraries.LibraryError as e:
        raise FormalizerError(str(e)) from None
    case = _case(facts, questions)
    if not lean:
        prompt = ("Formalize this case as a lawn theory in Lean. Ask exactly the person's "
                  "legal questions, one `#ledger` pair each, and no others.\n\n" + case)
    else:
        parts = [
            "Revise this lawn draft as requested and return the complete revised Lean file. "
            "The draft may contain the person's own edits; keep them unless the request says "
            "otherwise.",
            case,
            _tagged("current_lean", lean),
        ]
        if last_check:
            parts.append(_tagged("last_check", _findings(last_check)))
        parts.append(_tagged("request", instruction or "Improve the formalization."))
        prompt = "\n\n".join(parts)

    current = _ask(prompt, progress, libs)
    repairs = 0
    while True:
        result, problems = _check(current, progress, case_text(facts, questions))
        if not problems or repairs >= MAX_REPAIRS:
            break
        repairs += 1
        progress(f"Repairing {len(problems)} problem(s), attempt {repairs} of {MAX_REPAIRS}…")
        current = _ask("\n\n".join([
            "This lawn draft doesn't check. Fix the problems below and return the complete "
            "corrected Lean file. Change only what the problems require.",
            case,
            _tagged("current_lean", current),
            _tagged("problems", "\n\n".join(problems)),
        ]), progress, libs)
    return {"lean": current, "check": result,
            "view": view.build(current, result, case_text(facts, questions)),
            "repairs": repairs, "unrepaired": problems}
