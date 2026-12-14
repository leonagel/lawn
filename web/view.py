"""The blocks view of a checked draft.

Built from three sources, so it always matches the Lean that was checked:
* the theory's structure, from `#lawn_export` (rules, premises, priorities);
* the module doc comment: `# Title`, a summary, and a `Notes:` list;
* the `#ledger theory ⊢ …` lines, their `-- question` comments, and the
  literals Lean printed for them.
"""

from __future__ import annotations

import re

_LEDGER = re.compile(r"^\s*#ledger\s+\S+\s*⊢\s*(?P<lit>.+?)(?:\s+expect\s+\.?(?P<expect>accepted|open|rejected))?\s*$")


def _doc(source: str) -> tuple[str, str, list[str]]:
    m = re.search(r"/-!(.*?)-/", source, re.S)
    if not m:
        return "Draft theory", "", []
    title, summary, notes, in_notes = "", [], [], False
    for raw in m.group(1).strip().splitlines():
        line = raw.strip()
        if not title and line.startswith("# "):
            title = line[2:].strip()
        elif re.match(r"^(formalization\s+)?notes:?$", line, re.I):
            in_notes = True
        elif in_notes and re.match(r"^[*-]\s+", line):
            notes.append(re.sub(r"^[*-]\s+", "", line))
        elif in_notes and line and notes:
            notes[-1] += " " + line
        elif not in_notes:
            summary.append(line)
    return title or "Draft theory", re.sub(r"\s+", " ", " ".join(summary)).strip(), notes


def _printed_literal(text: str) -> str | None:
    """The literal Lean printed in a `#ledger` message."""
    m = re.search(r"── (.+?) ──", text) or re.match(r"✓ (.+): (?:accepted|open|rejected)$", text)
    return m.group(1) if m else None


def _queries(source: str, messages: list[dict]) -> list[dict]:
    by_line = {}
    for m in messages:
        by_line.setdefault(m["line"], m)
    lines = source.split("\n")
    out: dict[str, dict] = {}
    for no, line in enumerate(lines, 1):
        m = _LEDGER.match(line)
        if not m:
            continue
        msg = by_line.get(no)
        claim = _printed_literal(msg["text"]) if msg else None
        if not claim:
            continue
        question = ""
        for back in range(no - 2, max(no - 5, -1), -1):
            s = lines[back].strip()
            if s.startswith("--"):
                question = s.lstrip("- ").strip()
                break
            if s and not s.startswith("#ledger"):
                break
        q = out.setdefault(claim, {"claim": claim, "expect": "none", "question": question})
        if m.group("expect"):
            q["expect"] = m.group("expect")
        if question and not q["question"]:
            q["question"] = question
    return list(out.values())


def build(source: str, check: dict) -> dict | None:
    """The view model the UI renders, or None if the theory couldn't be read."""
    export = check.get("export")
    if export is None:
        return None
    title, summary, notes = _doc(source)
    authorities: dict[str, dict] = {}

    def auth_id(a: dict | None) -> str:
        if not a:
            return ""
        authorities.setdefault(a["cite"], {
            "id": a["cite"], "cite": a["cite"], "level": a["level"],
            "jurisdiction": a["jurisdiction"], "enacted": a["enacted"],
            "provided_in_case": not a["needsReview"]})
        return a["cite"]

    rules = [{**r, "authority": auth_id(r["authority"])} for r in export["rules"]]
    premises = [{**p, "authority": auth_id(p.get("authority"))} for p in export["premises"]]
    return {
        "title": title, "summary": summary, "notes": notes,
        "authorities": list(authorities.values()), "rules": rules, "premises": premises,
        "priorities": export["priorities"], "queries": _queries(source, check["messages"]),
        "problems": export.get("problems", []),
    }
