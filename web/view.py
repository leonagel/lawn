"""The blocks view of a checked draft.

Built from three sources, so it always matches the Lean that was checked:
* the theory's structure, from `#lawn_export` (rules, premises, priorities);
* the module doc comment: `# Title`, a summary, and a `Notes:` list;
* the `#ledger theory ⊢ …` lines, their `-- question` comments, and the
  literals Lean printed for them.
"""

from __future__ import annotations

import re

import provenance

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


def _unanswered(source: str) -> list[dict]:
    """`-- unanswered: <question>` followed by `-- needs: <law>`."""
    out, lines = [], source.split("\n")
    for i, line in enumerate(lines):
        m = re.match(r"^\s*--\s*unanswered:\s*(.+)$", line)
        if m:
            needs = ""
            if i + 1 < len(lines):
                n = re.match(r"^\s*--\s*needs:\s*(.+)$", lines[i + 1])
                needs = n.group(1).strip() if n else ""
            out.append({"question": m.group(1).strip(), "needs": needs})
    return out


def build(source: str, check: dict, case_text: str | None = None) -> dict | None:
    """The view model the UI renders, or None if the theory couldn't be read.

    Each authority carries its source: `library` (the library's name) or
    `quote` (the passage of the case text it was taken from, with
    `quote_found` saying whether that passage is really in `case_text`)."""
    export = check.get("export")
    if export is None:
        return None
    title, summary, notes = _doc(source)
    origin = provenance.classify(export, check.get("library_exports") or {})
    authorities: dict[str, dict] = {}

    def auth_id(a: dict | None) -> str:
        """One entry per distinct authority. Several may share a citation (for
        example "Stated in the case description") with different quotes."""
        if not a:
            return ""
        key = "\u241f".join([a["cite"], a["level"], a["quote"]])
        authorities.setdefault(key, {
            "id": key, "cite": a["cite"], "level": a["level"],
            "jurisdiction": a["jurisdiction"], "enacted": a["enacted"],
            "needs_review": a["needsReview"], "quote": a["quote"],
            "library": origin["authorities"].get(a["cite"], ""),
            "quote_found": bool(a["quote"]) and case_text is not None
                           and provenance.quote_found(a["quote"], case_text)})
        return key

    rules = [{**r, "authority": auth_id(r["authority"]),
              "library": origin["rules"].get(r["id"], "")} for r in export["rules"]]
    premises = [{**p, "authority": auth_id(p.get("authority"))} for p in export["premises"]]
    return {
        "title": title, "summary": summary, "notes": notes,
        "authorities": list(authorities.values()), "rules": rules, "premises": premises,
        "priorities": export["priorities"], "queries": _queries(source, check["messages"]),
        "unanswered": _unanswered(source),
        "problems": export.get("problems", []),
    }
