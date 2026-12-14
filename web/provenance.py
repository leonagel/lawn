"""Strict sourcing: every rule must come from a library or from the case text.

A draft may use law from exactly two places:

* an imported library: its rules are accepted only exactly as the library
  defines them (compared field by field with the library's exported theory);
* the case text (the facts and questions the person wrote): any other rule,
  and the authority of any interpretation premise, must cite an `Authority`
  whose `quote` appears verbatim in that text. `…` in a quote may stand for
  omitted words.

Everything else is reported as a problem, which the formalizer is asked to
repair, usually by removing the law or quoting it properly.
"""

from __future__ import annotations

import json
import re

_QUOTES = str.maketrans({"’": "'", "‘": "'", "“": '"', "”": '"', "–": "-", "—": "-", " ": " "})


def normalize(text: str) -> str:
    return re.sub(r"\s+", " ", text.translate(_QUOTES)).strip().lower()


def quote_found(quote: str, case_text: str) -> bool:
    """Is `quote` in `case_text`, allowing `…` / `...` for omitted words?"""
    parts = [normalize(p) for p in re.split(r"…|\.\.\.", quote)]
    parts = [p.strip(" .,;:\"'") for p in parts]
    parts = [p for p in parts if p]
    if not parts or sum(len(p) for p in parts) < 12:
        return False
    hay, pos = normalize(case_text), 0
    for p in parts:
        i = hay.find(p, pos)
        if i < 0:
            return False
        pos = i + len(p)
    return True


def _key(rule: dict) -> str:
    return json.dumps(rule, sort_keys=True, ensure_ascii=False)


def _same_authority(a: dict, b: dict) -> bool:
    return a["cite"] == b["cite"] and a["level"] == b["level"]


def classify(export: dict, library_exports: dict[str, dict]) -> dict:
    """Which library (if any) each rule and authority comes from.

    Returns `{rules: {rule_id: library_name}, authorities: {cite: library_name}}`."""
    lib_rules, lib_auths = {}, {}
    for name, lex in library_exports.items():
        for r in lex.get("rules", []):
            lib_rules[_key(r)] = name
            lib_auths.setdefault(r["authority"]["cite"], (name, r["authority"]))
    rules = {r["id"]: lib_rules[_key(r)] for r in export["rules"] if _key(r) in lib_rules}
    auths = {}
    for r in export["rules"]:
        if r["id"] in rules:
            auths[r["authority"]["cite"]] = rules[r["id"]]
    for p in export["premises"]:
        a = p.get("authority")
        if a and a["cite"] in lib_auths and _same_authority(a, lib_auths[a["cite"]][1]):
            auths[a["cite"]] = lib_auths[a["cite"]][0]
    return {"rules": rules, "authorities": auths}


def problems(export: dict, library_exports: dict[str, dict], case_text: str) -> list[str]:
    """Rules and interpretations whose law isn't traceable to a library or the text."""
    origin = classify(export, library_exports)
    lib_rule_ids = {r["id"] for lex in library_exports.values() for r in lex.get("rules", [])}
    out = []

    def check_auth(what: str, a: dict) -> None:
        if not a["quote"].strip():
            out.append(f"{what} cites \"{a['cite']}\", which is not from a selected library and has "
                       "no `quote` from the person's facts or questions. Use only law from the "
                       "text or a library: quote the passage that states it, or remove it and say "
                       "in the notes which law is missing.")
        elif not quote_found(a["quote"], case_text):
            out.append(f"{what} cites \"{a['cite']}\" with a quote that doesn't appear verbatim in the "
                       f"person's facts or questions: \"{a['quote'][:200]}\". Copy the passage "
                       "exactly (use … for omitted words), or remove the law and say in the notes "
                       "which law is missing.")

    for r in export["rules"]:
        if r["id"] in origin["rules"]:
            continue
        what = f"Rule `{r['id']}`"
        if r["id"] in lib_rule_ids:
            what += " (changed from the library's rule of the same id; reuse library rules unchanged)"
        check_auth(what, r["authority"])
    for p in export["premises"]:
        a = p.get("authority")
        if a and a["cite"] not in origin["authorities"]:
            check_auth(f"Interpretation premise `{p['id']}`", a)
    return out
