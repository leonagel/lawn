"""Render a theory, as the formalizer's JSON, into a Lean file that uses `lawn`.

The JSON shape is defined by `schema.THEORY_SCHEMA`. Literals are written as
strings: `pred(a, ?x)` or `¬pred(a, ?x)`. Constants are bare tokens such as
`c1` or `landlord`, and `?name` is a variable.
"""

from __future__ import annotations

import re

LEVELS = {
    "constitution", "statute", "regulation",
    "bindingPrecedent", "persuasivePrecedent", "secondary",
}

_LIT = re.compile(r"^\s*(?P<neg>¬|!|~|not\s+)?\s*(?P<pred>[A-Za-z_][A-Za-z0-9_]*)\s*(?:\((?P<args>[^()]*)\))?\s*$")
_TERM = re.compile(r"^(?P<var>\?)?(?P<name>[A-Za-z0-9_][A-Za-z0-9_.\-]*)$")


class FormalizationError(ValueError):
    """The JSON can't be rendered: a malformed literal, an unknown id, …"""


def lean_string(s: str) -> str:
    """A Lean string literal."""
    out = s.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n").replace("\t", "\\t")
    return f'"{out}"'


def lean_ident(s: str, prefix: str) -> str:
    """A safe Lean identifier derived from `s`."""
    body = re.sub(r"[^A-Za-z0-9_]", "_", s).strip("_") or "x"
    return f"{prefix}{body}"


def parse_term(t: str, where: str) -> str:
    m = _TERM.match(t.strip())
    if not m:
        raise FormalizationError(f"{where}: bad term {t!r} (use a name like c1, or ?x for a variable)")
    name = m["name"]
    return f"var {lean_string(name)}" if m["var"] else lean_string(name)


def parse_lit(s: str, where: str) -> tuple[bool, str, list[str]]:
    """(negated, predicate, Lean terms)."""
    m = _LIT.match(s)
    if not m:
        raise FormalizationError(f"{where}: bad literal {s!r} (expected pred(a, ?x) or ¬pred(a, ?x))")
    args = [a for a in (m["args"] or "").split(",") if a.strip()]
    return bool(m["neg"]), m["pred"], [parse_term(a, where) for a in args]


def lit_vars(s: str) -> list[str]:
    _, _, terms = parse_lit(s, "")
    return [t[len('var "'):-1] for t in terms if t.startswith("var ")]


def atom_lean(pred: str, terms: list[str]) -> str:
    return f"atom {lean_string(pred)} [{', '.join(terms)}]" if terms else f"atom {lean_string(pred)}"


def lit_lean(s: str, where: str) -> str:
    neg, pred, terms = parse_lit(s, where)
    return f"{'.neg' if neg else '.pos'} ({atom_lean(pred, terms)})"


def _authority(a: dict) -> str:
    level = a.get("level", "secondary")
    if level not in LEVELS:
        raise FormalizationError(f"authority {a.get('id')}: unknown level {level!r}")
    fields = [f"cite := {lean_string(a.get('cite', ''))}", f"level := .{level}"]
    if a.get("jurisdiction"):
        fields.append(f"jurisdiction := {lean_string(a['jurisdiction'])}")
    if a.get("enacted"):
        fields.append(f"enacted := {int(a['enacted'])}")
    return f"def {lean_ident(a['id'], 'auth_')} : Authority :=\n  {{ {', '.join(fields)} }}"


def _rule(r: dict, auth_ids: set[str]) -> str:
    rid = r["id"]
    if r.get("authority") not in auth_ids:
        raise FormalizationError(f"rule {rid}: unknown authority {r.get('authority')!r}")
    auth = lean_ident(r["authority"], "auth_")
    ants = ",\n        ".join(lit_lean(l, f"rule {rid}") for l in r.get("antecedents", []))
    name = f", name := {lean_string(r['name'])}" if r.get("name") else ""
    if r.get("exception_of"):
        args = ", ".join(parse_term(t, f"rule {rid}") for t in r.get("exception_args", []))
        return (f"    Rule.exception {lean_string(rid)} {lean_string(r['exception_of'])} {auth}\n"
                f"      [{ants}]\n"
                f"      (args := [{args}]){(' (name := ' + lean_string(r['name']) + ')') if r.get('name') else ''}")
    concl = lit_lean(r["conclusion"], f"rule {rid}")
    return (f"    {{ id := {lean_string(rid)}{name}, authority := {auth},\n"
            f"      antecedents := [{ants}],\n"
            f"      conclusion := {concl} }}")


def _premise(p: dict, auth_ids: set[str]) -> str:
    pid = p["id"]
    kind = p.get("kind", "alleged")
    if kind in ("stipulated", "found", "alleged"):
        k = f".fact .{kind}"
        if kind == "alleged":
            k += f" .{p.get('burden', 'nobody')} .{p.get('standard', 'preponderance')}"
    elif kind == "assumption":
        k = ".assumption"
    elif kind == "interpretation":
        if p.get("authority") not in auth_ids:
            raise FormalizationError(f"premise {pid}: interpretation needs a known authority")
        k = f".interpretation {lean_ident(p['authority'], 'auth_')}"
    else:
        raise FormalizationError(f"premise {pid}: unknown kind {kind!r}")
    note = f",\n      note := {lean_string(p['note'])}" if p.get("note") else ""
    return (f"    {{ id := {lean_string(pid)}, claim := {lit_lean(p['claim'], f'premise {pid}')},\n"
            f"      kind := {k}{note} }}")


def render(theory: dict) -> str:
    """The Lean source for `theory`."""
    auths = theory.get("authorities", [])
    auth_ids = {a["id"] for a in auths}
    lines = [
        "import Lawn",
        "",
        "/-!",
        f"# {theory.get('title', 'Draft theory')}",
        "",
        theory.get("summary", "").strip() or "Drafted with the lawn formalizer.",
    ]
    if theory.get("notes"):
        lines += ["", "Formalization notes:"] + [f"* {n}" for n in theory["notes"]]
    lines += ["-/", "", "open Lawn", "", "namespace Draft", ""]
    lines += [_authority(a) + "\n" for a in auths]
    lines.append("def theory : Theory where")
    rules = ",\n".join(_rule(r, auth_ids) for r in theory.get("rules", []))
    lines.append(f"  rules := [\n{rules}\n  ]" if rules else "  rules := []")
    premises = ",\n".join(_premise(p, auth_ids) for p in theory.get("premises", []))
    lines.append(f"  premises := [\n{premises}\n  ]" if premises else "  premises := []")
    prios = ", ".join(f"({lean_string(x['winner'])}, {lean_string(x['loser'])})"
                      for x in theory.get("priorities", []))
    lines.append(f"  priorities := [{prios}]")
    lines += ["", "theorem well_formed : theory.WellFormed := by ledger", "", "#ledger theory", ""]
    for q in theory.get("queries", []):
        if q.get("question"):
            lines.append(f"-- {q['question']}")
        lit = lit_lean(q["claim"], "query")
        expect = q.get("expect", "none")
        if expect != "none":
            lines.append(f"#ledger theory ⊢ {lit} expect .{expect}")
        lines.append(f"#ledger theory ⊢ {lit}")
        lines.append("")
    lines += ["end Draft", ""]
    return "\n".join(lines)
