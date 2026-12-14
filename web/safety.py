"""Refuse Lean that could do more than state and check a theory.

Drafts are written by Claude (or edited by hand) and then compiled on this
machine. Lean can run arbitrary code at compile time (`#eval` with `IO`, custom
elaborators, `initialize`, …), so before anything reaches Lean the source must
pass this allow-list in spirit: only `Lawn` and registered libraries may be
imported, and none of the commands,
keywords or namespaces that reach the system. Comments and string literals are
ignored, so notes may mention these words freely.

This is defence in depth for a local tool, not a sandbox.
"""

from __future__ import annotations

import re

FORBIDDEN: list[tuple[str, str]] = [
    (r"#eval\b", "`#eval` runs code"),
    (r"#exit\b", "`#exit` stops checking"),
    (r"\brun_(cmd|elab|meta|tac)\b", "`run_*` commands run code"),
    (r"\belab(_rules)?\b", "custom elaborators run code"),
    (r"\bmacro(_rules)?\b", "macros change the syntax"),
    (r"\b(syntax|notation|infix|infixl|infixr|prefix|postfix)\b", "custom syntax"),
    (r"\b(builtin_)?initialize\b", "`initialize` runs code"),
    (r"\bunsafe\w*", "`unsafe` code"),
    (r"\b(implemented_by|extern|export)\b", "foreign or replaced implementations"),
    (r"@\[", "attributes"),
    (r"\b(IO|EIO|BaseIO|ST|System|Process|FS)\b", "system access"),
    (r"\bLean\s*\.", "the `Lean` meta-level namespace"),
    (r"\bopen\s+(\w+\s+)*Lean\b", "the `Lean` meta-level namespace"),
    (r"\bnative_decide\b|\+native\b", "native code evaluation"),
    (r"\bset_option\b", "`set_option`"),
]


def _strip(src: str) -> str:
    """Blank out comments and string literals, keeping line structure."""
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        c, nxt = src[i], src[i + 1] if i + 1 < n else ""
        if depth:
            if c == "/" and nxt == "-":
                depth += 1; out.append("  "); i += 2; continue
            if c == "-" and nxt == "/":
                depth -= 1; out.append("  "); i += 2; continue
            out.append("\n" if c == "\n" else " "); i += 1; continue
        if c == "/" and nxt == "-":
            depth = 1; out.append("  "); i += 2; continue
        if c == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                out.append(" "); i += 1
            continue
        if c == '"':
            out.append(" "); i += 1
            while i < n and src[i] != '"':
                if src[i] == "\\":
                    out.append(" "); i += 1
                out.append("\n" if i < n and src[i] == "\n" else " "); i += 1
            out.append(" "); i += 1
            continue
        out.append(c); i += 1
    return "".join(out).replace("«", " ").replace("»", " ")


def problems(src: str, allowed_imports: set[str] | None = None) -> list[dict]:
    """`[{line, text}]`: what makes `src` unsafe to compile. Empty means fine.
    `allowed_imports` lists the modules a draft may import besides `Lawn`."""
    allowed = {"Lawn"} | (allowed_imports or set())
    code = _strip(src)
    found: list[dict] = []
    lines = code.split("\n")
    for no, line in enumerate(lines, 1):
        m = re.match(r"\s*import\s+(.+)$", line)
        if m:
            mods = m.group(1).split()
            bad = [x for x in mods if x not in allowed and not x.startswith("Lawn.")]
            if bad:
                found.append({"line": no, "text": f"Can't import {' '.join(bad)}: only `Lawn` and "
                              "the libraries in the library manager may be imported."})
        for pattern, why in FORBIDDEN:
            if re.search(pattern, line):
                found.append({"line": no, "text": f"Not allowed in a draft: {why} (`{line.strip()[:60]}`)."})
                break
    return found
