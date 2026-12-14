"""Lean libraries that drafts may import.

A library is a folder under `Library/` with a `library.json` manifest:

    {
      "name": "California security deposits",
      "description": "…",
      "modules": ["Library.California.SecurityDeposit.Scenario"],   # what a draft imports
      "namespace": "Lawn.CA.SecurityDeposit",
      "sources": ["Statute.lean", "Scenario.lean"],   # shown to the formalizer
      "guide": "How to use it from a draft.",
      "theory": "Lawn.CA.SecurityDeposit.base"   # its rules, for provenance checks
    }

Libraries under `Library/User/` were saved from the app and can be deleted
from it; the others are part of the repo.
"""

from __future__ import annotations

import json
import re
import shutil
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LIB = ROOT / "Library"
USER = LIB / "User"


class LibraryError(Exception):
    """A failure to show the person, in plain words."""


def _load(manifest: Path) -> dict:
    m = json.loads(manifest.read_text())
    folder = manifest.parent
    rel = folder.relative_to(ROOT)
    return {
        "id": ".".join(rel.parts),
        "name": m.get("name", folder.name),
        "description": m.get("description", ""),
        "modules": m.get("modules", []),
        "namespace": m.get("namespace", ""),
        "sources": m.get("sources", []),
        "guide": m.get("guide", ""),
        "theory": m.get("theory", ""),
        "user": USER in folder.parents,
        "folder": str(rel),
    }


def all_libraries() -> list[dict]:
    return [_load(p) for p in sorted(LIB.rglob("library.json"))]


def get(ids: list[str]) -> list[dict]:
    """The libraries with these ids, in a stable order. Unknown ids are an error."""
    libs = {l["id"]: l for l in all_libraries()}
    unknown = [i for i in ids if i not in libs]
    if unknown:
        raise LibraryError(f"Unknown library: {', '.join(unknown)}")
    return [libs[i] for i in sorted(set(ids))]


def allowed_imports() -> set[str]:
    """Every module a draft may import: `Lawn` and the libraries' modules."""
    mods = {"Lawn"}
    for lib in all_libraries():
        mods.update(lib["modules"])
    return mods


def imported_by(source: str) -> list[dict]:
    """The libraries whose modules `source` imports."""
    mods = set(re.findall(r"^\s*import\s+([\w.]+)", source, re.M))
    return [l for l in all_libraries() if mods & set(l["modules"])]


def source_text(lib: dict) -> str:
    folder = ROOT / lib["folder"]
    parts = []
    for name in lib["sources"]:
        path = folder / name
        if path.is_file():
            parts.append(f"-- {lib['folder']}/{name}\n{path.read_text().strip()}")
    return "\n\n".join(parts)


def prompt_section(libs: list[dict]) -> str:
    """What the formalizer is told about the selected libraries."""
    if not libs:
        return ("## Libraries\n\nNo libraries are selected for this draft. Import only `Lawn`.")
    out = ["## Libraries selected for this draft",
           "The person selected these lawn libraries. Import the modules listed and reuse the "
           "libraries' rules, vocabulary and helpers where they fit the case, instead of "
           "re-encoding that law. Add only what they lack. Only `Lawn` and these modules "
           "may be imported."]
    for lib in libs:
        out.append(f"### {lib['name']}\n\n{lib['description']}\n\n"
                   f"Import: {', '.join('`import ' + m + '`' for m in lib['modules'])}"
                   f" · namespace `{lib['namespace']}`\n\n"
                   f"How to use it: {lib['guide']}\n\n"
                   f"Source:\n\n```lean\n{source_text(lib)}\n```")
    return "\n\n".join(out)


def _camel(name: str) -> str:
    words = re.findall(r"[A-Za-z0-9]+", name)
    ident = "".join(w[:1].upper() + w[1:] for w in words)
    if not ident or not ident[0].isalpha():
        ident = "L" + ident
    return ident[:60]


def save_draft(name: str, description: str, lean: str) -> dict:
    """Save a checked draft as a library under `Library/User/<Name>/` and build it."""
    name = name.strip()
    if not name:
        raise LibraryError("Give the library a name.")
    ident = _camel(name)
    folder = USER / ident
    if folder.exists():
        raise LibraryError(f"A library called {ident} already exists. Delete it first, or pick another name.")
    if not re.search(r"^namespace Draft\s*$", lean, re.M) or not re.search(r"^end Draft\s*$", lean, re.M):
        raise LibraryError("The draft must use `namespace Draft … end Draft`.")
    namespace = f"Lawn.User.{ident}"
    body = re.sub(r"^namespace Draft\s*$", f"namespace {namespace}", lean, flags=re.M)
    body = re.sub(r"^end Draft\s*$", f"end {namespace}", body, flags=re.M)
    # A library shouldn't print ledgers every time it builds.
    body = "\n".join(l for l in body.split("\n") if not l.lstrip().startswith("#ledger"))
    module = f"Library.User.{ident}.Theory"
    folder.mkdir(parents=True)
    (folder / "Theory.lean").write_text(body)
    (folder / "library.json").write_text(json.dumps({
        "name": name,
        "description": description.strip() or f"Saved from a lawn draft: {name}.",
        "modules": [module],
        "namespace": namespace,
        "sources": ["Theory.lean"],
        "theory": f"{namespace}.theory",
        "guide": f"Defines `{namespace}.theory : Theory` and its authorities. Reuse its parts, e.g. "
                 f"`rules := {namespace}.theory.rules ++ [ … ]`, "
                 f"`premises := {namespace}.theory.premises ++ [ … ]`.",
    }, indent=2, ensure_ascii=False))
    proc = subprocess.run(["lake", "build", module], cwd=ROOT, capture_output=True, text=True)
    if proc.returncode != 0:
        shutil.rmtree(folder)
        raise LibraryError("The library didn't build, so it wasn't saved:\n"
                           + (proc.stdout + proc.stderr)[-2000:])
    return _load(folder / "library.json")


def delete(lib_id: str) -> None:
    """Delete a library saved from the app. Repo libraries can't be deleted here."""
    lib = next((l for l in all_libraries() if l["id"] == lib_id), None)
    if lib is None:
        raise LibraryError("No such library.")
    if not lib["user"]:
        raise LibraryError("Only libraries saved from the app can be deleted here.")
    folder = (ROOT / lib["folder"]).resolve()
    if USER.resolve() not in folder.parents:
        raise LibraryError("Refusing to delete outside Library/User.")
    shutil.rmtree(folder)
