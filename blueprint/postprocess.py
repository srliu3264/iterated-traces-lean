#!/usr/bin/env python3
"""Point the blueprint's Lean links at the source files of this repository.

leanblueprint links every declaration to a documentation site. This project has no generated API
documentation, so a declaration of the library is linked to its line in the source on GitHub
instead. Declarations of Mathlib keep their link to the Mathlib documentation.

Usage:  python3 blueprint/postprocess.py   (after plastex has written docs/blueprint/)
"""
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
REPO_URL = (HERE / "repo_url.txt").read_text().strip()
DOCS = "https://leanprover-community.github.io/mathlib4_docs/find/#doc/"

index = json.loads((HERE / "lean_index.json").read_text(encoding="utf-8"))
link = re.compile(re.escape(DOCS) + r'([^"<>\s]+)')
changed = kept = 0


def target(match: re.Match) -> str:
    global changed, kept
    decl = match.group(1)
    if decl in index:
        path, line = index[decl]
        changed += 1
        return f"{REPO_URL}/blob/main/{path}" + (f"#L{line}" if line else "")
    kept += 1
    return match.group(0)


for page in sorted((ROOT / "docs" / "blueprint").glob("*.html")):
    text = page.read_text(encoding="utf-8")
    new = link.sub(target, text)
    if new != text:
        page.write_text(new, encoding="utf-8")
print(f"{changed} links now point to the source in this repository; {kept} Mathlib links kept")
