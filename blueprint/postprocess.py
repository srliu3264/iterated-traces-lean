#!/usr/bin/env python3
"""Point the blueprint's Lean links at the source files of this repository, and link every page
of the blueprint back to the project's home page (docs/index.html).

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

# The link back to the project's home page, put at the start of the header of every page.
# On the dependency graph page the header already has a link named "Home", which goes to the
# first page of the blueprint; it is renamed "Blueprint".
HOME = '<a class="project-home" href="../index.html">\u2190 Project home</a>'
GRAPH_HOME = '<a class="toc" href="index.html">Home</a>'
homes = 0


def add_home(text: str) -> str:
    global homes
    if 'class="project-home"' in text or "<header>" not in text:
        return text
    homes += 1
    text = text.replace(GRAPH_HOME, '<a class="toc" href="index.html">Blueprint</a>')
    return text.replace("<header>", "<header>\n" + HOME, 1)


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
    new = add_home(link.sub(target, text))
    if new != text:
        page.write_text(new, encoding="utf-8")
print(f"{changed} links now point to the source in this repository; {kept} Mathlib links kept")
print(f"{homes} pages link back to the project's home page")
