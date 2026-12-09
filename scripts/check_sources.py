#!/usr/bin/env python3
"""Checks on the Lean sources that need no Lean installation.

1. Every module under Cattrace/ is imported, directly or through other modules, by
   TargetsCheck.lean, and every import of a library module resolves to a file of this repository.
2. No module under Cattrace/ contains `sorry`, `admit`, `sorryAx`, `native_decide` or an `axiom`
   declaration outside comments and string literals.

These checks do not replace a build. They show that the repository holds exactly the modules the
nine targets need and that none of them leaves a proof open.

Usage:  python3 scripts/check_sources.py
"""
import os
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
IMPORT = re.compile(r"^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z_][\w.']*)\s*$")
OPEN = re.compile(r"(?<![\w.'])(sorry|admit|sorryAx|native_decide)(?![\w'])")
AXIOM = re.compile(r"^\s*(?:private\s+|protected\s+|noncomputable\s+|unsafe\s+)*axiom\s", re.M)


def path_of(module: str) -> Path:
    return ROOT / (module.replace(".", "/") + ".lean")


def strip(text: str) -> str:
    """Remove comments (nested block comments, line comments) and string literals."""
    out, i, n, depth = [], 0, len(text), 0
    while i < n:
        if depth == 0 and text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
            continue
        if text.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if depth and text.startswith("-/", i):
            depth -= 1
            i += 2
            continue
        if depth == 0:
            if text[i] == '"':
                j = i + 1
                while j < n and text[j] != '"':
                    j += 2 if text[j] == "\\" else 1
                i = j + 1
                continue
            out.append(text[i])
        i += 1
    return "".join(out)


def imports(code: str) -> list[str]:
    found = []
    for line in code.split("\n"):
        if not line.strip() or line.strip() == "module":
            continue
        m = IMPORT.match(line)
        if not m:
            break
        found.append(m.group(1))
    return found


def main() -> int:
    library = {
        str(p.relative_to(ROOT))[:-5].replace(os.sep, "."): p
        for p in sorted((ROOT / "Cattrace").rglob("*.lean"))
    }
    code = {name: strip(p.read_text(encoding="utf-8")) for name, p in library.items()}
    failed = False

    reached, todo = set(), imports(strip((ROOT / "TargetsCheck.lean").read_text(encoding="utf-8")))
    while todo:
        module = todo.pop()
        if module in reached or not module.startswith("Cattrace"):
            continue
        if module not in library:
            print(f"import of a module that is not in the repository: {module}")
            failed = True
            continue
        reached.add(module)
        todo.extend(imports(code[module]))
    unused = sorted(set(library) - reached)
    if unused:
        print(f"{len(unused)} modules are not needed by the targets, e.g. {unused[:5]}")
        failed = True

    for name in sorted(library):
        tokens = sorted(set(OPEN.findall(code[name])))
        if tokens:
            print(f"{name}: contains {', '.join(tokens)}")
            failed = True
        if AXIOM.search(code[name]):
            print(f"{name}: declares an axiom")
            failed = True

    lines = sum(p.read_text(encoding="utf-8").count("\n") for p in library.values())
    print(f"{len(library)} modules, {lines} lines; {len(reached)} reached from TargetsCheck.lean; "
          + ("FAILED" if failed else "no open proof, no axiom declaration, nothing unused"))
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
