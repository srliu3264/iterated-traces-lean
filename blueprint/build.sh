#!/usr/bin/env bash
# Rebuild the blueprint website and the graph explorer under docs/.
# Needs Python 3, graphviz, and the Python package leanblueprint (pip install leanblueprint).
set -euo pipefail
cd "$(dirname "$0")/.."
python3 blueprint/generate.py
# web.tex and content.tex \input their files by bare name, and TEXINPUTS says where they are.
# plasTeX cannot find a file given with a directory unless the kpsewhich program of a TeX
# installation is present, and the build should not need TeX.
(cd blueprint/src && TEXINPUTS=".:chapters:macros:" plastex -c plastex.cfg web.tex)
python3 blueprint/postprocess.py
python3 blueprint/make_explorer.py
