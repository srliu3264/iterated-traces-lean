# Blueprint

This directory holds the sources of two web pages about the formalization. Both are built into
`docs/`, so that GitHub Pages can serve them from the `docs/` folder of the main branch.

| Page | Built file | What it shows |
|---|---|---|
| Blueprint | `docs/blueprint/index.html` | The nine targets and what they use directly: 81 definitions and statements in seven chapters, each with its statement, its proof in words and a link to its Lean declaration, and a dependency graph of the 81. |
| Graph explorer | `docs/dag-explorer.html` | All 751 nodes that the nine targets depend on. Pick a target and a depth, and click a node to read it. |

## Where the text comes from

`dag.json` is an export of the dependency graph of statements that the project built before it
wrote any Lean: one node per definition or statement, with the statement in words, the place in
the source it comes from, what it depends on, and the proof as a list of steps. The nodes were
written by AI agents during the project. The export keeps the 751 nodes that the nine targets
depend on, and for each of them only the fields named above and the name of its Lean module and
declarations.

`generate.py` turns the top two levels of that graph into LaTeX for
[leanblueprint](https://github.com/PatrickMassot/leanblueprint). It copies statements and proof
steps without rewording them. It adds LaTeX escaping, paragraph breaks, the titles, and a short
text at the head of each chapter.

No mathematician has checked the text of the nodes. What has been checked, by Lean, is the Lean
code the nodes point to.

## Files

| File | Purpose |
|---|---|
| `dag.json` | The exported graph (751 nodes). |
| `generate.py` | Writes `src/content.tex`, `src/chapters/*.tex` and `lean_index.json`. |
| `src/` | The leanblueprint sources: `web.tex`, `plastex.cfg`, macros and style files. |
| `postprocess.py` | Points the "Lean" links of the built pages at the source lines in this repository, since the project has no generated API documentation. |
| `make_explorer.py`, `explorer-template.html` | Build the graph explorer. |
| `repo_url.txt` | The URL of this repository on GitHub, used for all links. Change it here if the repository moves. |
| `build.sh` | Runs all of the above. |

## Rebuilding

```sh
pip install leanblueprint      # also needs graphviz installed on the system
./blueprint/build.sh
```

Every node shown is marked as formalized. That is decided by `generate.py` from one fact: the
node's Lean module is a file of this repository. The repository contains only modules that the
nine targets import, and none of them contains `sorry`.

The print (PDF) version of leanblueprint is not set up: the text of the nodes is plain Unicode
rather than LaTeX mathematics.
