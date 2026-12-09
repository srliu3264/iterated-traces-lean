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
written by AI agents during the project, as working notes. The export keeps the 751 nodes that
the nine targets depend on. The graph explorer shows these notes as they are.

The blueprint shows the top two levels of that graph, 81 nodes. Their statements and proofs were
rewritten from the working notes as mathematical exposition, with AI assistance, one file per
node in `text/`. A file holds the statement in LaTeX and, after a line `%%PROOF`, the proof.
`generate.py` puts each text into its environment and adds the label, the Lean declaration and
the dependencies from `dag.json`, the titles, the introduction and a short text at the head of
each chapter. A node without a file in `text/` is shown with the text of its working note.

No mathematician has checked the text. The proofs are sketches. What has been checked, by Lean,
is the Lean code the nodes point to.

## Files

| File | Purpose |
|---|---|
| `dag.json` | The exported graph (751 nodes). |
| `text/` | The statement and proof of each of the 81 nodes of the blueprint, in LaTeX. Edit these to change the wording. |
| `generate.py` | Writes `src/content.tex`, `src/chapters/*.tex` and `lean_index.json` from `dag.json` and `text/`. |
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
