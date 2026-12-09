#!/usr/bin/env python3
"""Generate the blueprint's LaTeX from the project's dependency graph of statements.

Input:  blueprint/dag.json  (the nodes of the project's DAG that the nine targets depend on;
                            statements and proofs in words, as written during the project)
Output: blueprint/src/content.tex and blueprint/src/chapters/*.tex

The blueprint shows the nine targets and what they use directly: about eighty nodes, grouped by
the section of the paper they come from. Statements and proof steps are copied from the DAG
without rewording; only LaTeX escaping and paragraph breaks are added. Titles and the short
texts that introduce the chapters are written here.

Usage:  python3 blueprint/generate.py            (from the repository root)
"""
from __future__ import annotations

import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
REPO_URL = (HERE / "repo_url.txt").read_text().strip()

# --------------------------------------------------------------------------- what is shown

CHAPTERS: list[tuple[str, str, str, list[str]]] = [
    (
        "duality",
        "Duality and traces",
        "The notions of Section 2 of the paper: dual pairs in a symmetric monoidal category and "
        "in a bicategory, shadows, and the traces they give. Dual pairs and mates are Mathlib's; "
        "the rest is defined in the library. The chapter ends with three general facts that the "
        "later proofs use.",
        [
            "def_symm_mon_duality", "def_symmetric_monoidal_trace", "def_dual_pair", "def_shadow",
            "def_euler_characteristic", "def_twisted_trace", "def_twisted_trace_left_dual",
            "def_mate", "prop_trace_with_dual", "ps_bicat_7_4", "lem_unit_cell_interchange",
        ],
    ),
    (
        "umbra",
        "Penumbras and umbras",
        "Section 5 of the paper. A penumbra is the structure that lets dual pairs of 1-cells be "
        "carried to dual pairs of objects (Lemma 5.2). An umbra is a penumbra in which two of "
        "the four families of functors are shadows that are compatible with the symmetry. "
        "Theorem 5.5 says that for an umbra the two iterated traces agree. Nothing in this "
        "chapter mentions monoidal bicategories.",
        ["def_penumbra", "def_penumbra_dual_pair", "lem_penumbra_dual", "def_umbra", "thm_main_umbra"],
    ),
    (
        "monoidal",
        "Symmetric monoidal bicategories and dualizable 0-cells",
        "The definitions of Section 6 of the paper. Each notion appears twice. The fully weak "
        "one is the definition the paper cites from Stay, with every coherence 2-cell present. "
        "The quasistrict one adds the requirement that most of that structure is an identity; "
        "it is the model in which the paper's own proofs are written. Every quasistrict "
        "structure is a weak one. The chapter ends with the symmetric monoidal category "
        "B(I, I) in which the shadows of Section 6 take their values.",
        [
            "def_monoidal_bicategory_weak", "def_braided_monoidal_bicategory_weak",
            "def_sylleptic_monoidal_bicategory_weak", "def_symmetric_monoidal_bicategory_weak",
            "def_monoidal_bicategory", "def_symmetric_monoidal_bicategory",
            "def_1_dualizable", "def_1_dualizable_weak", "def_2_dualizable", "def_2_dualizable_weak",
            "def_unit_endomorphism_category", "def_unit_endomorphism_category_weak",
            "lem_unit_endomorphism_symmetric_monoidal_weak",
        ],
    ),
    (
        "shadow",
        "The shadow of a symmetric monoidal bicategory",
        "Proposition 6.11 of the paper: if every 0-cell is 1-dualizable, the composite of the "
        "coevaluation, M tensored with a unit, the braiding and the evaluation is a shadow with "
        "values in B(I, I). The construction is made once for either of two mirror-image sides, "
        "because Theorem 6.18 needs a second shadow built from the other side.",
        [
            "def_shadow_functor_either_side", "def_shadow_rearrangement_either_side",
            "def_shadow_isomorphism_either_side", "def_shadow_isomorphism_either_side_lower",
            "def_shadow_isomorphism_either_side_upper", "lem_shadow_either_side_lower",
            "prop_shadow", "prop_shadow_weak",
        ],
    ),
    (
        "toumbra",
        "From a symmetric monoidal bicategory to an umbra",
        "Theorem 6.18 of the paper: if every 0-cell is 2-dualizable, the two shadows and two "
        "further families of functors form an umbra with values in B(I, I). The proof has three "
        "parts: the second shadow, the eight squares and the naturality of a penumbra, and the "
        "square of an umbra, which is proved by comparing both of its sides with one map, the "
        "3-fold twisting map.",
        [
            "def_triangle_star", "lem_triangle_star_invertible", "lem_dual_shadow", "lem_dual_shadow_weak",
            "def_penumbra_functors_B", "def_penumbra_maps_B", "lem_penumbra_maps_B_natural",
            "lem_penumbra_B_P1", "lem_penumbra_B_P2", "lem_penumbra_B_P3", "lem_penumbra_B_P4",
            "lem_penumbra_B_P5", "lem_penumbra_B_P6", "lem_penumbra_B_P7", "lem_penumbra_B_P8",
            "def_3_fold_twisting_map", "lem_dual_triangle_compare",
            "lem_left_composite_eq_3_fold_twisting", "lem_right_composite_eq_3_fold_twisting",
            "lem_umbra_square_B", "lem_umbra_square_B_weak",
            "thm_monoidal_to_umbra", "thm_monoidal_to_umbra_weak",
        ],
    ),
    (
        "main",
        "The main theorem and its consequences",
        "Theorem 1.1 of the paper is Theorem 5.5 applied to the umbra of Theorem 6.18. It is "
        "proved for quasistrict and for fully weak symmetric monoidal bicategories. Lemma 4.11 "
        "and Theorem 4.16 are the two consequences from Section 4 of the paper that do not "
        "involve dg-categories or spectra; they are proved in the quasistrict setting.",
        ["thm_main_bzn", "thm_main_bzn_weak", "thm_lunts_1", "thm_mate"],
    ),
    (
        "morita",
        "The Morita bicategory",
        "The bicategory of algebras over a commutative ring, bimodules and bimodule maps is a "
        "symmetric monoidal bicategory in the fully weak sense. The paper states this as an "
        "example. The proof follows Shulman: the bicategory is the horizontal bicategory of a "
        "fibrant symmetric monoidal double category, and such a bicategory is symmetric "
        "monoidal.",
        [
            "def_horizontal_bicategory", "def_companion", "def_fibrant_double_category",
            "def_symmetric_monoidal_double_category", "shulman_symmetric_5_1",
            "def_double_category_induced", "lem_double_category_induced_fibrant",
            "def_bimod_restrict", "def_bimod_base_change", "def_bimod_external_tensor",
            "lem_mod_double_category_fibrant", "lem_mod_double_category_symmetric_monoidal",
            "lem_mon_module_equivalence_algebra_monoidal", "def_mod_alg_double_category",
            "lem_mod_alg_double_category_symmetric_monoidal", "def_morita_bicategory",
            "thm_morita_symmetric_monoidal",
        ],
    ),
]

TITLES = {
    "def_symm_mon_duality": "Dual pair in a symmetric monoidal category (Definition 2.1)",
    "def_symmetric_monoidal_trace": "Trace of an endomorphism of a dualizable object",
    "def_dual_pair": "Dual pair of 1-cells in a bicategory (Definition 2.9)",
    "def_shadow": "Shadow (Definition 2.12)",
    "def_euler_characteristic": "Euler characteristic of a dualizable 1-cell (Definition 2.13)",
    "def_twisted_trace": "Twisted trace (Definition 2.14)",
    "def_twisted_trace_left_dual": "Twisted trace with respect to a left dualizable 1-cell",
    "def_mate": "Mate (Definition 2.18)",
    "prop_trace_with_dual": "The trace of a 2-cell and of its mate agree (Proposition 2.19)",
    "ps_bicat_7_4": "The trace with respect to a unit 1-cell (Ponto-Shulman, Proposition 7.4)",
    "lem_unit_cell_interchange": "Two 2-cells out of, or into, a unit 1-cell interchange",
    "def_penumbra": "Penumbra (Definition 5.1)",
    "def_penumbra_dual_pair": "The dual pair of Lemma 5.2 and its two identities",
    "lem_penumbra_dual": "A penumbra preserves dual pairs (Lemma 5.2)",
    "def_umbra": "Umbra (Definition 5.3)",
    "thm_main_umbra": "Iterated traces commute for an umbra (Theorem 5.5)",
    "def_monoidal_bicategory_weak": "Monoidal bicategory, fully weak (Definition 6.3)",
    "def_braided_monoidal_bicategory_weak": "Braided monoidal bicategory, fully weak (Definition 6.10)",
    "def_sylleptic_monoidal_bicategory_weak": "Sylleptic monoidal bicategory, fully weak (Definition 6.10)",
    "def_symmetric_monoidal_bicategory_weak": "Symmetric monoidal bicategory, fully weak (Definition 6.10)",
    "def_monoidal_bicategory": "Monoidal bicategory, quasistrict",
    "def_symmetric_monoidal_bicategory": "Symmetric monoidal bicategory, quasistrict",
    "def_1_dualizable": "1-dualizable 0-cell (Definition 6.4)",
    "def_1_dualizable_weak": "1-dualizable 0-cell, fully weak setting",
    "def_2_dualizable": "2-dualizable 0-cell (Definition 6.16)",
    "def_2_dualizable_weak": "2-dualizable 0-cell, fully weak setting",
    "def_unit_endomorphism_category": "The symmetric monoidal category B(I, I)",
    "def_unit_endomorphism_category_weak": "The symmetric monoidal category B(I, I), fully weak setting",
    "lem_unit_endomorphism_symmetric_monoidal_weak": "B(I, I) is symmetric monoidal, fully weak setting",
    "def_shadow_functor_either_side": "The shadow functor of a dualizable 0-cell",
    "def_shadow_rearrangement_either_side": "The rearrangement isomorphism",
    "def_shadow_isomorphism_either_side": "The shadow isomorphism, both sides",
    "def_shadow_isomorphism_either_side_lower": "The shadow isomorphism, lower side",
    "def_shadow_isomorphism_either_side_upper": "The shadow isomorphism, upper side",
    "lem_shadow_either_side_lower": "The shadow axioms, lower side",
    "prop_shadow": "The shadow of a symmetric monoidal bicategory (Proposition 6.11)",
    "prop_shadow_weak": "Proposition 6.11, fully weak form",
    "def_triangle_star": "The dual triangle 2-cells",
    "lem_triangle_star_invertible": "The dual triangle 2-cells are invertible",
    "lem_dual_shadow": "The second shadow",
    "lem_dual_shadow_weak": "The second shadow, fully weak form",
    "def_penumbra_functors_B": "The four functors of the penumbra on B",
    "def_penumbra_maps_B": "The structure maps of the penumbra on B",
    "lem_penumbra_maps_B_natural": "The structure maps are natural",
    "lem_penumbra_B_P1": "Penumbra square (P1)",
    "lem_penumbra_B_P2": "Penumbra square (P2)",
    "lem_penumbra_B_P3": "Penumbra square (P3)",
    "lem_penumbra_B_P4": "Penumbra square (P4)",
    "lem_penumbra_B_P5": "Penumbra square (P5)",
    "lem_penumbra_B_P6": "Penumbra square (P6)",
    "lem_penumbra_B_P7": "Penumbra square (P7)",
    "lem_penumbra_B_P8": "Penumbra square (P8)",
    "def_3_fold_twisting_map": "The 3-fold twisting map",
    "lem_dual_triangle_compare": "The two triangle 2-cells are compatible",
    "lem_left_composite_eq_3_fold_twisting": "The left side of the umbra square is the 3-fold twisting map",
    "lem_right_composite_eq_3_fold_twisting": "The right side of the umbra square is the 3-fold twisting map",
    "lem_umbra_square_B": "The umbra square for B",
    "lem_umbra_square_B_weak": "The umbra square for B, fully weak form",
    "thm_monoidal_to_umbra": "A symmetric monoidal bicategory with 2-dualizable 0-cells carries an umbra (Theorem 6.18)",
    "thm_monoidal_to_umbra_weak": "Theorem 6.18, fully weak form",
    "thm_main_bzn": "Iterated traces commute (Theorem 1.1)",
    "thm_main_bzn_weak": "Theorem 1.1, fully weak form",
    "thm_lunts_1": "The Euler characteristic of a shadow (Lemma 4.11)",
    "thm_mate": "Lefschetz reciprocity (Theorem 4.16)",
    "def_horizontal_bicategory": "The horizontal bicategory of a double category",
    "def_companion": "Companions and conjoints",
    "def_fibrant_double_category": "Fibrant double category",
    "def_symmetric_monoidal_double_category": "Symmetric monoidal double category",
    "shulman_symmetric_5_1": "The horizontal bicategory of a fibrant symmetric monoidal double category (Shulman, Theorem 5.1)",
    "def_double_category_induced": "The double category induced along a functor",
    "lem_double_category_induced_fibrant": "An induced double category of a fibrant one is fibrant",
    "def_bimod_restrict": "Restriction of scalars for bimodules",
    "def_bimod_base_change": "Base-change bimodules",
    "def_bimod_external_tensor": "The external tensor product of bimodules",
    "lem_mod_double_category_fibrant": "The double category of bimodules is fibrant",
    "lem_mod_double_category_symmetric_monoidal": "The double category of bimodules is symmetric monoidal",
    "lem_mon_module_equivalence_algebra_monoidal": "Algebras and monoids in modules: the comparison is symmetric monoidal",
    "def_mod_alg_double_category": "The double category of algebras and bimodules",
    "lem_mod_alg_double_category_symmetric_monoidal": "The double category of algebras and bimodules is symmetric monoidal",
    "def_morita_bicategory": "The Morita bicategory of a commutative ring",
    "thm_morita_symmetric_monoidal": "The Morita bicategory is a symmetric monoidal bicategory",
}

def title_of(nid: str) -> str:
    """The display title. A number in brackets is the paper's numbering, not the blueprint's."""
    t = TITLES[nid]
    t = re.sub(r"\((Definition|Lemma|Theorem|Proposition) (\d+\.\d+)\)", r"(paper: \1 \2)", t)
    t = re.sub(r"^(Theorem|Proposition) (\d+\.\d+), fully weak form$", r"The paper's \1 \2, fully weak form", t)
    return t


DOCUMENTS = {
    "iterated_traces.tex": "Campbell-Ponto",
    "ccb.tex": "Stay, Compact closed bicategories",
    "smbicat.tex": "Shulman, Constructing symmetric monoidal bicategories",
    "traces_bicat.tex": "Ponto-Shulman, Shadows and traces in bicategories",
    "on_dualizable_objects_in_monoidal_bicategories.tex": "Pstragowski, On dualizable objects in monoidal bicategories",
    "chap2-SymBicat.tex": "Schommer-Pries, The classification of two-dimensional extended topological field theories",
}

ENV = {"thm": "theorem", "prop": "proposition", "lem": "lemma", "cor": "corollary"}

# --------------------------------------------------------------------------- LaTeX text

SPECIAL = {
    "\\": r"\textbackslash{}", "{": r"\{", "}": r"\}", "$": r"\$", "&": r"\&", "#": r"\#",
    "%": r"\%", "_": r"\_", "^": r"\textasciicircum{}", "~": r"\textasciitilde{}",
    "`": r"\textasciigrave{}",
}


def esc(text: str) -> str:
    """Escape plain text for LaTeX. `--` is kept as two hyphens (no en dash ligature)."""
    out = "".join(SPECIAL.get(c, c) for c in text)
    out = re.sub(r"-(?=-)", "-{}", out)
    out = out.replace("''", "'{}'")
    return out


def render_inline(text: str) -> str:
    """Plain text with `code spans` set in typewriter type."""
    parts = re.split(r"(`[^`\n]*`)", text)
    out = []
    for part in parts:
        if len(part) >= 2 and part.startswith("`") and part.endswith("`"):
            out.append(r"\texttt{" + esc(part[1:-1]) + "}")
        else:
            out.append(esc(part))
    return "".join(out)


BREAK_BEFORE = re.compile(r"(?<=[.)] )(?=(?:Claim|Statement|Conclusion)\b[^.:]{0,60}:)")


def paragraphs(text: str, limit: int = 900) -> list[str]:
    """Split a long statement into paragraphs: at its own line breaks, before a `Claim:` marker,
    and at sentence ends outside brackets once a paragraph is longer than `limit` characters.
    No word is changed."""
    paras: list[str] = []
    for block in re.split(r"\n\s*\n|\n", text.strip()):
        block = block.strip()
        if not block:
            continue
        for piece in BREAK_BEFORE.split(block):
            piece = piece.strip()
            if not piece:
                continue
            start, depth, in_code, i = 0, 0, False, 0
            while i < len(piece):
                c = piece[i]
                if c == "`":
                    in_code = not in_code
                elif not in_code and c in "([{":
                    depth += 1
                elif not in_code and c in ")]}":
                    depth = max(0, depth - 1)
                elif (c == "." and not in_code and depth == 0 and i - start >= limit
                      and piece[i + 1:i + 2] == " " and piece[i + 2:i + 3].isupper()):
                    paras.append(piece[start:i + 1].strip())
                    start = i + 2
                i += 1
            rest = piece[start:].strip()
            if rest:
                paras.append(rest)
    return paras


def render_text(text: str) -> str:
    return "\n\n".join(render_inline(p) for p in paragraphs(text))


# --------------------------------------------------------------------------- nodes

def env_of(node: dict) -> str:
    if node["kind"] == "definition":
        return "definition"
    prefix = node["id"].split("_", 1)[0]
    return ENV.get(prefix, "theorem" if node["id"].startswith("shulman") else "lemma")


def lean_path(module: str) -> Path:
    return ROOT / (module.replace(".", "/") + ".lean")


def has_lean(node: dict) -> bool:
    return "lean" in node and lean_path(node["lean"]["module"]).is_file()


def render_node(node: dict, shown: set[str], nodes: dict[str, dict]) -> str:
    nid = node["id"]
    env = env_of(node)
    lines = [rf"\begin{{{env}}}[{esc(title_of(nid))}]", rf"  \label{{{nid}}}"]

    halves = [nodes[h] for h in (nid + "_lower", nid + "_upper") if h in nodes]
    if node.get("status") == "mathlib" and node.get("mathlib"):
        lines += [rf"  \lean{{{node['mathlib']}}}", r"  \mathlibok"]
    elif has_lean(node):
        if node["lean"]["declarations"]:
            lines.append(r"  \lean{" + ", ".join(node["lean"]["declarations"]) + "}")
        lines.append(r"  \leanok")
    elif node.get("status") == "conjunction" and halves and all(has_lean(h) for h in halves):
        lines.append(r"  \lean{" + ", ".join(d for h in halves for d in h["lean"]["declarations"]) + "}")
        lines.append(r"  \leanok")

    stmt_uses = [d for d in node["stmt_deps"] if d in shown and d != nid]
    if stmt_uses:
        lines.append(r"  \uses{" + ", ".join(stmt_uses) + "}")

    if node.get("statement_in_paper"):
        lines.append(r"  \textbf{In the paper.} " + render_text(node["statement_in_paper"]))
        lines.append("")
        lines.append(r"  \textbf{As formalized.} " + render_text(node["statement"]))
    else:
        lines.append("  " + render_text(node["statement"]))

    doc = DOCUMENTS.get(node["source"]["document"], node["source"]["document"])
    foot = [r"\textit{Source.} " + esc(doc) + ": " + render_inline(node["source"]["place"])]
    if node.get("status") == "mathlib" and node.get("mathlib"):
        foot.append(r"\textit{Lean.} Mathlib, \texttt{" + esc(node["mathlib"]) + "}.")
    elif has_lean(node):
        foot.append(r"\textit{Lean module.} \texttt{" + esc(node["lean"]["module"]) + "}.")
    lines += ["", r"  {\small " + " ".join(foot) + "}", rf"\end{{{env}}}"]

    steps = node["proof"]
    if env != "definition" and (steps or has_lean(node)):
        proof_ids: list[str] = list(node["proof_deps"])
        for st in steps:
            proof_ids += st["uses"]
        proof_ids = list(dict.fromkeys(d for d in proof_ids if d != nid))
        shown_uses = [d for d in proof_ids if d in shown and d not in stmt_uses]
        hidden = [d for d in proof_ids if d not in shown and not d.startswith("mathlib_")]
        lines.append(r"\begin{proof}")
        if has_lean(node):
            lines.append(r"  \leanok")
        if shown_uses:
            lines.append(r"  \uses{" + ", ".join(shown_uses) + "}")
        if steps:
            who = {"document": "The steps follow the cited source.",
                   "agent": "The steps were written during the project."}.get(node.get("proof_by"), "")
            if who:
                lines.append("  " + who)
            lines.append(r"  \begin{enumerate}")
            for st in steps:
                lines.append(r"    \item " + render_text(st["step"]))
            lines.append(r"  \end{enumerate}")
        else:
            lines.append("  The proof is in the Lean module; the project recorded no steps in words for it.")
        if hidden:
            names = ", ".join(r"\texttt{" + esc(h) + "}" for h in hidden[:10])
            more = f" and {len(hidden) - 10} more" if len(hidden) > 10 else ""
            lines.append("")
            lines.append(rf"  {{\small The proof also uses {len(hidden)} further node"
                         + ("s" if len(hidden) != 1 else "")
                         + rf" of the project's dependency graph that this blueprint does not show: {names}{more}.}}")
        lines.append(r"\end{proof}")
    return "\n".join(lines) + "\n"


INTRO = r"""
\chapter*{About this blueprint}

This is a reading guide to a Lean 4 formalization of results from

\begin{quote}
J. A. Campbell and K. Ponto, \emph{Iterated traces in 2-categories and Lefschetz theorems},
Algebr. Geom. Topol. 22 (2022) 815-{}-879, arXiv:1908.07497.
\end{quote}

It shows the nine results that were the targets of the formalization and everything they use
directly: about eighty definitions and statements, in the order of the paper. Each one links to its
Lean declaration. The \href{dep_graph_document.html}{dependency graph} shows how they fit together.

\paragraph{Status.} All nine targets are proved in Lean, with no axiom beyond \texttt{propext},
\texttt{Quot.sound} and \texttt{Classical.choice}. Every node shown here is formalized, so the whole
graph is green. The targets are: Lemma 5.2, Theorem 5.5, Proposition 6.11, Theorem 6.18, Theorem 1.1,
Lemma 4.11 and Theorem 4.16 of the paper; Theorem 1.1 for fully weak symmetric monoidal
bicategories; and the statement that the Morita bicategory of a commutative ring is a symmetric
monoidal bicategory.

\paragraph{Where the text comes from.} The statements and the proofs in words were written during
the project by AI agents, before the Lean proofs, as the nodes of a dependency graph. They are
reproduced here without rewording, so they are long and repeat their setting, and they point into
the project's working files (line numbers of the paper's LaTeX source, names of other nodes). The
titles and the short texts at the head of each chapter were added for this blueprint. No
mathematician has checked this text. The Lean proofs are what has been checked, by Lean.

\paragraph{What is not shown.} The nine targets depend on 751 nodes of the project's dependency
graph in all. This blueprint shows the top two levels. Where a proof uses nodes that are not shown,
it says how many and names the first few. The complete graph can be explored in
\href{REPO_URL_PLACEHOLDER/blob/main/docs/dag-explorer.html}{\texttt{docs/dag-explorer.html}} of the
repository, and all 751 nodes are in \texttt{blueprint/dag.json}.

\paragraph{Notation.} The text is plain Unicode, not typeset mathematics. $M \odot N$ is written
\texttt{M ⊙ N} and means ``first $M$, then $N$''; \texttt{U\_A} is the unit 1-cell of a 0-cell $A$;
\texttt{B(A, A)} is the category of endomorphism 1-cells of $A$. The four functors of a penumbra are
written \texttt{⟨−⟩}, \texttt{⟨⟨−⟩⟩}, \texttt{⟨⟨−⟩} and \texttt{⟨−⟩⟩}; the PDF of the paper draws them, in this
order, as \texttt{⟨M⟩}, \texttt{⟩M⟨}, \texttt{⟨M⟨} and \texttt{⟩M⟩}, with doubled brackets. A composite of maps is written
either along arrows, \texttt{X -{}-f-{}-> Y -{}-g-{}-> Z}, or as \texttt{f ; g}, both meaning ``$f$, then
$g$''. Subscripts are written with an underscore, as in \texttt{θ\_\{M,N\}}.
"""


def main() -> None:
    data = json.loads((HERE / "dag.json").read_text(encoding="utf-8"))
    nodes = {n["id"]: n for n in data["nodes"]}
    shown: set[str] = set()
    for _, _, _, ids in CHAPTERS:
        for i in ids:
            if i not in nodes:
                raise SystemExit(f"unknown node {i}")
            if i in shown:
                raise SystemExit(f"node listed twice: {i}")
            shown.add(i)
    missing = [i for i in shown if i not in TITLES]
    if missing:
        raise SystemExit(f"nodes without a title: {missing}")
    # every target and everything a target uses directly must be shown (Mathlib leaves aside)
    for t in data["targets"]:
        direct = set(nodes[t]["stmt_deps"]) | set(nodes[t]["proof_deps"])
        for st in nodes[t]["proof"]:
            direct |= set(st["uses"])
        lost = sorted(d for d in direct | {t} if d not in shown and not d.startswith("mathlib_"))
        if lost:
            raise SystemExit(f"target {t}: not shown: {lost}")

    chapters_dir = HERE / "src" / "chapters"
    chapters_dir.mkdir(parents=True, exist_ok=True)
    content = [INTRO.replace("REPO_URL_PLACEHOLDER", REPO_URL)]
    for slug, title, intro, ids in CHAPTERS:
        body = [rf"\chapter{{{esc(title)}}}", rf"\label{{chap:{slug}}}", "", esc(intro), ""]
        for i in ids:
            body.append(render_node(nodes[i], shown, nodes))
        (chapters_dir / f"{slug}.tex").write_text("\n".join(body), encoding="utf-8")
        content.append(rf"\input{{{slug}}}")
    (HERE / "src" / "content.tex").write_text("\n".join(content) + "\n", encoding="utf-8")

    # index used by postprocess.py: Lean declaration -> (file, line) in this repository
    index: dict[str, list] = {}
    for i in sorted(shown):
        n = nodes[i]
        cands = [n] + [nodes[h] for h in (i + "_lower", i + "_upper") if h in nodes]
        for c in cands:
            if not has_lean(c):
                continue
            path = lean_path(c["lean"]["module"])
            src = path.read_text(encoding="utf-8").split("\n")
            for decl in c["lean"]["declarations"]:
                short = decl.split(".")[-1]
                pat = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+|private\s+|protected\s+|scoped\s+)*"
                                 r"(?:theorem|lemma|def|abbrev|structure|class|instance|inductive)\s+"
                                 r"(?:[\w.'«»₀-₉]+\.)?" + re.escape(short) + r"(?![\w'₀-₉])")
                line = next((k + 1 for k, l in enumerate(src) if pat.match(l)), None)
                index[decl] = [str(path.relative_to(ROOT)), line]
    (HERE / "lean_index.json").write_text(json.dumps(index, ensure_ascii=False, indent=1), encoding="utf-8")
    unresolved = [d for d, (_, line) in index.items() if line is None]
    print(f"{len(shown)} nodes in {len(CHAPTERS)} chapters; {len(index)} Lean declarations indexed, "
          f"{len(unresolved)} without a line number: {unresolved[:8]}")


if __name__ == "__main__":
    main()
