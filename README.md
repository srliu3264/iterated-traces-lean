# Iterated traces in 2-categories, in Lean 4

A Lean 4 formalization of the main results of

> J. A. Campbell and K. Ponto, *Iterated traces in 2-categories and Lefschetz theorems*,
> Algebr. Geom. Topol. 22 (2022) 815–879, [arXiv:1908.07497](https://arxiv.org/abs/1908.07497).

The main theorem of the paper says that in a symmetric monoidal bicategory whose objects are
2-dualizable, the two ways of taking an iterated trace of a 2-cell `φ : X ⊙ Y → Y ⊙ X` agree.
This repository proves it in Lean, together with the results of the paper it rests on, on top of
[Mathlib](https://github.com/leanprover-community/mathlib4).

- **Paper about this formalization:** [`paper/iterated-traces-lean.pdf`](paper/iterated-traces-lean.pdf)
- **Blueprint** (statements, proofs in words, dependency graph): [`docs/blueprint/`](docs/blueprint/index.html)
- **Statements:** [`Challenge.lean`](Challenge.lean)
- **How it was checked:** [`VERIFICATION.md`](VERIFICATION.md)

The formalization was produced by AI agents; see [How this was produced](#how-this-was-produced).

## What is proved

Nine statements. All are proved with no `sorry`, from the axioms `propext`, `Quot.sound` and
`Classical.choice` only.

| Paper | Statement in one line | Lean declaration | Setting |
|---|---|---|---|
| Lemma 5.2 | A penumbra sends a dual pair `(N, M)` of 1-cells to a dual pair `(⟨N⟩, ⟨⟨M⟩⟩)` of objects. | [`Cattrace.penumbra_dualPair`](Cattrace/Targets/PenumbraDual.lean) | any bicategory |
| Theorem 5.5 | For an umbra, the two iterated traces of `φ : M ⊙ N → N ⊙ M` agree. | [`Cattrace.umbra_iteratedTrace_comm`](Cattrace/Targets/MainUmbra.lean) | any bicategory |
| Proposition 6.11 | If all 0-cells are 1-dualizable, `M ↦ C ⊙ (M ⊗ U) ⊙ b ⊙ E` is a shadow with values in `B(I, I)`. | [`Cattrace.shadowOfSymmetricMonoidal`](Cattrace/Targets/ShadowOfSymmetricMonoidal.lean) | quasistrict |
| Theorem 6.18 | If all 0-cells are 2-dualizable, `B` carries an umbra with values in `B(I, I)`. | [`Cattrace.umbraOfSymmetricMonoidal`](Cattrace/Targets/MonoidalToUmbra.lean) | quasistrict |
| Theorem 1.1 | If all 0-cells are 2-dualizable, the two iterated traces of `φ : X ⊙ Y → Y ⊙ X` agree. | [`Cattrace.iteratedTrace_comm`](Cattrace/Targets/MainTheorem.lean) | quasistrict |
| Lemma 4.11 | `χ(⟨M⟩) = tr(χ(M))`: the Euler characteristic of the shadow of `M` is the trace of the Euler characteristic of `M`. | [`Cattrace.eulerChar_shadow_eq_trace_eulerChar`](Cattrace/Targets/EulerCharShadow.lean) | quasistrict |
| Theorem 4.16 | Lefschetz reciprocity: `tr(tr_Q(f)) = tr(tr_N(f*))`, where `f*` is the mate of `f`. | [`Cattrace.lefschetzReciprocity`](Cattrace/Targets/LefschetzReciprocity.lean) | quasistrict |
| Text after Def. 6.3 | For a commutative ring `k`, the bicategory of `k`-algebras, bimodules and bimodule maps is a symmetric monoidal bicategory. | [`Cattrace.moritaSymmetricMonoidal`](Cattrace/Targets/MoritaSymmetricMonoidal.lean) | fully weak |
| Theorem 1.1 | The main theorem again, for fully weak symmetric monoidal bicategories. | [`Cattrace.iteratedTrace_comm_weak`](Cattrace/Targets/MainTheoremWeak.lean) | fully weak |

"Quasistrict" and "fully weak" are two meanings of "symmetric monoidal bicategory":

- **Fully weak** is the general definition that the paper cites from Stay: the tensor product is
  a pseudofunctor, associativity and units hold up to equivalences, and those are related by
  invertible 2-cells that satisfy coherence equations.
- **Quasistrict** is the same structure with most of it required to be an identity (a strict
  2-category, a strictly associative and unital tensor product, a braiding that squares to the
  identity). The paper's own proofs are written as if this were the case.

Every quasistrict structure is a fully weak one, so the last row is the strongest form of the
main theorem. The middle rows were proved first, in the quasistrict setting.

The main theorem, in words. Let `B` be a symmetric monoidal bicategory with unit object `I`,
and choose for every object `A` a dual `A*` with coevaluation `C : I → A ⊗ A*` and evaluation
`E : A* ⊗ A → I`, invertible triangle 2-cells, and right adjoints `C*` and `E*`. For `M : A → A`
put `⟨M⟩ = C ⊙ (M ⊗ id) ⊙ b ⊙ E` and `⟨⟨M⟩⟩ = E* ⊙ b ⊙ (M ⊗ id) ⊙ C*`, two objects of the
symmetric monoidal category `B(I, I)`. Let `X` have a left adjoint and `Y` a right adjoint, and
let `φ : X ⊙ Y → Y ⊙ X`. Then the trace of `tr_X(φ) : ⟨Y⟩ → ⟨Y⟩` equals the trace of
`tr_Y(φ) : ⟨⟨X⟩⟩ → ⟨⟨X⟩⟩`, as endomorphisms of the unit of `B(I, I)`.

### What is not proved here

- That the objects of the Morita bicategory are 2-dualizable. So the main theorem is not yet
  applied to that example.
- The coherence theorem that every fully weak symmetric monoidal bicategory is equivalent to a
  quasistrict one. The fully weak form of the main theorem is proved directly instead.
- The applications of the paper to dg-categories and spectra (Section 4, apart from Lemma 4.11
  and Theorem 4.16), Sections 3, 7 and 8, and the examples.

## How it was checked

In short (details in [`VERIFICATION.md`](VERIFICATION.md)):

- The project that produced the library ran Lean's Comparator on all nine statements against
  [`Challenge.lean`](Challenge.lean) on 2026-12-03. It accepted them. The Lean files of this
  repository are byte for byte the files of that commit.
- This repository has not been built from scratch as a whole. Two of the nine targets, with the
  438 modules they need, were built from this repository on a laptop, and built without error.
- A script that needs no Lean ([`scripts/check_sources.py`](scripts/check_sources.py)) confirms
  that the repository holds exactly the modules the nine targets import, and that none of them
  contains `sorry`, `admit`, `native_decide` or an `axiom`.
- Lemma 5.2 and Theorem 5.5 are also available as a small separate repository whose statement
  file imports only Mathlib, checked there by Comparator in its sandbox with five kernels:
  <https://github.com/srliu3264/cattrace-umbra>.
- No mathematician has reviewed the formal statements against the paper. The project's agents
  did, and their review is in [`docs/statement-review.md`](docs/statement-review.md).

## Size

The library is large, because most of it is machine-written case analysis.

| Directory | Files | Lines | Content |
|---|---:|---:|---|
| `Cattrace/Targets/` | 9 | 1,454 | The nine target theorems, one per file. |
| `Cattrace/Monoidal/` | 9 | 1,915 | Traces and dual pairs in monoidal categories. |
| `Cattrace/Combinatorics/` | 3 | 1,705 | Matsumoto's theorem and Tits' solution of the word problem for the symmetric group, and galleries of linear extensions of a finite poset: the combinatorial half of a coherence argument used for Theorem 6.18. |
| `Cattrace/DoubleCategory/` | 47 | 22,083 | Double categories; Shulman's theorem that a fibrant symmetric monoidal double category has a symmetric monoidal horizontal bicategory. |
| `Cattrace/Paper/` | 5,420 | 1,301,536 | The paper's notions and intermediate results: penumbras, umbras, the two shadows, the squares of Theorem 6.18. |
| `Cattrace/Bicategory/` | 7,847 | 2,848,007 | Shadows, twisted traces, mates; monoidal, braided, sylleptic and symmetric monoidal bicategories (weak and quasistrict); dualizable 0-cells; the Morita bicategory. |
| **Total** | **13,335** | **4,176,700** | 857 MiB of Lean source. |

The definitions and the statements are short and can be read directly. The bulk is the proof of
Theorem 6.18: checking that long composites of structural 2-cells in a monoidal bicategory are
equal. The paper settles these by drawing diagrams and saying that their regions commute by
naturality. In Lean every such equation is proved step by step, and much of that was generated
by programs the agents wrote. Those proofs are not meant to be read.

## Where to start reading

1. [`Challenge.lean`](Challenge.lean): the nine statements, with `sorry` for the proofs. It
   imports the modules that define what the statements use.
2. The definitions, in the order of the paper:
   [`Shadow`](Cattrace/Bicategory/Shadow.lean),
   [`TwistedTrace`](Cattrace/Bicategory/TwistedTrace.lean),
   [`Penumbra`](Cattrace/Paper/Penumbra.lean),
   [`Umbra`](Cattrace/Paper/Umbra.lean),
   the fully weak classes under [`Cattrace/Bicategory/Monoidal/Weak/`](Cattrace/Bicategory/Monoidal/Weak),
   the quasistrict classes in
   [`Basic`](Cattrace/Bicategory/Monoidal/Basic.lean),
   [`Braided`](Cattrace/Bicategory/Monoidal/Braided.lean),
   [`Sylleptic`](Cattrace/Bicategory/Monoidal/Sylleptic.lean) and
   [`Symmetric`](Cattrace/Bicategory/Monoidal/Symmetric.lean),
   and dualizable 0-cells in
   [`Dualizable`](Cattrace/Bicategory/Monoidal/Dualizable.lean) and
   [`TwoDualizable`](Cattrace/Bicategory/Monoidal/TwoDualizable.lean).
3. The construction of the umbra of Theorem 6.18:
   [`UmbraOfSymmetricMonoidalData`](Cattrace/Paper/UmbraOfSymmetricMonoidalData.lean).
4. The [blueprint](docs/blueprint/index.html) for the statements and proofs in words, and the
   [graph explorer](docs/dag-explorer.html) for the full dependency graph.

Most files carry long docstrings written during the project. They point into the project's
working repository, which is not part of this one: `iterated_traces.tex` with line numbers is
the paper's LaTeX source on arXiv, "DAG node" refers to the dependency graph in
[`blueprint/dag.json`](blueprint/dag.json), and paths under `coord/`, `dag/`, `stages/` and
`literature/` are files of the working repository.

## Building

Lean and Mathlib `v4.35.0`; `elan` installs the toolchain named in `lean-toolchain`.

```sh
lake exe cache get        # Mathlib's build cache, a few GB
lake build Cattrace.Targets.MainUmbra                   # Theorem 5.5: seconds
lake build Cattrace.Targets.MoritaSymmetricMonoidal     # 77 modules: about a minute
lake build Cattrace.Targets.ShadowOfSymmetricMonoidal   # 370 modules: about ten minutes
lake build TargetsCheck                                 # everything; see below
```

The times are from a 12-core laptop using three threads. Building everything is a large job.
The project built on a 96-core machine with over a terabyte of memory, and recorded several
hours for a rebuild of the targets' modules at 48 threads when there were half as many as now.
How much memory the largest modules need was not recorded. Do not expect the whole library to
build on a laptop or on a hosted CI runner; this repository's CI does not try.

To compare the library with the statements yourself, after a full build:

```sh
lake comparator --config comparator.json
```

## Repository map

| Path | Content |
|---|---|
| `Cattrace/` | The library: the 13,335 modules that the nine targets import. |
| `Challenge.lean` | The nine statements, as locked during the project. |
| `TargetsCheck.lean` | Imports the nine target modules; the "solution" side for Comparator. |
| `comparator.json` | Names the statements Comparator compares and the permitted axioms. |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | Lean project configuration. |
| `paper/` | A paper about the formalization (LaTeX and PDF). |
| `blueprint/` | Sources of the blueprint and of the graph explorer; `blueprint/dag.json` is the project's dependency graph of statements. |
| `docs/` | The built blueprint and explorer, the project's statement review, its list of targets, and an account of how the formalization was produced. |
| `scripts/check_sources.py` | Checks on the sources that need no Lean. |
| `formalization.yaml` | Provenance, scope, production and review, in the `formalization.yaml` v0.4 format. |
| `VERIFICATION.md` | What was checked, where, and what was not. |

## How this was produced

The Lean code was written by AI agents, with no Lean written by a person.

- A person chose the paper and the results to formalize, decided questions of scope and of
  reading (for example, that the paper's symmetric monoidal bicategories may first be taken
  quasistrict, and later that the main theorem must also be proved in the fully weak setting),
  and provided documents.
- The work was done by Claude Code sessions (models Claude Fable 5.1 and 5.2) under a set of
  role contracts called SHEAF: one session that builds and merges, four lead sessions, and up
  to thirty-two worker agents. They first wrote a dependency graph of statements with proofs in
  words taken from the paper, then the Lean statements, then the Lean proofs.
- The run lasted from 2026-10-24 to 2026-12-03, with two interruptions.
- Each target statement was compared with the paper by an agent that had not written it.

More in [`docs/production.md`](docs/production.md) and [`formalization.yaml`](formalization.yaml).

## Licence

The contents of this repository are released under the Apache License 2.0; see
[`LICENSE`](LICENSE). The paper that is formalized, the other works that the docstrings cite, and
Mathlib keep their own licences.
