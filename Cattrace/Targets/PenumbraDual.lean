import Cattrace.Paper.PenumbraDualPair

/-!
# Lemma 5.2: a penumbra carries a dual pair of 1-cells to a dual pair in `T`

Source: J. A. Campbell, K. Ponto, *Iterated traces in 2-categories and Lefschetz theorems*
(arXiv:1908.07497; `literature/iterated_traces-src/iterated_traces.tex`), Lemma 5.2
(`lem:penumbra_dual`), lines 799-803, Section 5 "Umbras and iterated traces"; its proof, lines
805-821, and the two triangle diagrams of the figure `fig:penumbra_dual`, lines 867-905. PDF
`literature/1908.07497.pdf`, Section 5. DAG node `lem_penumbra_dual`; a target of `GOAL.md` (row
"Lemma 5.2").

The paper's statement, word for word (lines 800-802):

> **Lemma 5.2.** If `(N, M)` is a dual pair and `(⟨−⟩, ⟨⟨−⟩⟩, ⟨⟨−⟩, ⟨−⟩⟩)` is a penumbra, then
> `(⟨N⟩, ⟨⟨M⟩⟩)` is a dual pair in `T`.

Its proof (lines 805-821) names the duality data:

> The coevaluation and evaluation for `(⟨N⟩, ⟨⟨M⟩⟩)` are the composites
> `I --ι_⟨⟨--> ⟨⟨U_A⟩ --⟨⟨η_N⟩--> ⟨⟨N ⊙ M⟩ --κ_⟨⟨--> ⟨N⟩ ⊗ ⟨⟨M⟩⟩` and
> `⟨⟨M⟩⟩ ⊗ ⟨N⟩ --λ_⟩⟩--> ⟨M ⊙ N⟩⟩ --⟨ε_N⟩⟩--> ⟨U_A⟩⟩ --ι_⟩⟩--> I`.
> The triangle diagrams are in Figure `fig:penumbra_dual`. All small regions commute by definition
> of a penumbra or a dual pair.

## The statement in Lean

The hypotheses are exactly the paper's. `B` is a bicategory, `T` a monoidal category (monoidal only:
Definition 5.1 asks for no symmetry), `P : Penumbra B T` a penumbra (Definition 5.1,
`Cattrace.Paper.Penumbra`), `A` a 0-cell of `B`, `N M : A ⟶ A` two 1-cells of `B(A, A)`, and
`adj : N ⊣ M` the dual pair `(N, M)` of Definition 2.9: Mathlib's `CategoryTheory.Bicategory.Adjunction N M`
(DAG node `def_dual_pair`), with `adj.unit = η_N : 𝟙 A ⟶ N ≫ M` the coevaluation,
`adj.counit = ε_N : M ≫ N ⟶ 𝟙 A` the evaluation, and the triangle identities `adj.left_triangle`
(T1) and `adj.right_triangle` (T2). Both `N` and `M` are endomorphism 1-cells of the one 0-cell `A`,
because the functors of a penumbra are defined on the categories `B(A, A)` only, so `⟨N⟩` and
`⟨⟨M⟩⟩` exist for no other 1-cells, and the paper's proof uses `U_A` for both the coevaluation and
the evaluation of `(N, M)`.

The paper's `M ⊙ N` is `M ≫ N`, `U_A` is `𝟙 A`, and `⟨−⟩`, `⟨⟨−⟩⟩`, `⟨⟨−⟩`, `⟨−⟩⟩` are `P.sh A`,
`P.dsh A`, `P.csh A`, `P.esh A`; in `T`, `I` is `𝟙_ T`, `id ⊗ f` is `X ◁ f`, `f ⊗ id` is `f ▷ X`,
and `a_T`, `l_T`, `r_T` are `α_`, `λ_`, `ρ_` (see the module docstring of `Cattrace.Paper.Penumbra`
for the whole translation). Composition is diagrammatic, `f ≫ g` = "`f` then `g`".

The conclusion, "`(⟨N⟩, ⟨⟨M⟩⟩)` is a dual pair in `T`" with the coevaluation and evaluation of the
proof, is Definition 2.1 (DAG node `def_symm_mon_duality`), Mathlib's
`CategoryTheory.ExactPairing ⟨N⟩ ⟨⟨M⟩⟩` with `coevaluation' := coev` and `evaluation' := ev`: that
is, the two duality identities

* (D1) `coev ▷ ⟨N⟩ ≫ (α_ ⟨N⟩ ⟨⟨M⟩⟩ ⟨N⟩).hom ≫ ⟨N⟩ ◁ ev = (λ_ ⟨N⟩).hom ≫ (ρ_ ⟨N⟩).inv`
  (`ExactPairing.evaluation_coevaluation'`), and
* (D2) `⟨⟨M⟩⟩ ◁ coev ≫ (α_ ⟨⟨M⟩⟩ ⟨N⟩ ⟨⟨M⟩⟩).inv ≫ ev ▷ ⟨⟨M⟩⟩ = (ρ_ ⟨⟨M⟩⟩).hom ≫ (λ_ ⟨⟨M⟩⟩).inv`
  (`ExactPairing.coevaluation_evaluation'`),

each equivalent, as the unitors are isomorphisms, to the outer boundary of one triangle diagram of
the figure `fig:penumbra_dual` (DAG node, step 4).

## Main declaration

* `Cattrace.penumbra_dualPair`, the target: (D1) and (D2) for the two composites, written out, so
  that its type alone says the paper's lemma: *these* maps make `(⟨N⟩, ⟨⟨M⟩⟩)` a dual pair.

The duality data `Cattrace.Penumbra.dualCoevaluation`, `Cattrace.Penumbra.dualEvaluation`, the two
identities `Cattrace.Penumbra.dual_evaluation_coevaluation` (D1) and
`Cattrace.Penumbra.dual_coevaluation_evaluation` (D2), from which the target is proved, and the dual
pair as a term `Cattrace.penumbraDualPair : ExactPairing ⟨N⟩ ⟨⟨M⟩⟩`, which Theorem 5.5 takes traces
with, are in `Cattrace.Paper.PenumbraDualPair` (DAG node `def_penumbra_dual_pair`).

## Design

* **The target is a `Prop` with the composites written out, not the `ExactPairing` term.** The
  comparator compares the *type* of the target declaration in `lean/Challenge.lean` with the
  library's and never its value. The type `ExactPairing ⟨N⟩ ⟨⟨M⟩⟩` is satisfied by any dual pair
  structure on these objects and does not say which coevaluation and evaluation the paper's lemma
  asserts; `GOAL.md` asks for the ones of the proof. The conjunction (D1) ∧ (D2) for the two
  composites says exactly that, and is exactly the content of "`(⟨N⟩, ⟨⟨M⟩⟩, coev, ev)` is a dual
  pair" (Definition 2.1; the `ExactPairing` fields). The locked statement in `Challenge.lean` uses
  only `Penumbra`, `Bicategory.Adjunction` and Mathlib's monoidal structure, which is why the two
  composites appear in it in full rather than through `dualCoevaluation` and `dualEvaluation`. The
  statement with the abbreviations is the conjunction of the two named theorems, and the target is
  proved from them.
* **A target module holds its target theorem and nothing else** (`dag/README.md` § Modules):
  `lean/Challenge.lean` imports what the target statements use and re-declares every target
  theorem, so it cannot import a target module; the data and lemmas of this target, which the
  statement of Theorem 5.5 uses, live in `Cattrace.Paper.PenumbraDualPair`
  (`coord/changes/penumbra_dual_split.md`).
-/

universe w v u v' u'

open CategoryTheory Bicategory MonoidalCategory

namespace Cattrace

variable {B : Type u} [Bicategory.{w, v} B] {T : Type u'} [Category.{v'} T] [MonoidalCategory T]

/-- **Lemma 5.2** (Campbell–Ponto, `lem:penumbra_dual`, `iterated_traces.tex` lines 799-803; DAG
node `lem_penumbra_dual`; target of `GOAL.md`): "If `(N, M)` is a dual pair and
`(⟨−⟩, ⟨⟨−⟩⟩, ⟨⟨−⟩, ⟨−⟩⟩)` is a penumbra, then `(⟨N⟩, ⟨⟨M⟩⟩)` is a dual pair in `T`", with the
coevaluation `I → ⟨⟨U_A⟩ → ⟨⟨N ⊙ M⟩ → ⟨N⟩ ⊗ ⟨⟨M⟩⟩` and the evaluation
`⟨⟨M⟩⟩ ⊗ ⟨N⟩ → ⟨M ⊙ N⟩⟩ → ⟨U_A⟩⟩ → I` of the paper's proof (lines 805-817).

Hypotheses: `B` a bicategory, `T` a monoidal category, `P` a penumbra on `B` valued in `T`
(Definition 5.1, `Cattrace.Penumbra`), `A` a 0-cell of `B`, `N M : A ⟶ A` 1-cells of `B(A, A)`, and
`adj : N ⊣ M` the dual pair `(N, M)` of Definition 2.9 (`CategoryTheory.Bicategory.Adjunction N M`:
`adj.unit = η_N : 𝟙 A ⟶ N ≫ M`, `adj.counit = ε_N : M ≫ N ⟶ 𝟙 A`, triangle identities
`adj.left_triangle`, `adj.right_triangle`).

Conclusion: `(⟨N⟩, ⟨⟨M⟩⟩)` with the coevaluation
`coev = P.iota_csh A ≫ (P.csh A).map adj.unit ≫ P.kappa_csh N M : 𝟙_ T ⟶ ⟨N⟩ ⊗ ⟨⟨M⟩⟩` and the
evaluation `ev = P.lambda_esh M N ≫ (P.esh A).map adj.counit ≫ P.iota_esh A : ⟨⟨M⟩⟩ ⊗ ⟨N⟩ ⟶ 𝟙_ T`
is a dual pair in `T` in the sense of Definition 2.1 (`CategoryTheory.ExactPairing ⟨N⟩ ⟨⟨M⟩⟩`),
that is, the two duality identities hold: the first conjunct is (D1),
`coev ▷ ⟨N⟩ ≫ (α_ _ _ _).hom ≫ ⟨N⟩ ◁ ev = (λ_ ⟨N⟩).hom ≫ (ρ_ ⟨N⟩).inv`
(`ExactPairing.evaluation_coevaluation'`), the second is (D2),
`⟨⟨M⟩⟩ ◁ coev ≫ (α_ _ _ _).inv ≫ ev ▷ ⟨⟨M⟩⟩ = (ρ_ ⟨⟨M⟩⟩).hom ≫ (λ_ ⟨⟨M⟩⟩).inv`
(`ExactPairing.coevaluation_evaluation'`). The composites are written out so that the type says
the paper's lemma by itself; they are `Penumbra.dualCoevaluation P adj` and
`Penumbra.dualEvaluation P adj`, and the two conjuncts are `Penumbra.dual_evaluation_coevaluation`
and `Penumbra.dual_coevaluation_evaluation` (`Cattrace.Paper.PenumbraDualPair`), whose docstrings
carry the proof (the regions of the two diagrams of the figure `fig:penumbra_dual`). The dual pair
as a term of `ExactPairing ⟨N⟩ ⟨⟨M⟩⟩`, for Theorem 5.5 to take traces with, is
`Cattrace.penumbraDualPair P adj`, in the same module. -/
theorem penumbra_dualPair (P : Penumbra B T) {A : B} {N M : A ⟶ A} (adj : N ⊣ M) :
    ((P.iota_csh A ≫ (P.csh A).map adj.unit ≫ P.kappa_csh N M) ▷ (P.sh A).obj N ≫
        (α_ ((P.sh A).obj N) ((P.dsh A).obj M) ((P.sh A).obj N)).hom ≫
        (P.sh A).obj N ◁ (P.lambda_esh M N ≫ (P.esh A).map adj.counit ≫ P.iota_esh A) =
      (λ_ ((P.sh A).obj N)).hom ≫ (ρ_ ((P.sh A).obj N)).inv) ∧
    ((P.dsh A).obj M ◁ (P.iota_csh A ≫ (P.csh A).map adj.unit ≫ P.kappa_csh N M) ≫
        (α_ ((P.dsh A).obj M) ((P.sh A).obj N) ((P.dsh A).obj M)).inv ≫
        (P.lambda_esh M N ≫ (P.esh A).map adj.counit ≫ P.iota_esh A) ▷ (P.dsh A).obj M =
      (ρ_ ((P.dsh A).obj M)).hom ≫ (λ_ ((P.dsh A).obj M)).inv) :=
  ⟨P.dual_evaluation_coevaluation adj, P.dual_coevaluation_evaluation adj⟩

end Cattrace
