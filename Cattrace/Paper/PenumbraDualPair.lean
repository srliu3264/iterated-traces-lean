import Cattrace.Paper.Penumbra
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The dual pair `(⟨N⟩, ⟨⟨M⟩⟩)` of Lemma 5.2

Source: J. A. Campbell, K. Ponto, *Iterated traces in 2-categories and Lefschetz theorems*
(arXiv:1908.07497; `literature/iterated_traces-src/iterated_traces.tex`), the proof of Lemma 5.2
(`lem:penumbra_dual`), lines 805-821, Section 5 "Umbras and iterated traces", which names the duality
data of the pair, and the two triangle diagrams of the figure `fig:penumbra_dual`, lines 867-905,
which prove the duality identities. PDF `literature/1908.07497.pdf`, Section 5. DAG node
`def_penumbra_dual_pair`. The statement of Lemma 5.2 itself, the target `Cattrace.penumbra_dualPair`,
is in `Cattrace.Targets.PenumbraDual` (DAG node `lem_penumbra_dual`) and is proved from the two
identities of this module.

The paper's proof (lines 805-821):

> The coevaluation and evaluation for `(⟨N⟩, ⟨⟨M⟩⟩)` are the composites
> `I --ι_⟨⟨--> ⟨⟨U_A⟩ --⟨⟨η_N⟩--> ⟨⟨N ⊙ M⟩ --κ_⟨⟨--> ⟨N⟩ ⊗ ⟨⟨M⟩⟩` and
> `⟨⟨M⟩⟩ ⊗ ⟨N⟩ --λ_⟩⟩--> ⟨M ⊙ N⟩⟩ --⟨ε_N⟩⟩--> ⟨U_A⟩⟩ --ι_⟩⟩--> I`.
> The triangle diagrams are in Figure `fig:penumbra_dual`. All small regions commute by definition
> of a penumbra or a dual pair.

## The definitions in Lean

`B` is a bicategory, `T` a monoidal category (monoidal only: Definition 5.1 asks for no symmetry),
`P : Penumbra B T` a penumbra (Definition 5.1, `Cattrace.Paper.Penumbra`), `A` a 0-cell of `B`,
`N M : A ⟶ A` two 1-cells of `B(A, A)`, and `adj : N ⊣ M` the dual pair `(N, M)` of Definition 2.9:
Mathlib's `CategoryTheory.Bicategory.Adjunction N M` (DAG node `def_dual_pair`), with
`adj.unit = η_N : 𝟙 A ⟶ N ≫ M` the coevaluation, `adj.counit = ε_N : M ≫ N ⟶ 𝟙 A` the evaluation,
and the triangle identities `adj.left_triangle` (T1) and `adj.right_triangle` (T2). Both `N` and `M`
are endomorphism 1-cells of the one 0-cell `A`, because the functors of a penumbra are defined on the
categories `B(A, A)` only, so `⟨N⟩` and `⟨⟨M⟩⟩` exist for no other 1-cells, and the paper's proof
uses `U_A` for both the coevaluation and the evaluation of `(N, M)`.

The paper's `M ⊙ N` is `M ≫ N`, `U_A` is `𝟙 A`, and `⟨−⟩`, `⟨⟨−⟩⟩`, `⟨⟨−⟩`, `⟨−⟩⟩` are `P.sh A`,
`P.dsh A`, `P.csh A`, `P.esh A`; in `T`, `I` is `𝟙_ T`, `id ⊗ f` is `X ◁ f`, `f ⊗ id` is `f ▷ X`,
and `a_T`, `l_T`, `r_T` are `α_`, `λ_`, `ρ_` (see the module docstring of `Cattrace.Paper.Penumbra`
for the whole translation). Composition is diagrammatic, `f ≫ g` = "`f` then `g`".

"`(⟨N⟩, ⟨⟨M⟩⟩)` is a dual pair in `T`" with the coevaluation and evaluation of the proof is
Definition 2.1 (DAG node `def_symm_mon_duality`), Mathlib's `CategoryTheory.ExactPairing ⟨N⟩ ⟨⟨M⟩⟩`
with `coevaluation' := coev` and `evaluation' := ev`: that is, the two duality identities

* (D1) `coev ▷ ⟨N⟩ ≫ (α_ ⟨N⟩ ⟨⟨M⟩⟩ ⟨N⟩).hom ≫ ⟨N⟩ ◁ ev = (λ_ ⟨N⟩).hom ≫ (ρ_ ⟨N⟩).inv`
  (`ExactPairing.evaluation_coevaluation'`), and
* (D2) `⟨⟨M⟩⟩ ◁ coev ≫ (α_ ⟨⟨M⟩⟩ ⟨N⟩ ⟨⟨M⟩⟩).inv ≫ ev ▷ ⟨⟨M⟩⟩ = (ρ_ ⟨⟨M⟩⟩).hom ≫ (λ_ ⟨⟨M⟩⟩).inv`
  (`ExactPairing.coevaluation_evaluation'`),

each equivalent, as the unitors are isomorphisms, to the outer boundary of one triangle diagram of
the figure `fig:penumbra_dual` (DAG node `lem_penumbra_dual`, step 4).

## Main declarations

* `Cattrace.Penumbra.dualCoevaluation P adj : 𝟙_ T ⟶ ⟨N⟩ ⊗ ⟨⟨M⟩⟩`, the paper's coevaluation
  `ι_⟨⟨ ; ⟨⟨η_N⟩ ; κ_⟨⟨`, and `Cattrace.Penumbra.dualEvaluation P adj : ⟨⟨M⟩⟩ ⊗ ⟨N⟩ ⟶ 𝟙_ T`,
  the paper's evaluation `λ_⟩⟩ ; ⟨ε_N⟩⟩ ; ι_⟩⟩`: data, with no `sorry`.
* `Cattrace.Penumbra.dual_evaluation_coevaluation` (D1) and
  `Cattrace.Penumbra.dual_coevaluation_evaluation` (D2): the two identities, each a named theorem
  whose docstring is its proof from the regions of the paper's diagram (DAG node `lem_penumbra_dual`,
  steps 5-11 and 12-18); the Lean proofs follow those docstrings region by region, with the
  `reassoc` forms of the `Penumbra` fields and the triangle identities of `adj` unfolded from `⊗≫`
  to the associator. They are the two conjuncts of the target `Cattrace.penumbra_dualPair`.
* `Cattrace.penumbraDualPair P adj : ExactPairing ⟨N⟩ ⟨⟨M⟩⟩`, the dual pair as a term, for
  Theorem 5.5 (`Cattrace.umbra_iteratedTrace_comm`) to take traces with
  (`CategoryTheory.ExactPairing.trace`, `traceDual` in `Cattrace.Monoidal.Trace` take
  `(p : ExactPairing X Y)` explicitly). Its data are the two composites; only its two proof fields
  refer to the theorems above.
* `Cattrace.penumbraDualPair_coevaluation'`, `Cattrace.penumbraDualPair_evaluation'`: the two
  components of the bundle, by `rfl` (`simp`).

## Design

* **A module of its own.** These declarations were stated with the target in
  `Cattrace.Targets.PenumbraDual` and moved here on 2026-10-25 (`coord/changes/penumbra_dual_split.md`):
  a target module holds its target theorem and nothing else (`dag/README.md` § Modules), because
  `lean/Challenge.lean` imports what the target statements use and re-declares every target theorem,
  so it cannot import a target module, and the statement of Theorem 5.5 uses `penumbraDualPair`.
* **No hollow definition.** `penumbraDualPair`'s data are the two composites; its proof fields are
  the two theorems, each a named declaration with the proof in its docstring (`AGENTS.md` §5).
* As in `Cattrace.Paper.Penumbra`, with both `Bicategory` and `MonoidalCategory` open, `α_`, `λ_`,
  `ρ_` on objects of `T` are written with explicit arguments, and the bicategory's isomorphisms are
  named `Bicategory.associator`, `Bicategory.leftUnitor`, `Bicategory.rightUnitor` in the
  docstrings. `◁` and `▷` resolve by type.
-/

universe w v u v' u'

open CategoryTheory Bicategory MonoidalCategory

namespace Cattrace

variable {B : Type u} [Bicategory.{w, v} B] {T : Type u'} [Category.{v'} T] [MonoidalCategory T]

namespace Penumbra

variable (P : Penumbra B T) {A : B} {N M : A ⟶ A}

/-- The coevaluation of the dual pair `(⟨N⟩, ⟨⟨M⟩⟩)` of Lemma 5.2 (Campbell–Ponto, proof of Lemma
5.2, first display, `iterated_traces.tex` lines 806-810; DAG node `lem_penumbra_dual`, step 2):
the composite `I --ι_⟨⟨--> ⟨⟨U_A⟩ --⟨⟨η_N⟩--> ⟨⟨N ⊙ M⟩ --κ_⟨⟨--> ⟨N⟩ ⊗ ⟨⟨M⟩⟩`, where
`ι_⟨⟨ = P.iota_csh A` is the unit map of the penumbra, `⟨⟨η_N⟩ = (P.csh A).map adj.unit` is the
functor `⟨⟨−⟩` applied to the coevaluation `η_N : 𝟙 A ⟶ N ≫ M` of the dual pair `(N, M)`, and
`κ_⟨⟨ = P.kappa_csh N M` is the splitting map at `(N, M)`. -/
def dualCoevaluation (adj : N ⊣ M) : 𝟙_ T ⟶ (P.sh A).obj N ⊗ (P.dsh A).obj M :=
  P.iota_csh A ≫ (P.csh A).map adj.unit ≫ P.kappa_csh N M

/-- The evaluation of the dual pair `(⟨N⟩, ⟨⟨M⟩⟩)` of Lemma 5.2 (Campbell–Ponto, proof of Lemma
5.2, second display, `iterated_traces.tex` lines 811-817; DAG node `lem_penumbra_dual`, step 3):
the composite `⟨⟨M⟩⟩ ⊗ ⟨N⟩ --λ_⟩⟩--> ⟨M ⊙ N⟩⟩ --⟨ε_N⟩⟩--> ⟨U_A⟩⟩ --ι_⟩⟩--> I`, where
`λ_⟩⟩ = P.lambda_esh M N` is the merging map at `(M, N)`, `⟨ε_N⟩⟩ = (P.esh A).map adj.counit` is
the functor `⟨−⟩⟩` applied to the evaluation `ε_N : M ≫ N ⟶ 𝟙 A` of the dual pair `(N, M)`, and
`ι_⟩⟩ = P.iota_esh A` is the counit map of the penumbra. -/
def dualEvaluation (adj : N ⊣ M) : (P.dsh A).obj M ⊗ (P.sh A).obj N ⟶ 𝟙_ T :=
  P.lambda_esh M N ≫ (P.esh A).map adj.counit ≫ P.iota_esh A

/-- (D1), the first duality identity of `(⟨N⟩, ⟨⟨M⟩⟩, coev, ev)` (Campbell–Ponto, Lemma 5.2 and
the first diagram of the figure `fig:penumbra_dual`, `iterated_traces.tex` lines 868-886; DAG node
`lem_penumbra_dual`, steps 5-11), in the form of Mathlib's `ExactPairing.evaluation_coevaluation'`:
`(coev ⊗ id) ; a_T ; (id ⊗ ev) = l_T ; r_T⁻¹ : I ⊗ ⟨N⟩ → ⟨N⟩ ⊗ I`. Since `r_T` is an isomorphism,
it is equivalent to (D1') `(coev ⊗ id) ; a_T ; (id ⊗ ev) ; r_T = l_T : I ⊗ ⟨N⟩ → ⟨N⟩`, the outer
boundary of that diagram: its top row and right column against its left column and bottom row. The
paper: "All small regions commute by definition of a penumbra or a dual pair."

**Proof** (steps 5-11 of the node). Write `id` for `𝟙 ⟨N⟩`, compose diagrammatically, and write
`a_B = (Bicategory.associator N M N).hom`, `l_B = (Bicategory.leftUnitor N).hom`,
`r_B = (Bicategory.rightUnitor N).hom`. Expanding `coev` and `ev` and using that whiskering is
functorial (`MonoidalCategory.comp_whiskerRight`, `MonoidalCategory.whiskerLeft_comp`), the left
side of (D1') is
`L := (ι_⟨⟨ ▷ ⟨N⟩) ; (⟨⟨η_N⟩ ▷ ⟨N⟩) ; (κ_⟨⟨ ▷ ⟨N⟩) ; a_T ; (⟨N⟩ ◁ λ_⟩⟩) ; (⟨N⟩ ◁ ⟨ε_N⟩⟩) ; (⟨N⟩ ◁ ι_⟩⟩) ; r_T`.
Six regions of the diagram rewrite `L`, one at a time, by associativity of composition in `T`:

* Region C (top right square): `(κ_⟨⟨ ▷ ⟨N⟩) ; a_T ; (⟨N⟩ ◁ λ_⟩⟩) = λ_⟨⟩ ; ⟨a_B⟩ ; κ_⟨⟩` as maps
  `⟨⟨N ⊙ M⟩ ⊗ ⟨N⟩ → ⟨N⟩ ⊗ ⟨M ⊙ N⟩⟩`, with `κ_⟨⟨` at `(N, M)`, `λ_⟩⟩` at `(M, N)`, `λ_⟨⟩` at
  `(N ⊙ M, N)`, `κ_⟨⟩` at `(N, M ⊙ N)`: the penumbra square (P1) at `(M, N, P) := (N, M, N)`,
  `P.associativity_sh N M N`. Now
  `L = (ι_⟨⟨ ▷ ⟨N⟩) ; (⟨⟨η_N⟩ ▷ ⟨N⟩) ; λ_⟨⟩ ; ⟨a_B⟩ ; κ_⟨⟩ ; (⟨N⟩ ◁ ⟨ε_N⟩⟩) ; (⟨N⟩ ◁ ι_⟩⟩) ; r_T`.
* Region D (middle right square): `κ_⟨⟩ ; (⟨N⟩ ◁ ⟨ε_N⟩⟩) = ⟨N ◁ ε_N⟩ ; κ_⟨⟩` as maps
  `⟨N ⊙ (M ⊙ N)⟩ → ⟨N⟩ ⊗ ⟨U_A⟩⟩`, the first `κ_⟨⟩` at `(N, M ⊙ N)`, the second at `(N, U_A)`:
  naturality of `κ_⟨⟩` in its second argument at `ε_N`, `P.kappa_sh_natural_right N adj.counit`
  (with `⟨𝟙 N⟩ = id`, `Functor.map_id`). Now
  `L = (ι_⟨⟨ ▷ ⟨N⟩) ; (⟨⟨η_N⟩ ▷ ⟨N⟩) ; λ_⟨⟩ ; ⟨a_B⟩ ; ⟨N ◁ ε_N⟩ ; κ_⟨⟩ ; (⟨N⟩ ◁ ι_⟩⟩) ; r_T`.
* Region E (bottom right square): `κ_⟨⟩ ; (⟨N⟩ ◁ ι_⟩⟩) ; r_T = ⟨r_B⟩` as maps `⟨N ⊙ U_A⟩ → ⟨N⟩`,
  `κ_⟨⟩` at `(N, U_A)`: the penumbra square (P7) at `N`, `P.right_unitality_sh N`. Now
  `L = (ι_⟨⟨ ▷ ⟨N⟩) ; (⟨⟨η_N⟩ ▷ ⟨N⟩) ; λ_⟨⟩ ; ⟨a_B⟩ ; ⟨N ◁ ε_N⟩ ; ⟨r_B⟩`.
* Region B (top middle square): `(⟨⟨η_N⟩ ▷ ⟨N⟩) ; λ_⟨⟩ = λ_⟨⟩ ; ⟨η_N ▷ N⟩` as maps
  `⟨⟨U_A⟩ ⊗ ⟨N⟩ → ⟨(N ⊙ M) ⊙ N⟩`, the first `λ_⟨⟩` at `(N ⊙ M, N)`, the second at `(U_A, N)`:
  naturality of `λ_⟨⟩` in its first argument at `η_N`, `P.lambda_sh_natural_left adj.unit N`. Now
  `L = (ι_⟨⟨ ▷ ⟨N⟩) ; λ_⟨⟩ ; ⟨η_N ▷ N⟩ ; ⟨a_B⟩ ; ⟨N ◁ ε_N⟩ ; ⟨r_B⟩`.
* Region A (top left square): `(ι_⟨⟨ ▷ ⟨N⟩) ; λ_⟨⟩ ; ⟨l_B⟩ = l_T` as maps `I ⊗ ⟨N⟩ → ⟨N⟩`, `λ_⟨⟩`
  at `(U_A, N)`: the penumbra square (P5) at `N`, `P.left_unitality_sh N`. Since `l_B` is an
  isomorphism of `B(A, A)` and `⟨−⟩` a functor, `⟨l_B⟩` is an isomorphism with inverse `⟨l_B⁻¹⟩`
  (`Functor.mapIso`), so `(ι_⟨⟨ ▷ ⟨N⟩) ; λ_⟨⟩ = l_T ; ⟨l_B⁻¹⟩`. Now
  `L = l_T ; ⟨l_B⁻¹⟩ ; ⟨η_N ▷ N⟩ ; ⟨a_B⟩ ; ⟨N ◁ ε_N⟩ ; ⟨r_B⟩`.
* Region F (the triangle whose diagonal is the identity of `⟨N⟩`): by functoriality of `⟨−⟩`
  (`Functor.map_comp`),
  `⟨l_B⁻¹⟩ ; ⟨η_N ▷ N⟩ ; ⟨a_B⟩ ; ⟨N ◁ ε_N⟩ ; ⟨r_B⟩ = ⟨l_B⁻¹ ; (η_N ▷ N) ; a_B ; (N ◁ ε_N) ; r_B⟩`,
  and the inner composite is `𝟙 N` by the triangle identity (T1) of the dual pair `(N, M)`,
  `adj.left_triangle : leftZigzag η_N ε_N = (λ_ N).hom ≫ (ρ_ N).inv`, where
  `leftZigzag η_N ε_N = η_N ▷ N ⊗≫ N ◁ ε_N = η_N ▷ N ≫ a_B ≫ N ◁ ε_N` (`bicategoricalComp` inserts
  `a_B` through `BicategoricalCoherence`); so it is `⟨𝟙 N⟩ = id` (`Functor.map_id`).

Hence `L = l_T ; id = l_T`, which is (D1'); composing both sides with `r_T⁻¹` gives (D1). ∎ -/
theorem dual_evaluation_coevaluation (adj : N ⊣ M) :
    P.dualCoevaluation adj ▷ (P.sh A).obj N ≫
        (α_ ((P.sh A).obj N) ((P.dsh A).obj M) ((P.sh A).obj N)).hom ≫
        (P.sh A).obj N ◁ P.dualEvaluation adj =
      (λ_ ((P.sh A).obj N)).hom ≫ (ρ_ ((P.sh A).obj N)).inv := by
  -- (T1) in explicit form: `η_N ▷ N ; a_B ; N ◁ ε_N ; r_B = l_B` (region F).
  have hT1 : adj.unit ▷ N ≫ (Bicategory.associator N M N).hom ≫ N ◁ adj.counit ≫
      (Bicategory.rightUnitor N).hom = (Bicategory.leftUnitor N).hom := by
    have h := adj.left_triangle
    simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.assoc_iso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
      Bicategory.whiskerRightIso_hom, Bicategory.id_whiskerRight, Iso.trans_hom, Iso.refl_hom,
      Category.comp_id] at h
    rw [Iso.eq_comp_inv] at h
    simpa only [Category.assoc] using h
  -- (D1) is (D1'): compose with `r_T`.
  rw [Iso.eq_comp_inv]
  -- expand `coev` and `ev`, whiskering being functorial
  simp only [dualCoevaluation, dualEvaluation, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  -- regions C, D, E, B, then A (read backwards: the right side `l_T` is the square (P5))
  rw [P.associativity_sh_assoc N M N, P.kappa_sh_natural_right_assoc N adj.counit,
    P.right_unitality_sh N, P.lambda_sh_natural_left_assoc adj.unit N, ← P.left_unitality_sh N]
  -- region F: functoriality of `⟨−⟩` and (T1)
  simp only [← Functor.map_comp]
  rw [hT1]

/-- (D2), the second duality identity of `(⟨N⟩, ⟨⟨M⟩⟩, coev, ev)` (Campbell–Ponto, Lemma 5.2 and
the second diagram of the figure `fig:penumbra_dual`, `iterated_traces.tex` lines 887-904; DAG
node `lem_penumbra_dual`, steps 12-18), in the form of Mathlib's
`ExactPairing.coevaluation_evaluation'`:
`(id ⊗ coev) ; a_T⁻¹ ; (ev ⊗ id) = r_T ; l_T⁻¹ : ⟨⟨M⟩⟩ ⊗ I → I ⊗ ⟨⟨M⟩⟩`. Since `l_T` is an
isomorphism, it is equivalent to (D2') `(id ⊗ coev) ; a_T⁻¹ ; (ev ⊗ id) ; l_T = r_T :
⟨⟨M⟩⟩ ⊗ I → ⟨⟨M⟩⟩`, the outer boundary of that diagram. The paper: "All small regions commute by
definition of a penumbra or a dual pair."

**Proof** (steps 12-18 of the node). Write `id` for `𝟙 ⟨⟨M⟩⟩`, compose diagrammatically, and write
`a_B⁻¹ = (Bicategory.associator M N M).inv`, `l_B = (Bicategory.leftUnitor M).hom`,
`r_B = (Bicategory.rightUnitor M).hom`. Expanding `coev` and `ev` and using that whiskering is
functorial (`MonoidalCategory.whiskerLeft_comp`, `MonoidalCategory.comp_whiskerRight`), the left
side of (D2') is
`L' := (⟨⟨M⟩⟩ ◁ ι_⟨⟨) ; (⟨⟨M⟩⟩ ◁ ⟨⟨η_N⟩) ; (⟨⟨M⟩⟩ ◁ κ_⟨⟨) ; a_T⁻¹ ; (λ_⟩⟩ ▷ ⟨⟨M⟩⟩) ; (⟨ε_N⟩⟩ ▷ ⟨⟨M⟩⟩) ; (ι_⟩⟩ ▷ ⟨⟨M⟩⟩) ; l_T`.
Six regions of the diagram rewrite `L'`, one at a time, by associativity of composition in `T`:

* Region C' (top right square): `(⟨⟨M⟩⟩ ◁ κ_⟨⟨) ; a_T⁻¹ ; (λ_⟩⟩ ▷ ⟨⟨M⟩⟩) = λ_⟩⟨ ; ⟨⟨a_B⁻¹⟩⟩ ; κ_⟩⟨`
  as maps `⟨⟨M⟩⟩ ⊗ ⟨⟨N ⊙ M⟩ → ⟨M ⊙ N⟩⟩ ⊗ ⟨⟨M⟩⟩`, with `κ_⟨⟨` at `(N, M)`, `λ_⟩⟩` at `(M, N)`,
  `λ_⟩⟨` at `(M, N ⊙ M)`, `κ_⟩⟨` at `(M ⊙ N, M)`: the penumbra square (P2) at
  `(M, N, P) := (M, N, M)`, `P.associativity_dsh M N M`. Now
  `L' = (⟨⟨M⟩⟩ ◁ ι_⟨⟨) ; (⟨⟨M⟩⟩ ◁ ⟨⟨η_N⟩) ; λ_⟩⟨ ; ⟨⟨a_B⁻¹⟩⟩ ; κ_⟩⟨ ; (⟨ε_N⟩⟩ ▷ ⟨⟨M⟩⟩) ; (ι_⟩⟩ ▷ ⟨⟨M⟩⟩) ; l_T`.
* Region D' (middle right square): `κ_⟩⟨ ; (⟨ε_N⟩⟩ ▷ ⟨⟨M⟩⟩) = ⟨⟨ε_N ▷ M⟩⟩ ; κ_⟩⟨` as maps
  `⟨⟨(M ⊙ N) ⊙ M⟩⟩ → ⟨U_A⟩⟩ ⊗ ⟨⟨M⟩⟩`, the first `κ_⟩⟨` at `(M ⊙ N, M)`, the second at `(U_A, M)`:
  naturality of `κ_⟩⟨` in its first argument at `ε_N`, `P.kappa_dsh_natural_left adj.counit M`
  (with `⟨⟨𝟙 M⟩⟩ = id`, `Functor.map_id`). Now
  `L' = (⟨⟨M⟩⟩ ◁ ι_⟨⟨) ; (⟨⟨M⟩⟩ ◁ ⟨⟨η_N⟩) ; λ_⟩⟨ ; ⟨⟨a_B⁻¹⟩⟩ ; ⟨⟨ε_N ▷ M⟩⟩ ; κ_⟩⟨ ; (ι_⟩⟩ ▷ ⟨⟨M⟩⟩) ; l_T`.
* Region E' (bottom right square): `κ_⟩⟨ ; (ι_⟩⟩ ▷ ⟨⟨M⟩⟩) ; l_T = ⟨⟨l_B⟩⟩` as maps
  `⟨⟨U_A ⊙ M⟩⟩ → ⟨⟨M⟩⟩`, `κ_⟩⟨` at `(U_A, M)`: the penumbra square (P8) at `M`,
  `P.left_unitality_dsh M`. Now
  `L' = (⟨⟨M⟩⟩ ◁ ι_⟨⟨) ; (⟨⟨M⟩⟩ ◁ ⟨⟨η_N⟩) ; λ_⟩⟨ ; ⟨⟨a_B⁻¹⟩⟩ ; ⟨⟨ε_N ▷ M⟩⟩ ; ⟨⟨l_B⟩⟩`.
* Region B' (top middle square): `(⟨⟨M⟩⟩ ◁ ⟨⟨η_N⟩) ; λ_⟩⟨ = λ_⟩⟨ ; ⟨⟨M ◁ η_N⟩⟩` as maps
  `⟨⟨M⟩⟩ ⊗ ⟨⟨U_A⟩ → ⟨⟨M ⊙ (N ⊙ M)⟩⟩`, the first `λ_⟩⟨` at `(M, N ⊙ M)`, the second at `(M, U_A)`:
  naturality of `λ_⟩⟨` in its second argument at `η_N`, `P.lambda_dsh_natural_right M adj.unit`.
  Now `L' = (⟨⟨M⟩⟩ ◁ ι_⟨⟨) ; λ_⟩⟨ ; ⟨⟨M ◁ η_N⟩⟩ ; ⟨⟨a_B⁻¹⟩⟩ ; ⟨⟨ε_N ▷ M⟩⟩ ; ⟨⟨l_B⟩⟩`.
* Region A' (top left square): `(⟨⟨M⟩⟩ ◁ ι_⟨⟨) ; λ_⟩⟨ ; ⟨⟨r_B⟩⟩ = r_T` as maps
  `⟨⟨M⟩⟩ ⊗ I → ⟨⟨M⟩⟩`, `λ_⟩⟨` at `(M, U_A)`: the penumbra square (P6) at `M`,
  `P.right_unitality_dsh M`. Since `r_B` is an isomorphism and `⟨⟨−⟩⟩` a functor, `⟨⟨r_B⟩⟩` is an
  isomorphism with inverse `⟨⟨r_B⁻¹⟩⟩` (`Functor.mapIso`), so
  `(⟨⟨M⟩⟩ ◁ ι_⟨⟨) ; λ_⟩⟨ = r_T ; ⟨⟨r_B⁻¹⟩⟩`. Now
  `L' = r_T ; ⟨⟨r_B⁻¹⟩⟩ ; ⟨⟨M ◁ η_N⟩⟩ ; ⟨⟨a_B⁻¹⟩⟩ ; ⟨⟨ε_N ▷ M⟩⟩ ; ⟨⟨l_B⟩⟩`.
* Region F' (the triangle whose diagonal is the identity of `⟨⟨M⟩⟩`): by functoriality of `⟨⟨−⟩⟩`
  (`Functor.map_comp`),
  `⟨⟨r_B⁻¹⟩⟩ ; ⟨⟨M ◁ η_N⟩⟩ ; ⟨⟨a_B⁻¹⟩⟩ ; ⟨⟨ε_N ▷ M⟩⟩ ; ⟨⟨l_B⟩⟩ = ⟨⟨r_B⁻¹ ; (M ◁ η_N) ; a_B⁻¹ ; (ε_N ▷ M) ; l_B⟩⟩`,
  and the inner composite is `𝟙 M` by the triangle identity (T2) of the dual pair `(N, M)`,
  `adj.right_triangle : rightZigzag η_N ε_N = (ρ_ M).hom ≫ (λ_ M).inv`, where
  `rightZigzag η_N ε_N = M ◁ η_N ⊗≫ ε_N ▷ M = M ◁ η_N ≫ a_B⁻¹ ≫ ε_N ▷ M` (`bicategoricalComp`
  inserts `a_B⁻¹` through `BicategoricalCoherence`); so it is `⟨⟨𝟙 M⟩⟩ = id` (`Functor.map_id`).

Hence `L' = r_T ; id = r_T`, which is (D2'); composing both sides with `l_T⁻¹` gives (D2). ∎ -/
theorem dual_coevaluation_evaluation (adj : N ⊣ M) :
    (P.dsh A).obj M ◁ P.dualCoevaluation adj ≫
        (α_ ((P.dsh A).obj M) ((P.sh A).obj N) ((P.dsh A).obj M)).inv ≫
        P.dualEvaluation adj ▷ (P.dsh A).obj M =
      (ρ_ ((P.dsh A).obj M)).hom ≫ (λ_ ((P.dsh A).obj M)).inv := by
  -- (T2) in explicit form: `M ◁ η_N ; a_B⁻¹ ; ε_N ▷ M ; l_B = r_B` (region F').
  have hT2 : M ◁ adj.unit ≫ (Bicategory.associator M N M).inv ≫ adj.counit ▷ M ≫
      (Bicategory.leftUnitor M).hom = (Bicategory.rightUnitor M).hom := by
    have h := adj.right_triangle
    simp only [rightZigzag, bicategoricalComp, BicategoricalCoherence.assoc'_iso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
      Bicategory.whiskerRightIso_hom, Bicategory.id_whiskerRight, Iso.trans_hom, Iso.refl_hom,
      Iso.symm_hom, Category.id_comp] at h
    rw [Iso.eq_comp_inv] at h
    simpa only [Category.assoc] using h
  -- (D2) is (D2'): compose with `l_T`.
  rw [Iso.eq_comp_inv]
  -- expand `coev` and `ev`, whiskering being functorial
  simp only [dualCoevaluation, dualEvaluation, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  -- regions C', D', E', B', then A' (read backwards: the right side `r_T` is the square (P6))
  rw [P.associativity_dsh_assoc M N M, P.kappa_dsh_natural_left_assoc adj.counit M,
    P.left_unitality_dsh M, P.lambda_dsh_natural_right_assoc M adj.unit, ← P.right_unitality_dsh M]
  -- region F': functoriality of `⟨⟨−⟩⟩` and (T2)
  simp only [← Functor.map_comp]
  rw [hT2]

end Penumbra

/-- The dual pair `(⟨N⟩, ⟨⟨M⟩⟩)` of Lemma 5.2 as a term of Mathlib's
`CategoryTheory.ExactPairing ⟨N⟩ ⟨⟨M⟩⟩` (Definition 2.1; DAG node `lem_penumbra_dual`, step 19):
its coevaluation is `Penumbra.dualCoevaluation P adj`, the paper's
`ι_⟨⟨ ; ⟨⟨η_N⟩ ; κ_⟨⟨ : I → ⟨N⟩ ⊗ ⟨⟨M⟩⟩`, its evaluation is `Penumbra.dualEvaluation P adj`, the
paper's `λ_⟩⟩ ; ⟨ε_N⟩⟩ ; ι_⟩⟩ : ⟨⟨M⟩⟩ ⊗ ⟨N⟩ → I`, and its two identities are the theorems
`Penumbra.dual_evaluation_coevaluation` (D1) and `Penumbra.dual_coevaluation_evaluation` (D2). This
is the form Theorem 5.5 (`thm:main_umbra`) uses: its outer traces are taken with respect to this
dual pair (`CategoryTheory.ExactPairing.trace`, `traceDual` in `Cattrace.Monoidal.Trace`), and
`Cattrace.penumbra_dualPair` is the statement that it is one. Marked `instance_reducible`, as
Mathlib marks its non-instance `ExactPairing` terms (`exactPairing_swap`), so that it can be made a
local instance (`letI`) where a trace is taken with respect to it. -/
@[instance_reducible]
def penumbraDualPair (P : Penumbra B T) {A : B} {N M : A ⟶ A} (adj : N ⊣ M) :
    ExactPairing ((P.sh A).obj N) ((P.dsh A).obj M) where
  coevaluation' := P.dualCoevaluation adj
  evaluation' := P.dualEvaluation adj
  coevaluation_evaluation' := P.dual_coevaluation_evaluation adj
  evaluation_coevaluation' := P.dual_evaluation_coevaluation adj

/-- The coevaluation of `penumbraDualPair P adj` is the paper's composite
`ι_⟨⟨ ; ⟨⟨η_N⟩ ; κ_⟨⟨` (`Penumbra.dualCoevaluation`), by definition. -/
@[simp]
theorem penumbraDualPair_coevaluation' (P : Penumbra B T) {A : B} {N M : A ⟶ A} (adj : N ⊣ M) :
    (penumbraDualPair P adj).coevaluation' = P.dualCoevaluation adj :=
  rfl

/-- The evaluation of `penumbraDualPair P adj` is the paper's composite `λ_⟩⟩ ; ⟨ε_N⟩⟩ ; ι_⟩⟩`
(`Penumbra.dualEvaluation`), by definition. -/
@[simp]
theorem penumbraDualPair_evaluation' (P : Penumbra B T) {A : B} {N M : A ⟶ A} (adj : N ⊣ M) :
    (penumbraDualPair P adj).evaluation' = P.dualEvaluation adj :=
  rfl

end Cattrace
