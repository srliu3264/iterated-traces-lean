import Cattrace.Bicategory.Monoidal.Basic
import Cattrace.Bicategory.Monoidal.Braided
import Cattrace.Bicategory.Monoidal.Sylleptic
import Cattrace.Bicategory.Monoidal.Symmetric
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.UnitEndomorphismMultiplication
import Cattrace.Bicategory.Monoidal.TensorInterchange
import Cattrace.Bicategory.Monoidal.BraidingConjugate
import Cattrace.Paper.Penumbra
import Cattrace.Paper.PenumbraFunctorsB
import Cattrace.Paper.PenumbraMapsB
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# (P1) for the penumbra of Theorem 6.18: the first associativity square

DAG node `lem_penumbra_B_P1`: Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz theorems*,
proof of Theorem 6.18 (`literature/iterated_traces-src/iterated_traces.tex` lines 1262-1264, "the required
commutative diagrams follow from conditions on the bicategory and the triangle identities in Figures
`fig:coeval_1_cell` and `fig:coeval_1_cell_2`"); the equation is the first (top left) square of the figure
`def:penumbra` (lines 819-824; PDF, the figure "The commuting squares for a penumbra", Section 5),
numbered (P1) in the DAG node `def_penumbra` and the field `associativity_sh` of `Cattrace.Penumbra`. For a
symmetric monoidal bicategory `B`, a 0-cell `A` with 2-dualizability data `d : TwoDualizableData A`, the
functors `⟨−⟩ = d.sh`, `⟨⟨−⟩⟩ = d.dsh`, `⟨⟨−⟩ = d.csh`, `⟨−⟩⟩ = d.esh` of `Cattrace.Paper.PenumbraFunctorsB`
and the maps of `Cattrace.Paper.PenumbraMapsB`, and `M, N, P ∈ B(A, A)`:

`(κ_csh(M, N) ⊗ id_⟨P⟩) ; a_T ; (id_⟨M⟩ ⊗ λ_esh(N, P)) = λ_sh(M ⊙ N, P) ; ⟨a_B⟩ ; κ_sh(M, N ⊙ P)`

as maps `⟨⟨M ⊙ N⟩ ⊗ ⟨P⟩ → ⟨M⟩ ⊗ ⟨N ⊙ P⟩⟩` in `T = B(I, I)`, where `⊗ = ⊙ = ≫` is the product of `T`, `a_T` its
associator and `a_B : (M ⊙ N) ⊙ P → M ⊙ (N ⊙ P)` the associator of `B(A, A)`.

## Statement

`Cattrace.TwoDualizableData.associativity_sh_B d M N P`, proved; its docstring carries the node's
proof. The Lean proof follows the node's steps through two private lemmas over an arbitrary bicategory
with the atoms as variables (`p1_left_eq_omega`, `p1_right_eq_omega`: each side equals the normal form
`p1Omega`), whose inputs are `tensorRightMerge_assoc` in solved form (`merge_assoc_inv_form`) and
`braidNat_conjugate`; the interchange steps are `whisker_exchange` and every coherence step is the
`bicategory` tactic. The theorem is stated in the *exact shape* of the field `associativity_sh` of
`Cattrace.Penumbra B (I ⟶ I)` for the monoidal structure of `T` of DAG node `def_unit_endomorphism_category`,
G2's scoped instance `Cattrace.EndMonoidal.endMonoidalCategory` (`open scoped Cattrace.EndMonoidal`; product
`≫`, whiskerings and associator those of `B`, `Cattrace.Bicategory.Monoidal.UnitEndomorphismMultiplication`):
in this file only `MonoidalCategory` is opened, not `Bicategory`, so the `▷`, `◁`, `α_` of the statement are
the monoidal category's on `I ⟶ I`, as in the field, and are definitionally the bicategory's
`Bicategory.whiskerRight`, `whiskerLeft`, `associator` (`Cattrace.EndMonoidal.whiskerRight_def`,
`whiskerLeft_def`, `associator_def`, all `rfl`). The example at the end checks that the family form over
`data : ∀ A, TwoDualizableData A`, with the functors `PenumbraFunctorsB.sh data A`, ... and the maps
`PenumbraMapsB.kappa_csh data`, ..., is the field's type, so that `thm_monoidal_to_umbra` can assemble the
penumbra from this theorem and its siblings (P2)-(P8) (`Cattrace.Paper.PenumbraB.P2`, ...).

## Conventions

Those of `Cattrace.Paper.PenumbraMapsB` (and the node's): `U := 𝟙 A*`, `X_f := f ⊗ₘ 𝟙 A*` (the node's
`f̂`), `Y_f := 𝟙 A* ⊗ₘ f` (the node's `f̌`), `b := braid A A*`, `b' := braid A* A`, `1 := 𝟙 (A ⊗ A*)`,
`1' := 𝟙 (A* ⊗ A)`, `Q := N ⊙ P`; `P_C = d.coevCounit`, `C_E = d.evUnit`; the merging
`μ_{f,g} = tensorRightMerge f g A*` (the node's `μ`, `PenumbraMapsB`'s `φ`), `μ⁻¹ = (tensorRightComp f g A*).inv`;
`b_{(g,U)} = (braidNat g U).hom`, `b_{(U,f)}⁻¹ = (braidNat U f).inv`; `ν_{A,A*} = syllepsis A A*`,
`ν_{A*,A} = syllepsis A* A`. Composition is diagrammatic. The four maps of the statement are, by
`PenumbraMapsB`, `κ_csh(M, N)` = [H1]-[H5], `λ_esh(N, P)` = [G1]-[G6], `λ_sh(M ⊙ N, P)` = [I1]-[I3],
`κ_sh(M, Q)` = [J1]-[J4], with the structural cells supplied by `⊗≫`; the node reads the unit left by
`P_C` removed by the right unitor of the block to its left (`r_{N̂}`, `r_{(M ⊙ N)^}`) where `PenumbraMapsB`'s
`⊗≫` uses the left unitor of the block to its right — the same 2-cell up to the associator by the triangle
axiom (its steps 2-3 say so).
-/


/-! ### The generic form of the square

The equation (P1) holds in any bicategory for any 1-cells and 2-cells of the shapes below, given the two
non-formal inputs: the associativity of the merging along the unit strand with the associator cell
(`H1`, from `tensorRightMerge_assoc`) and the conjugate form of the pseudonaturality cell of the braiding
(`H2`, from `braidNat_conjugate`). Everything else is the interchange law (`whisker_exchange`) and the
coherence of `B` (the `bicategory` tactic). The lemma is stated with the atoms as variables and the
maps written with the same `⊗≫` shapes as `PenumbraMapsB`; the theorem instantiates it. -/

universe w v u

namespace Cattrace.TwoDualizableData

section Generic

open CategoryTheory Bicategory

variable {C : Type*} [Bicategory C] {I A₁ A₂ : C}
  (c : I ⟶ A₁) (cs : A₁ ⟶ I) (es : I ⟶ A₂) (e : A₂ ⟶ I) (b : A₁ ⟶ A₂) (b' : A₂ ⟶ A₁)
  (m n p q mn r₁ r₂ : A₁ ⟶ A₁) (q' : A₂ ⟶ A₂)
  (PC : cs ≫ c ⟶ 𝟙 A₁) (CE : 𝟙 A₂ ⟶ e ≫ es)
  (μ₁ : m ≫ n ≅ mn) (μ₂ : n ≫ p ≅ q) (μ₃ : mn ≫ p ≅ r₁) (μ₄ : m ≫ q ≅ r₂) (am : r₁ ⟶ r₂)
  (β : q ≫ b ≅ b ≫ q') (β' : q' ≫ b' ≅ b' ≫ q) (ν₁ : b ≫ b' ≅ 𝟙 A₁) (ν₂ : b' ≫ b ≅ 𝟙 A₂)

/-- The normal form `Ω` of the node's step 4: `μ₁⁻¹`, then `P_C`, `μ₂`, `β`, `C_E`. -/
private def p1Omega :
    (c ≫ (mn ≫ cs)) ≫ (c ≫ (p ≫ (b ≫ e))) ⟶ (c ≫ (m ≫ (b ≫ e))) ≫ (es ≫ (q' ≫ e)) :=
  (c ◁ (μ₁.inv ▷ cs)) ▷ (c ≫ (p ≫ (b ≫ e))) ⊗≫
    c ◁ (m ◁ (n ◁ (PC ▷ (p ≫ (b ≫ e))))) ⊗≫
    c ◁ (m ◁ (μ₂.hom ▷ (b ≫ e))) ⊗≫
    c ◁ (m ◁ (β.hom ▷ e)) ⊗≫
    c ◁ (m ◁ (b ◁ (CE ▷ (q' ≫ e)))) ⊗≫
    𝟙 ((c ≫ (m ≫ (b ≫ e))) ≫ (es ≫ (q' ≫ e)))

/-- The right side of (P1) equals `Ω` (the node's steps 5-6): `μ₁` moved past `P_C` by the interchange
law, then the associativity `H1` of the merging. -/
private theorem p1_right_eq_omega
    (H1 : μ₃.hom ≫ am ≫ μ₄.inv = μ₁.inv ▷ p ≫ (α_ m n p).hom ≫ m ◁ μ₂.hom) :
    (𝟙 ((c ≫ (mn ≫ cs)) ≫ (c ≫ (p ≫ (b ≫ e)))) ⊗≫
        c ◁ (mn ◁ (PC ▷ (p ≫ (b ≫ e)))) ⊗≫ c ◁ (μ₃.hom ▷ (b ≫ e))) ≫
      c ◁ (am ▷ (b ≫ e)) ≫
      (c ◁ (μ₄.inv ▷ (b ≫ e)) ⊗≫ c ◁ (m ◁ (β.hom ▷ e)) ⊗≫ c ◁ (m ◁ (b ◁ (CE ▷ (q' ≫ e)))) ⊗≫
        𝟙 ((c ≫ (m ≫ (b ≫ e))) ≫ (es ≫ (q' ≫ e)))) =
    p1Omega c cs es e b m n p q mn q' PC CE μ₁ μ₂ β := by
  refine Eq.trans (?_ : _ = 𝟙 ((c ≫ (mn ≫ cs)) ≫ (c ≫ (p ≫ (b ≫ e)))) ⊗≫
      c ◁ (mn ◁ (PC ▷ (p ≫ (b ≫ e)))) ⊗≫
      c ◁ ((μ₃.hom ≫ am ≫ μ₄.inv) ▷ (b ≫ e)) ⊗≫
      c ◁ (m ◁ (β.hom ▷ e)) ⊗≫ c ◁ (m ◁ (b ◁ (CE ▷ (q' ≫ e)))) ⊗≫
      𝟙 ((c ≫ (m ≫ (b ≫ e))) ≫ (es ≫ (q' ≫ e)))) ?_
  · bicategory
  rw [H1]
  refine Eq.trans (?_ : _ = 𝟙 ((c ≫ (mn ≫ cs)) ≫ (c ≫ (p ≫ (b ≫ e)))) ⊗≫
      c ◁ (mn ◁ (PC ▷ (p ≫ (b ≫ e))) ≫ μ₁.inv ▷ (𝟙 A₁ ≫ (p ≫ (b ≫ e)))) ⊗≫
      c ◁ (m ◁ (μ₂.hom ▷ (b ≫ e))) ⊗≫
      c ◁ (m ◁ (β.hom ▷ e)) ⊗≫ c ◁ (m ◁ (b ◁ (CE ▷ (q' ≫ e)))) ⊗≫
      𝟙 ((c ≫ (m ≫ (b ≫ e))) ≫ (es ≫ (q' ≫ e)))) ?_
  · bicategory
  rw [whisker_exchange]
  unfold p1Omega
  bicategory

/-- The left side of (P1) equals `Ω` (the node's steps 7-9): the insertions `ν₁⁻¹`, `C_E` moved past
`P_C`, `μ₂` by the interchange law, `C_E` moved to the end by the interchange law, and the conjugate
form `H2` of the pseudonaturality cell of the braiding. -/
private theorem p1_left_eq_omega
    (H2 : β.hom =
      (λ_ (q ≫ b)).inv ≫ ν₁.inv ▷ (q ≫ b) ≫ (α_ b b' (q ≫ b)).hom ≫
        b ◁ ((α_ b' q b).inv ≫ β'.inv ▷ b ≫ (α_ q' b' b).hom ≫ q' ◁ ν₂.hom ≫ (ρ_ q').hom)) :
    (c ◁ (μ₁.inv ▷ cs) ⊗≫ c ◁ (m ◁ (ν₁.inv ▷ (n ≫ cs))) ⊗≫
        c ◁ (m ◁ (b ◁ (CE ▷ (b' ≫ (n ≫ cs))))) ⊗≫
        𝟙 ((c ≫ (m ≫ (b ≫ e))) ≫ (es ≫ (b' ≫ (n ≫ cs))))) ▷ (c ≫ (p ≫ (b ≫ e))) ≫
      (α_ (c ≫ (m ≫ (b ≫ e))) (es ≫ (b' ≫ (n ≫ cs))) (c ≫ (p ≫ (b ≫ e)))).hom ≫
      (c ≫ (m ≫ (b ≫ e))) ◁
        (𝟙 ((es ≫ (b' ≫ (n ≫ cs))) ≫ (c ≫ (p ≫ (b ≫ e)))) ⊗≫
          es ◁ (b' ◁ (n ◁ (PC ▷ (p ≫ (b ≫ e))))) ⊗≫
          es ◁ (b' ◁ (μ₂.hom ▷ (b ≫ e))) ⊗≫
          es ◁ (β'.inv ▷ (b ≫ e)) ⊗≫
          es ◁ (q' ◁ (ν₂.hom ▷ e)) ⊗≫
          𝟙 (es ≫ (q' ≫ e))) =
    p1Omega c cs es e b m n p q mn q' PC CE μ₁ μ₂ β := by
  -- the insertions on the factor `m`, and the cells `P_C`, `μ₂` on the block `n ≫ C* ≫ C ≫ P̂`
  refine Eq.trans (?_ : _ = 𝟙 ((c ≫ (mn ≫ cs)) ≫ (c ≫ (p ≫ (b ≫ e)))) ⊗≫
      c ◁ (μ₁.inv ▷ ((cs ≫ c) ≫ (p ≫ (b ≫ e)))) ⊗≫
      c ◁ (((ρ_ m).inv ≫ m ◁ ν₁.inv ≫ m ◁ (b ◁ (λ_ b').inv) ≫ m ◁ (b ◁ (CE ▷ b')) ≫
      m ◁ (b ◁ (α_ e es b').hom)) ▷ (n ≫ ((cs ≫ c) ≫ (p ≫ (b ≫ e)))) ≫
      (m ≫ (b ≫ (e ≫ (es ≫ b')))) ◁
      (n ◁ (PC ▷ (p ≫ (b ≫ e))) ≫ n ◁ (λ_ (p ≫ (b ≫ e))).hom ≫
      (α_ n p (b ≫ e)).inv ≫ μ₂.hom ▷ (b ≫ e))) ⊗≫
      c ◁ (m ◁ (b ◁ (e ◁ (es ◁ (β'.inv ▷ (b ≫ e)))))) ⊗≫
      c ◁ (m ◁ (b ◁ (e ◁ (es ◁ (q' ◁ (ν₂.hom ▷ e)))))) ⊗≫
      𝟙 ((c ≫ (m ≫ (b ≫ e))) ≫ (es ≫ (q' ≫ e)))) ?_
  · bicategory
  rw [← whisker_exchange]
  -- `C_E` to the end, past `β'⁻¹` and `ν₂`
  refine Eq.trans (?_ : _ = 𝟙 ((c ≫ (mn ≫ cs)) ≫ (c ≫ (p ≫ (b ≫ e)))) ⊗≫
      c ◁ (μ₁.inv ▷ ((cs ≫ c) ≫ (p ≫ (b ≫ e)))) ⊗≫
      c ◁ (m ◁ (n ◁ (PC ▷ (p ≫ (b ≫ e))))) ⊗≫
      c ◁ (m ◁ (μ₂.hom ▷ (b ≫ e))) ⊗≫
      c ◁ (m ◁ (ν₁.inv ▷ (q ≫ (b ≫ e)))) ⊗≫
      c ◁ (m ◁ (b ◁ (CE ▷ (b' ≫ (q ≫ (b ≫ e))) ≫
      (e ≫ es) ◁ ((α_ b' q (b ≫ e)).inv ≫ β'.inv ▷ (b ≫ e) ≫ (α_ q' b' (b ≫ e)).hom ≫
      q' ◁ (α_ b' b e).inv ≫ q' ◁ (ν₂.hom ▷ e) ≫ q' ◁ (λ_ e).hom)))) ⊗≫
      𝟙 ((c ≫ (m ≫ (b ≫ e))) ≫ (es ≫ (q' ≫ e)))) ?_
  · bicategory
  rw [← whisker_exchange]
  -- the conjugate form of `b_{(Q,U)}`
  refine Eq.trans (?_ : _ = 𝟙 ((c ≫ (mn ≫ cs)) ≫ (c ≫ (p ≫ (b ≫ e)))) ⊗≫
      c ◁ (μ₁.inv ▷ ((cs ≫ c) ≫ (p ≫ (b ≫ e)))) ⊗≫
      c ◁ (m ◁ (n ◁ (PC ▷ (p ≫ (b ≫ e))))) ⊗≫
      c ◁ (m ◁ (μ₂.hom ▷ (b ≫ e))) ⊗≫
      c ◁ (m ◁ (((λ_ (q ≫ b)).inv ≫ ν₁.inv ▷ (q ≫ b) ≫ (α_ b b' (q ≫ b)).hom ≫
      b ◁ ((α_ b' q b).inv ≫ β'.inv ▷ b ≫ (α_ q' b' b).hom ≫ q' ◁ ν₂.hom ≫ (ρ_ q').hom)) ▷ e)) ⊗≫
      c ◁ (m ◁ (b ◁ (CE ▷ (q' ≫ e)))) ⊗≫
      𝟙 ((c ≫ (m ≫ (b ≫ e))) ≫ (es ≫ (q' ≫ e)))) ?_
  · bicategory
  rw [← H2]
  unfold p1Omega
  bicategory

end Generic


section MergeAssoc

open CategoryTheory Bicategory MonoidalBicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- The input `H1` of the generic square: `tensorRightMerge_assoc` (DAG node
`lem_tensor_interchange_unit_strand_assoc`) solved for `μ_{f ⊙ g, h} ; (a_{f,g,h} ⊗ 𝟙) ; μ⁻¹_{f, g ⊙ h}`, using
`(a⁻¹ ⊗ 𝟙) ; (a ⊗ 𝟙) = 𝟙` (`⊗` preserves vertical composition and identities). -/
private theorem merge_assoc_inv_form {A₀ A₁ A₂ A₃ : B} (f : A₀ ⟶ A₁) (g : A₁ ⟶ A₂) (h : A₂ ⟶ A₃)
    (Z : B) :
    (tensorRightComp (f ≫ g) h Z).hom ≫ (tensorFun B).map₂ ((α_ f g h).hom ×ₘ 𝟙 (𝟙 Z)) ≫
        (tensorRightComp f (g ≫ h) Z).inv =
      (tensorRightComp f g Z).inv ▷ (h ⊗ₘ 𝟙 Z) ≫
        (α_ (f ⊗ₘ 𝟙 Z) (g ⊗ₘ 𝟙 Z) (h ⊗ₘ 𝟙 Z)).hom ≫ (f ⊗ₘ 𝟙 Z) ◁ (tensorRightComp g h Z).hom := by
  have key := tensorRightMerge_assoc f g h Z
  simp only [tensorRightMerge_eq_tensorRightComp_hom] at key
  have hK : (tensorFun B).map₂ ((α_ f g h).inv ×ₘ 𝟙 (𝟙 Z)) ≫
      (tensorFun B).map₂ ((α_ f g h).hom ×ₘ 𝟙 (𝟙 Z)) = 𝟙 ((f ≫ (g ≫ h)) ⊗ₘ 𝟙 Z) := by
    rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_id]
    congr 1
    apply Prod.ext <;> simp
  have h' : (tensorRightComp f g Z).hom ▷ (h ⊗ₘ 𝟙 Z) ≫ (tensorRightComp (f ≫ g) h Z).hom ≫
      (tensorFun B).map₂ ((α_ f g h).hom ×ₘ 𝟙 (𝟙 Z)) ≫ (tensorRightComp f (g ≫ h) Z).inv =
      (α_ (f ⊗ₘ 𝟙 Z) (g ⊗ₘ 𝟙 Z) (h ⊗ₘ 𝟙 Z)).hom ≫ (f ⊗ₘ 𝟙 Z) ◁ (tensorRightComp g h Z).hom := by
    rw [reassoc_of% key]
    simp only [reassoc_of% hK, Iso.hom_inv_id, Category.comp_id]
  rw [← h', inv_hom_whiskerRight_assoc]

end MergeAssoc

end Cattrace.TwoDualizableData

open CategoryTheory MonoidalCategory
open scoped Cattrace.MonoidalBicategory Cattrace.EndMonoidal CategoryTheory.Prod

namespace Cattrace.TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A)



/-- **(P1)** for the penumbra of Theorem 6.18 (DAG node `lem_penumbra_B_P1`; the field
`associativity_sh` of `Cattrace.Penumbra` for the functors of `PenumbraFunctorsB` and the maps of
`PenumbraMapsB`): for `M, N, P ∈ B(A, A)`,
`(κ_csh(M, N) ▷ ⟨P⟩) ≫ a_T ≫ (⟨M⟩ ◁ λ_esh(N, P)) = λ_sh(M ≫ N, P) ≫ ⟨a_B⟩ ≫ κ_sh(M, N ≫ P)`
as 2-cells `⟨⟨M ≫ N⟩ ≫ ⟨P⟩ ⟶ ⟨M⟩ ≫ ⟨N ≫ P⟩⟩` of `B(I, I)`, with `▷`, `◁`, `α_` the monoidal operations of
`T = B(I, I)` (the bicategory's whiskerings and associator) and `⟨a_B⟩ = d.sh.map (α_ M N P).hom`.

**Proof** (the node's steps 1-10; the agent's, since the paper only says "the required commutative
diagrams follow from conditions on the bicategory"). Notation as in the module docstring; associators of
`B` are left implicit in this prose, every rebracketing being by the unique coherence isomorphism
(Mathlib's `bicategory` tactic; the `⊗≫` of `PenumbraMapsB` is such a rebracketing), and whiskering is
functorial for vertical composition. The 1-cells met: `Z0 := C ⊙ (M ⊙ N)^ ⊙ C* ⊙ C ⊙ P̂ ⊙ b ⊙ E = ⟨⟨M ⊙ N⟩ ⊙ ⟨P⟩`,
`Z1 := C ⊙ M̂ ⊙ N̂ ⊙ C* ⊙ C ⊙ P̂ ⊙ b ⊙ E`, `Z2 := C ⊙ M̂ ⊙ N̂ ⊙ P̂ ⊙ b ⊙ E`, `Z3 := C ⊙ M̂ ⊙ Q̂ ⊙ b ⊙ E`,
`Z4 := C ⊙ M̂ ⊙ b ⊙ Q̌ ⊙ E`, `Z5 := C ⊙ M̂ ⊙ b ⊙ E ⊙ E* ⊙ Q̌ ⊙ E = ⟨M⟩ ⊙ ⟨Q⟩⟩`.

1. *Conventions.* In `T`, `κ_csh ⊗ id_⟨P⟩ = κ_csh ▷ ⟨P⟩`, `id_⟨M⟩ ⊗ λ_esh = ⟨M⟩ ◁ λ_esh`, `a_T` is the
   associator of `B` at `(⟨M⟩, ⟨⟨N⟩⟩, ⟨P⟩)` (`Cattrace.EndMonoidal.whiskerRight_def`, `whiskerLeft_def`,
   `associator_def`), and `⟨a_B⟩ = C ◁ ((a_{M,N,P} ⊗ 1_U) ▷ (b ⊙ E))` by `PenumbraFunctorsB.sh_map`.
2. *Unfold the left side.* `LHS : Z0 ⇒ Z5` is (L1) `C ◁ (μ⁻¹_{M,N} ▷ (C* ⊙ C ⊙ P̂ ⊙ b ⊙ E))` to `Z1`; (L2) the
   insertion of `b ⊙ b'` between `M̂` and `N̂` by `l_{N̂}⁻¹ ; (ν_{A,A*}⁻¹ ▷ N̂)`; (L3) the insertion of `E ⊙ E*`
   between `b` and `b'` by `r_b⁻¹ ; (b ◁ C_E)`, landing in `⟨M⟩ ⊙ ⟨⟨N⟩⟩ ⊙ ⟨P⟩`; (L4) `a_T`; (L5) `P_C` on `C* ⊙ C`
   followed by the removal of the unit by `r_{N̂}`, whiskered by `⟨M⟩ ⊙ E* ⊙ b'` on the left and `P̂ ⊙ b ⊙ E`
   on the right; (L6) `μ_{N,P}` on `N̂ ⊙ P̂`; (L7) `b_{(U,Q)}⁻¹` on `b' ⊙ Q̂`; (L8) `(ν_{A*,A} ▷ E) ; l_E` on
   `b' ⊙ b ⊙ E`, landing in `Z5`. (L1)-(L3) are `κ_csh(M, N) ▷ ⟨P⟩` ([H1]-[H5] of `kappaCsh`), (L5)-(L8) are
   `⟨M⟩ ◁ λ_esh(N, P)` ([G1]-[G6] of `lambdaEsh`; in [G2] `PenumbraMapsB` removes the unit by
   `l_{P̂ ⊙ b ⊙ E}`, coherent-equal to `r_{N̂}` by the triangle axiom).
3. *Unfold the right side.* `RHS : Z0 ⇒ Z5` is (R1) `P_C` on `C* ⊙ C` then `r_{(M ⊙ N)^}` (the unit removal;
   [I1]-[I2] of `lambdaSh`, up to the triangle axiom), landing in `C ⊙ (M ⊙ N)^ ⊙ P̂ ⊙ b ⊙ E`; (R2) `μ_{M ⊙ N, P}`
   ([I3]), landing in `⟨(M ⊙ N) ⊙ P⟩`; (R3) `⟨a_B⟩`, landing in `⟨M ⊙ Q⟩`; (R4) `μ⁻¹_{M,Q}` ([J1]), landing in
   `Z3`; (R5) `b_{(Q,U)}` on `Q̂ ⊙ b` ([J2]), landing in `Z4`; (R6) `r_b⁻¹ ; (b ◁ C_E)` on `b` ([J3]-[J4]),
   landing in `Z5`.
4. *The common normal form.* `Ω : Z0 ⇒ Z5` is (Ω1) `C ◁ (μ⁻¹_{M,N} ▷ …) : Z0 ⇒ Z1`; (Ω2) `P_C` on `C* ⊙ C` then
   `r_{N̂}` : `Z1 ⇒ Z2`; (Ω3) `C ◁ (M̂ ◁ (μ_{N,P} ▷ (b ⊙ E))) : Z2 ⇒ Z3`; (Ω4) `C ◁ (M̂ ◁ (b_{(Q,U)} ▷ E)) : Z3 ⇒ Z4`;
   (Ω5) `C ◁ (M̂ ◁ (((r_b⁻¹ ; (b ◁ C_E)) ▷ Q̌) ▷ E)) : Z4 ⇒ Z5`. Steps 5-6: `RHS = Ω`; steps 7-9: `LHS = Ω`. In `Ω`
   the non-invertible cells `P_C`, `C_E` are applied in this order, as on the right side; the left side
   applies them in the other order, and the proof is that the two orders agree (interchange law) and that
   the coherence cells between them agree (steps 6 and 9).
5. *`RHS = Ω`, moving `μ_{M,N}` past `P_C`.* Insert `μ⁻¹_{M,N} ; μ_{M,N}` in front of (R1), whiskered as in (Ω1).
   `μ_{M,N}` acts on the factors `M̂ ⊙ N̂` of `Z1` and `P_C` on `C* ⊙ C`, so by the interchange law
   (`Bicategory.whisker_exchange`) `(μ_{M,N} ▷ …) ; ((M ⊙ N)^ ◁ (P_C ▷ …)) = ((M̂ ⊙ N̂) ◁ (P_C ▷ …)) ; (μ_{M,N} ▷ (1 ⊙ …))`;
   by the naturality of the right unitor (`rightUnitor_naturality`) `(μ_{M,N} ▷ 1) ; r_{(M ⊙ N)^} = r_{M̂ ⊙ N̂} ; μ_{M,N}`,
   and `r_{M̂ ⊙ N̂} = a ; (M̂ ◁ r_{N̂})` (`rightUnitor_comp`). Hence
   `RHS = (Ω1) ; (Ω2) ; (C ◁ ((μ_{M,N} ▷ P̂) ▷ (b ⊙ E))) ; (R2) ; (R3) ; (R4) ; (R5) ; (R6)`, and
   `(R2) ; (R3) ; (R4) = C ◁ ((μ_{M ⊙ N, P} ; (a_{M,N,P} ⊗ 1_U) ; μ⁻¹_{M,Q}) ▷ (b ⊙ E))`.
6. *`RHS = Ω`, associativity of `μ`.* `Cattrace.MonoidalBicategory.tensorRightMerge_assoc M N P A*`
   (`lem_tensor_interchange_unit_strand_assoc`): `(μ_{M,N} ▷ P̂) ; μ_{M ⊙ N, P} = a_{M̂,N̂,P̂} ; (M̂ ◁ μ_{N,P}) ; μ_{M,Q} ;
   (a⁻¹_{M,N,P} ⊗ 1_U)`; composing with `a_{M,N,P} ⊗ 1_U` and using `(a⁻¹ ⊗ 1) ; (a ⊗ 1) = 1` (`⊗` preserves
   vertical composition and identities, `PrelaxFunctor.map₂_comp`, `map₂_id`),
   `(μ_{M,N} ▷ P̂) ; μ_{M ⊙ N, P} ; (a_{M,N,P} ⊗ 1_U) = a_{M̂,N̂,P̂} ; (M̂ ◁ μ_{N,P}) ; μ_{M,Q}`. Substituting into
   step 5 and cancelling `μ_{M,Q} ; μ⁻¹_{M,Q}`, `RHS = (Ω1) ; (Ω2) ; (Ω3) ; (R5) ; (R6) = Ω`, the associator
   `a_{M̂,N̂,P̂}` being absorbed by the rebracketing and (R5), (R6) being (Ω4), (Ω5).
7. *`LHS = Ω`, moving `P_C`, `r_{N̂}`, `μ_{N,P}` in front of the insertions.* Let
   `θ := r_{M̂}⁻¹ ; (M̂ ◁ ν_{A,A*}⁻¹) ; (M̂ ◁ (r_b⁻¹ ▷ b')) ; (M̂ ◁ ((b ◁ C_E) ▷ b')) : M̂ ⇒ M̂ ⊙ b ⊙ E ⊙ E* ⊙ b'`
   (the insertions (L2)-(L3) read on the factor `M̂`; inserting the unit by `l_{N̂}⁻¹` on `N̂` or by `r_{M̂}⁻¹`
   on `M̂` is the same cell up to the associator, the triangle axiom), and
   `η := (N̂ ◁ (P_C ▷ P̂)) ; (r_{N̂} ▷ P̂) ; μ_{N,P} : N̂ ⊙ C* ⊙ C ⊙ P̂ ⇒ Q̂` (the cells of (L5)-(L6)); (L4) is an
   associator and is absorbed. `θ` and `η` act on disjoint factors of `Z1 = C ⊙ (M̂) ⊙ (N̂ ⊙ C* ⊙ C ⊙ P̂) ⊙ b ⊙ E`,
   so by the interchange law `(θ ▷ …) ; (… ◁ η) = (M̂ ◁ η) ; (θ ▷ Q̂)`. Hence
   `LHS = (Ω1) ; (Ω2) ; (Ω3) ; (C ◁ (θ ▷ (Q̂ ⊙ b ⊙ E))) ; (L7) ; (L8)`.
8. *`LHS = Ω`, moving `C_E` to the end.* In `θ` the last two cells `r_b⁻¹ ; (b ◁ C_E) : b ⇒ b ⊙ E ⊙ E*` act on
   the first braiding `b`, while (L7), (L8) act on the factors `b' ⊙ Q̂ ⊙ b ⊙ E` to its right; by the
   interchange law they commute, and the former, whiskered, is (Ω5). Hence
   `LHS = (Ω1) ; (Ω2) ; (Ω3) ; (C ◁ (M̂ ◁ (Θ ▷ E))) ; (Ω5)` with
   `Θ := l_{Q̂ ⊙ b}⁻¹ ; (ν_{A,A*}⁻¹ ▷ (Q̂ ⊙ b)) ; (b ◁ (b_{(U,Q)}⁻¹ ▷ b)) ; ((b ⊙ Q̌) ◁ ν_{A*,A}) ; r_{b ⊙ Q̌} : Q̂ ⊙ b ⇒ b ⊙ Q̌`
   (the unitor `r_{M̂}⁻¹` of `θ` becoming `l_{Q̂ ⊙ b}⁻¹` by the triangle axiom).
9. *`LHS = Ω`, the conjugated pseudonaturality cell.*
   `Cattrace.SymmetricMonoidalBicategory.braidNat_conjugate (N ≫ P) (𝟙 A*)`
   (`lem_braiding_naturality_conjugate`, at `X = X' = A`, `Y = Y' = A*`, `f := Q`, `g := U`; its syllepsis
   components at `(X, Y)`, `(Y', X')` are `ν_{A,A*}`, `ν_{A*,A}` and its `(braidNat g f).inv` is `b_{(U,Q)}⁻¹`)
   says `Θ = b_{(Q,U)} = (braidNat Q U).hom`. Hence `C ◁ (M̂ ◁ (Θ ▷ E)) = (Ω4)` and `LHS = Ω`.
10. `LHS = Ω = RHS` (steps 6 and 9): (P1). No triangle identity of `C ⊣ C*` or `E ⊣ E*` is used; the laws
    beyond the bicategory axioms are the interchange law, the pseudofunctor axioms of `⊗` (through
    `tensorRightMerge_assoc`) and the modification axiom of the syllepsis with the symmetry axiom (through
    `braidNat_conjugate`). ∎ -/
theorem associativity_sh_B (M N P : A ⟶ A) :
    d.kappaCsh M N ▷ d.sh.obj P ≫ (α_ (d.sh.obj M) (d.dsh.obj N) (d.sh.obj P)).hom ≫
        d.sh.obj M ◁ d.lambdaEsh N P =
      d.lambdaSh (M ≫ N) P ≫ d.sh.map (Bicategory.associator M N P).hom ≫ d.kappaSh M (N ≫ P) := by
  -- the two non-formal inputs
  have H1 := merge_assoc_inv_form M N P d.dual
  have H2 := SymmetricMonoidalBicategory.braidNat_conjugate (N ≫ P) (𝟙 d.dual)
  have key := p1_left_eq_omega d.coev d.coevDual d.evDual d.ev (braid A d.dual) (braid d.dual A)
    (M ⊗ₘ 𝟙 d.dual) (N ⊗ₘ 𝟙 d.dual) (P ⊗ₘ 𝟙 d.dual) ((N ≫ P) ⊗ₘ 𝟙 d.dual) ((M ≫ N) ⊗ₘ 𝟙 d.dual)
    (𝟙 d.dual ⊗ₘ (N ≫ P)) d.coevCounit d.evUnit (tensorRightComp M N d.dual)
    (tensorRightComp N P d.dual) (braidNat (N ≫ P) (𝟙 d.dual)) (braidNat (𝟙 d.dual) (N ≫ P))
    (syllepsis A d.dual) (syllepsis d.dual A) H2
  have key' := p1_right_eq_omega d.coev d.coevDual d.evDual d.ev (braid A d.dual)
    (M ⊗ₘ 𝟙 d.dual) (N ⊗ₘ 𝟙 d.dual) (P ⊗ₘ 𝟙 d.dual) ((N ≫ P) ⊗ₘ 𝟙 d.dual) ((M ≫ N) ⊗ₘ 𝟙 d.dual)
    (((M ≫ N) ≫ P) ⊗ₘ 𝟙 d.dual) ((M ≫ (N ≫ P)) ⊗ₘ 𝟙 d.dual) (𝟙 d.dual ⊗ₘ (N ≫ P))
    d.coevCounit d.evUnit (tensorRightComp M N d.dual) (tensorRightComp N P d.dual)
    (tensorRightComp (M ≫ N) P d.dual) (tensorRightComp M (N ≫ P) d.dual)
    ((tensorFun B).map₂ ((Bicategory.associator M N P).hom ×ₘ 𝟙 (𝟙 d.dual)))
    (braidNat (N ≫ P) (𝟙 d.dual)) H1
  refine Eq.trans ?_ (Eq.trans key (Eq.trans key'.symm ?_))
  all_goals
    dsimp only [kappaCsh, lambdaEsh, lambdaSh, kappaSh, sh_obj, dsh_obj, csh_obj, esh_obj, sh_map,
      tensorRightMerge_eq_tensorRightComp_hom, EndMonoidal.whiskerRight_def,
      EndMonoidal.whiskerLeft_def, EndMonoidal.associator_def, EndMonoidal.tensorObj_def]
    try bicategory

end Cattrace.TwoDualizableData

namespace Cattrace

/-- Check: in the family form over `data : ∀ A, TwoDualizableData A`, with the functors
`PenumbraFunctorsB.sh data A`, ... and the maps `PenumbraMapsB.kappa_csh data`, ..., the theorem is
exactly the field `associativity_sh` of `Cattrace.Penumbra B (I ⟶ I)` (Definition 5.1, (P1)), which
`thm_monoidal_to_umbra` fills with it. -/
example {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]
    (data : ∀ A : B, TwoDualizableData A) {A : B} (M N P : A ⟶ A) :
    PenumbraMapsB.kappa_csh data M N ▷ (PenumbraFunctorsB.sh data A).obj P ≫
        (α_ ((PenumbraFunctorsB.sh data A).obj M) ((PenumbraFunctorsB.dsh data A).obj N)
          ((PenumbraFunctorsB.sh data A).obj P)).hom ≫
        (PenumbraFunctorsB.sh data A).obj M ◁ PenumbraMapsB.lambda_esh data N P =
      PenumbraMapsB.lambda_sh data (M ≫ N) P ≫
        (PenumbraFunctorsB.sh data A).map (Bicategory.associator M N P).hom ≫
        PenumbraMapsB.kappa_sh data M (N ≫ P) :=
  (data A).associativity_sh_B M N P

end Cattrace

