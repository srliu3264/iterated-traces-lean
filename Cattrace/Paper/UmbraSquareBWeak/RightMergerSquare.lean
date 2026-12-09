import Cattrace.Paper.UmbraSquareBWeak.RightMergerFirst
import Cattrace.Bicategory.Monoidal.ScalarBoxNaturalUp
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Bicategory.Monoidal.DualTriangleCompare
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.ShadowEvents.UpperSource
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.Monoidal.TriangleAdjunction
import Cattrace.Bicategory.Monoidal.TriangleStar
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.PenumbraFunctorsB
import Cattrace.Paper.ShadowEitherSide
import Cattrace.Paper.UmbraSquareBWeak.DualTriangleFrames
import Cattrace.Paper.UmbraSquareBWeak.RightHalf
import Cattrace.Paper.UmbraSquareBWeak.RightNormalForm

/-!
# The merger square of the right column of `big_square_weak`, proved

Three definitions and nine theorems, proved, no `sorry`, no hypothesis (proved by SHEAF G4 hand DT, 2026-12-02). The head theorem is
`TwoDualizableData.rightMergerSquare : RightMergerSquare d M N P`, the proposition of
`Cattrace.Paper.UmbraSquareBWeak.RightMergerFirst`.

## Notation

`B` is a weak symmetric monoidal bicategory, `I` its unit 0-cell, `U_X` an identity 1-cell, `R_A`, `R•_A` the right unitor and its
adjoint inverse; `d : TwoDualizableData A` (`Cattrace.Bicategory.Monoidal.TwoDualizable`) with the events `E = d.ev`, `E* = d.evDual`,
`C* = d.coevDual`, and `M N P : A ⟶ A`. `⟨⟨−⟩⟩ = d.dsh` (`Cattrace.Paper.PenumbraFunctorsB`); `△°` is the triangle of the upper datum
`d.upperShadowDatum` (`Cattrace.Paper.ShadowEitherSide`), `(△*_A)⁻¹ = d.triangleStarInv`
(`Cattrace.Bicategory.Monoidal.TriangleStar`); `𝖯* = d.splitPStar`, `𝖰 = d.splitQ` (`Cattrace.Bicategory.Monoidal.DualTriangleCompare`).
From `Cattrace.Paper.UmbraSquareBWeak.RightHalf`: the generalized source
`G = genSource d f`, the events `genSourceEvents d f = (A*, G, C*)` with their upper zigzag `Z°(G, C*)`, the scalar `⟨f⟩ = shWord d f`, and
`C_E = genSourceUnit d f : G ⟹ ⟨f⟩ ⊙ E*`. From `Cattrace.Paper.UmbraSquareBWeak.RightNormalForm`: `bigSqZigUpSplit`, `shWordIso`,
`bigSqFrameScalarUp`, `bigSqTStarIso`; from `Cattrace.Paper.UmbraSquareBWeak.RightMergerFirst`: the merger `bigSqMergeUp d f :
Z°(G, C*) ⟹ scalarBox ⟨f⟩`. From `Cattrace.Paper.UmbraSquareBWeak.DualTriangleFrames`: the source frame `sourceFrame d G = R•_A ⊙ (U_A ⊗ G)`,
the 2-cells `sourceUnitCell d G : G ⟹ (G ⊙ E) ⊙ E*`, `sourceFrameOwn d G`, `sourceFrameSquarePC d G : zigUpSourceFrame d G ⟹ sourceFrame d G ⊙ 𝖰` and the theorem
`sourceFrameOwn_eq_squarePC`. From `Cattrace.Bicategory.Monoidal.ScalarBox`: `scalarBox`, `zigScalarUp : Z°(s ⊙ c', e') ≅ scalarBox s ⊙ Z°(c', e')`,
`scUp`, `scBoxUp`. `ShadowEventsUpper.zigSourceMap` (`Cattrace.Bicategory.Monoidal.ShadowEvents.UpperSource`) whiskers a 2-cell of the
source inside the upper zigzag; it is written `Z°(C_E, C*)` at `C_E`.

## The statements

* `rightMergerSquare` — `⟨⟨P ◁ Z°(C_E, C*) ▷ N⟩⟩ ; scUp ; (⟨M⟩ ◁ ⟨⟨P ◁ ((△°)⁻¹ ▷ N ; l_N)⟩⟩) = ⟨⟨P ◁ (bigSqMergeUp d M ▷ N)⟩⟩ ; scBoxUp`,
  with no hypothesis.
* `bigSqMergeUp_eq_core f` — inside the zigzag box: `Z°(C_E, C*) ; zigScalarUp ; (scalarBox ⟨f⟩ ◁ (△°)⁻¹) ; r = bigSqMergeUp d f`.
* `bigSqUp_snkOwn_frame f` — `sourceFrameOwn d G ; bigSqFrameScalarUp d f` is `C_E` under `R•_A ⊙ (U_A ⊗ −)`, the inverse tensorator
  `(tensorLeftComp A ⟨f⟩ E*)⁻¹`, then the tail cell `bigSqTailUp` at the head `R•_A ⊙ (U_A ⊗ ⟨f⟩)`.
* `bigSqUp_key f` — the re-bracketing `shWordIso` of the scalar passes the inverse tensorator into `C_E`; `genSourceUnit_eq f :
  genSourceUnit d f = sourceUnitCell d G ; (shWordIso ▷ E*)`; `bigSqFrameScalarUp_hom f` — the hom of `bigSqFrameScalarUp` written out (`rfl`).
* `bigSqTailCellUp K η δ : K ⊙ (q ⊙ p) ⟹ K ⊙ r` (any bicategory) — behind a head `K`, a 2-cell `η : U ⟹ r ⊙ r'` is inserted in front of
  `q ⊙ p` and `δ : (r' ⊙ q) ⊙ p ⟹ U` removes the last three 1-cells; `bigSqTailCellUp_natural` — it is natural in the head `K`.
* `bigSqTailUp d K` — `bigSqTailCellUp` at the unit of `R_A ⊣ R•_A` (`runitAdj A`, `Cattrace.Bicategory.Monoidal.TriangleAdjunction`) and
  at `(△*_A)⁻¹` after the re-bracketing `d.splitRightIso`; `bigSqKappaUp d f` — on the head of the frame, the tensorator
  `tensorLeftComp A G E` followed by `shWordIso` under `U_A ⊗ −`.
* `bigSq_merger_chase_up`, `bigSq_formal_key` (any category) — the two formal steps: the associativity of `≫`.

## Proof

`rightMergerSquare`: `scUp` is by definition `⟨⟨P ◁ (zigScalarUp ▷ N ; a)⟩⟩` followed by `scBoxUp` at the boxes `(P, Z° ⊙ N)`; the landed
`scBoxUp_natural_right` (`Cattrace.Bicategory.Monoidal.ScalarBoxNaturalUp`) carries the removal `(△°)⁻¹ ▷ N ; l_N` of the second box
through `scBoxUp`; what stands inside the word is then `bigSqMergeUp d M ▷ N` by `bigSqMergeUp_eq_core`, the functoriality of `⟨⟨−⟩⟩`
and bicategorical coherence (the tactic `bicategory`). `bigSqMergeUp_eq_core`: `sourceFrameOwn_eq_squarePC` turns `sourceFrameSquarePC` inside `bigSqMergeUp`
into `sourceFrameOwn`; `bigSqUp_snkOwn_frame`; `(△°)⁻¹` is by definition the inverse of `bigSqTStarIso` followed by `(△*_A)⁻¹`; the rest is
coherence.
`bigSqUp_snkOwn_frame`: the tail cell commutes with `bigSqKappaUp` on its head (`bigSqTailCellUp_natural`: the interchange law, Mathlib's
`whisker_exchange`, twice), a tensorator cancels its inverse, and `bigSqUp_key`. `bigSqUp_key`: `genSourceUnit_eq` under `U_A ⊗ −` and the
landed `MonoidalBicategory.DualPair.tensorLeftComp_inv_natural_left` (`Cattrace.Bicategory.Monoidal.DualPairHomEquiv`).

## The class, the source, the consumers

The statements about the datum bind `SymmetricMonoidalBicategoryWeak`; `bigSqTailCellUp` and its naturality hold in any bicategory,
the two formal steps in any category. No document states the square in this form; its content is the mirror of Figure 6.25 of
Campbell–Ponto (`fig:dual_triangle_compare`), which enters through `sourceFrameOwn_eq_squarePC`. The left column has the same proof in
`Cattrace.Paper.UmbraSquareBWeak.LeftMergerSquare` (`leftMergerSquare`). Consumer:
`Cattrace.Paper.UmbraSquareBWeak.RightBridgeOfScalarHead` (`rightBridge_of_scalarHead`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

/-- A formal step, in any category: the chase of the right merger square. -/
theorem bigSq_merger_chase_up {C : Type*} [Category C] {x₀ x₁ x₂ x₃ x₅ y : C}
    {a₁ : x₀ ⟶ x₁} {a₂ : x₁ ⟶ x₂} {b' : x₂ ⟶ x₃} {w : x₃ ⟶ x₅} {n : x₂ ⟶ y} {b : y ⟶ x₅} {m : x₀ ⟶ y}
    (hnat : n ≫ b = b' ≫ w) (hB : a₁ ≫ a₂ ≫ n = m) :
    a₁ ≫ (a₂ ≫ b') ≫ w = m ≫ b := by
  rw [← hB]
  simp only [Category.assoc]
  rw [hnat]

/-- A formal step, in any category: a factorization `m₃ = m₁ ; m₂` and a naturality square `m₂ ; t₂ = t₁ ; w`. -/
theorem bigSq_formal_key {C : Type*} [Category C] {x y z u v : C} {m₁ : x ⟶ y} {m₂ : y ⟶ z} {m₃ : x ⟶ z} {t₁ : y ⟶ u}
    {w : u ⟶ v} {t₂ : z ⟶ v} (h2 : m₃ = m₁ ≫ m₂) (h1 : m₂ ≫ t₂ = t₁ ≫ w) : m₁ ≫ t₁ ≫ w = m₃ ≫ t₂ := by
  rw [h2, Category.assoc, h1]

section Generic

variable {B : Type u} [Bicategory.{w, v} B]

/-- Generic (any bicategory), the mirror of `bigSqTailCell`: behind a head `K`, a unit `η : 1 ⟹ r ⊙ r'` is inserted in front of `q ⊙ p`
and `δ : (r' ⊙ q) ⊙ p ⟹ 1` removes the last three 1-cells. -/
def bigSqTailCellUp {x c a b : B} (K : x ⟶ c) {r : c ⟶ a} {r' : a ⟶ c} (η : 𝟙 c ⟶ r ≫ r') {q : c ⟶ b} {p : b ⟶ a}
    (δ : (r' ≫ q) ≫ p ⟶ 𝟙 a) : K ≫ (q ≫ p) ⟶ K ≫ r :=
  𝟙 _ ⊗≫ K ◁ (η ▷ (q ≫ p)) ⊗≫ (K ≫ r) ◁ δ ⊗≫ 𝟙 (K ≫ r)

/-- `bigSqTailCellUp` is natural in the head `K` (the interchange law of `B`, twice). -/
theorem bigSqTailCellUp_natural {x c a b : B} {K K' : x ⟶ c} (κ : K ⟶ K') {r : c ⟶ a} {r' : a ⟶ c} (η : 𝟙 c ⟶ r ≫ r')
    {q : c ⟶ b} {p : b ⟶ a} (δ : (r' ≫ q) ≫ p ⟶ 𝟙 a) :
    κ ▷ (q ≫ p) ≫ bigSqTailCellUp K' η δ = bigSqTailCellUp K η δ ≫ κ ▷ r := by
  unfold bigSqTailCellUp
  calc κ ▷ (q ≫ p) ≫ (𝟙 _ ⊗≫ K' ◁ (η ▷ (q ≫ p)) ⊗≫ (K' ≫ r) ◁ δ ⊗≫ 𝟙 (K' ≫ r))
      = 𝟙 _ ⊗≫ (κ ▷ (𝟙 c ≫ (q ≫ p)) ≫ K' ◁ (η ▷ (q ≫ p))) ⊗≫ (K' ≫ r) ◁ δ ⊗≫ 𝟙 (K' ≫ r) := by bicategory
    _ = 𝟙 _ ⊗≫ (K ◁ (η ▷ (q ≫ p)) ≫ κ ▷ ((r ≫ r') ≫ (q ≫ p))) ⊗≫ (K' ≫ r) ◁ δ ⊗≫ 𝟙 (K' ≫ r) := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ K ◁ (η ▷ (q ≫ p)) ⊗≫ ((κ ▷ r) ▷ ((r' ≫ q) ≫ p) ≫ (K' ≫ r) ◁ δ) ⊗≫ 𝟙 (K' ≫ r) := by bicategory
    _ = 𝟙 _ ⊗≫ K ◁ (η ▷ (q ≫ p)) ⊗≫ ((K ≫ r) ◁ δ ≫ (κ ▷ r) ▷ 𝟙 a) ⊗≫ 𝟙 (K' ≫ r) := by
        rw [← whisker_exchange]
    _ = (𝟙 _ ⊗≫ K ◁ (η ▷ (q ≫ p)) ⊗≫ (K ≫ r) ◁ δ ⊗≫ 𝟙 (K ≫ r)) ≫ κ ▷ r := by bicategory

end Generic

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- The re-merge of `U_A ⊗ (G ⊙ E)` and the re-bracketing of the scalar, on the head of the frame:
`(R•_A ⊙ (U_A ⊗ G)) ⊙ (U_A ⊗ E) ⟹ R•_A ⊙ (U_A ⊗ ⟨f⟩)`, `G = C₁ ⊙ X_f ⊙ b`. -/
abbrev bigSqKappaUp (f : A ⟶ A) :
    sourceFrame d (genSource d f) ≫ (𝟙 A ⊗ₘ d.ev) ⟶ runitInv A ≫ (𝟙 A ⊗ₘ shWord d f) :=
  (α_ (runitInv A) (𝟙 A ⊗ₘ genSource d f) (𝟙 A ⊗ₘ d.ev)).hom ≫
    runitInv A ◁ ((tensorLeftComp A (genSource d f) d.ev).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (shWordIso d f).hom))

/-- The tail of the column's own composite behind a head `K : A ⟶ A ⊗ I`: the unit of `R ⊣ R•` in front of `(U_A ⊗ E*) ⊙ P*`, then
`(△*_A)⁻¹` on `Q* ⊙ P* ≅ T*_A`. -/
abbrev bigSqTailUp (K : A ⟶ A ⊗ unitObj B) : K ≫ ((𝟙 A ⊗ₘ d.evDual) ≫ d.splitPStar) ⟶ K ≫ runit A :=
  bigSqTailCellUp K (runitAdj A).unit (d.splitRightIso.hom ≫ d.triangleStarInv)

/-- The frame's reading as the scalar box, written out (`rfl`). -/
theorem bigSqFrameScalarUp_hom (f : A ⟶ A) :
    (bigSqFrameScalarUp d f).hom =
      ((α_ (runitInv A) (𝟙 A ⊗ₘ genSource d f) ((𝟙 A ⊗ₘ d.ev) ≫ runit A)).hom ≫
        runitInv A ◁ ((α_ (𝟙 A ⊗ₘ genSource d f) (𝟙 A ⊗ₘ d.ev) (runit A)).inv ≫
          (tensorLeftComp A (genSource d f) d.ev).hom ▷ runit A)) ≫
        runitInv A ◁ ((tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (shWordIso d f).hom) ▷ runit A) := rfl

/-- The column's `C_E` out of the generalized source is `sourceUnitCell` followed by the re-bracketing of the scalar. -/
theorem genSourceUnit_eq (f : A ⟶ A) :
    genSourceUnit d f = sourceUnitCell d (genSource d f) ≫ (shWordIso d f).hom ▷ d.evDual := by
  unfold genSourceUnit sourceUnitCell shWordIso
  simp only [Category.assoc, Iso.trans_hom, whiskerLeftIso_hom]

/-- The re-bracketing of the scalar passes the first tensorator split into the column's `C_E`. -/
theorem bigSqUp_key (f : A ⟶ A) :
    (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ sourceUnitCell d (genSource d f)) ≫ (tensorLeftComp A (genSource d f ≫ d.ev) d.evDual).inv ≫
        (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (shWordIso d f).hom) ▷ (𝟙 A ⊗ₘ d.evDual) =
      (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ genSourceUnit d f) ≫ (tensorLeftComp A (shWord d f) d.evDual).inv := by
  have h2 := congrArg (tensorLeft A).map₂ (genSourceUnit_eq d f)
  rw [PrelaxFunctor.map₂_comp] at h2
  exact bigSq_formal_key h2 (MonoidalBicategory.DualPair.tensorLeftComp_inv_natural_left A (shWordIso d f).hom d.evDual)

/-- The column's own composite `sourceFrameOwn` followed by the reading of the frame as the scalar box of `⟨f⟩`: the second splitting of the
tensorator is undone and the scalar re-bracketed. -/
theorem bigSqUp_snkOwn_frame (f : A ⟶ A) :
    sourceFrameOwn d (genSource d f) ≫ (bigSqFrameScalarUp d f).hom =
      𝟙 _ ⊗≫ (runitInv A ◁ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ genSourceUnit d f)) ▷ d.splitPStar ⊗≫
        (runitInv A ◁ (tensorLeftComp A (shWord d f) d.evDual).inv) ▷ d.splitPStar ⊗≫
        bigSqTailUp d (runitInv A ≫ (𝟙 A ⊗ₘ shWord d f)) ⊗≫ 𝟙 (Cattrace.ScalarBox.scalarBox (X := A) (shWord d f)) := by
  have hx := bigSqTailCellUp_natural (bigSqKappaUp d f) (runitAdj A).unit (d.splitRightIso.hom ≫ d.triangleStarInv)
  have hk := bigSqUp_key d f
  calc sourceFrameOwn d (genSource d f) ≫ (bigSqFrameScalarUp d f).hom
      = 𝟙 _ ⊗≫ (runitInv A ◁ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ sourceUnitCell d (genSource d f))) ▷ d.splitPStar ⊗≫
          (runitInv A ◁ (tensorLeftComp A (genSource d f ≫ d.ev) d.evDual).inv) ▷ d.splitPStar ⊗≫
          (runitInv A ◁ ((tensorLeftComp A (genSource d f) d.ev).inv ▷ (𝟙 A ⊗ₘ d.evDual))) ▷ d.splitPStar ⊗≫
          (bigSqTailUp d (sourceFrame d (genSource d f) ≫ (𝟙 A ⊗ₘ d.ev)) ≫ bigSqKappaUp d f ▷ runit A) ⊗≫ 𝟙 (Cattrace.ScalarBox.scalarBox (X := A) (shWord d f)) := by
        rw [bigSqFrameScalarUp_hom]
        unfold sourceFrameOwn bigSqTailUp bigSqTailCellUp
        dsimp only [sourceFrame, zigUpSourceFrame, splitRightIso, Iso.trans_hom, Iso.symm_hom]
        simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp]
        bicategory
    _ = 𝟙 _ ⊗≫ (runitInv A ◁ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ sourceUnitCell d (genSource d f))) ▷ d.splitPStar ⊗≫
          (runitInv A ◁ (tensorLeftComp A (genSource d f ≫ d.ev) d.evDual).inv) ▷ d.splitPStar ⊗≫
          (runitInv A ◁ ((tensorLeftComp A (genSource d f) d.ev).inv ▷ (𝟙 A ⊗ₘ d.evDual))) ▷ d.splitPStar ⊗≫
          (bigSqKappaUp d f ▷ ((𝟙 A ⊗ₘ d.evDual) ≫ d.splitPStar) ≫ bigSqTailUp d (runitInv A ≫ (𝟙 A ⊗ₘ shWord d f))) ⊗≫ 𝟙 (Cattrace.ScalarBox.scalarBox (X := A) (shWord d f)) := by
        rw [hx]
    _ = 𝟙 _ ⊗≫ (runitInv A ◁ ((tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ sourceUnitCell d (genSource d f)) ≫
            (tensorLeftComp A (genSource d f ≫ d.ev) d.evDual).inv ≫
            (((tensorLeftComp A (genSource d f) d.ev).inv ≫ (tensorLeftComp A (genSource d f) d.ev).hom) ≫
              (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (shWordIso d f).hom)) ▷ (𝟙 A ⊗ₘ d.evDual))) ▷ d.splitPStar ⊗≫
          bigSqTailUp d (runitInv A ≫ (𝟙 A ⊗ₘ shWord d f)) ⊗≫ 𝟙 (Cattrace.ScalarBox.scalarBox (X := A) (shWord d f)) := by
        dsimp only [sourceFrame]
        simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp]
        bicategory
    _ = 𝟙 _ ⊗≫ (runitInv A ◁ ((tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ genSourceUnit d f) ≫
            (tensorLeftComp A (shWord d f) d.evDual).inv)) ▷ d.splitPStar ⊗≫
          bigSqTailUp d (runitInv A ≫ (𝟙 A ⊗ₘ shWord d f)) ⊗≫ 𝟙 (Cattrace.ScalarBox.scalarBox (X := A) (shWord d f)) := by
        rw [Iso.inv_hom_id, Category.id_comp, hk]
    _ = _ := by
        simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp]
        bicategory

/-- **The core identity**: inside the upper zigzag box, "the column's `C_E`, the scalar split off to the head (`zigScalarUp`), `(△°)⁻¹`" is
`bigSqMergeUp` (`△_A` then `ε_P`, then the frame read as the scalar box). From `sourceFrameOwn_eq_squarePC` and `bigSqUp_snkOwn_frame`; the rest
is coherence. -/
theorem bigSqMergeUp_eq_core (f : A ⟶ A) :
    ShadowEventsUpper.zigSourceMap (genSourceEvents d f) (genSourceUnit d f) ≫
        (Cattrace.ScalarBox.zigScalarUp d.evDual d.coevDual (shWord d f)).hom ≫
        Cattrace.ScalarBox.scalarBox (shWord d f) ◁ d.upperShadowDatum.triangle.inv ≫
        (ρ_ (Cattrace.ScalarBox.scalarBox (X := A) (shWord d f))).hom =
      bigSqMergeUp d f := by
  have hη : (runitAdj A).unit = (Cattrace.ScalarBox.rUnit A).hom := rfl
  have hOwn : sourceFrameSquarePC d (genSource d f) = sourceFrameOwn d (genSource d f) := (sourceFrameOwn_eq_squarePC d (genSource d f)).symm
  have hTri : d.upperShadowDatum.triangle.inv = (bigSqTStarIso d).inv ≫ d.triangleStarInv := rfl
  unfold bigSqMergeUp
  rw [hOwn, bigSqUp_snkOwn_frame, hTri]
  unfold ShadowEventsUpper.zigSourceMap Cattrace.ScalarBox.zigScalarUp bigSqZigUpSplit bigSqTailUp bigSqTailCellUp bigSqTStarIso
  rw [hη]
  dsimp only [zigUpSourceFrame, sourceFrame, splitRightIso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, bicategoricalIsoComp,
    MonoidalBicategory.triangleOneCellDual, ShadowEventsUpper.T]
  simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Bicategory.whiskerLeft_comp]
  bicategory

/-- **The merger square of the right half** (the proposition `RightMergerSquare`), proved with no hypothesis. -/
theorem rightMergerSquare : RightMergerSquare d M N P := by
  have hcore := bigSqMergeUp_eq_core d M
  have hB : P ◁ (ShadowEventsUpper.zigSourceMap (genSourceEvents d M) (genSourceUnit d M) ▷ N) ≫
        P ◁ ((Cattrace.ScalarBox.zigScalarUp d.evDual d.coevDual (shWord d M)).hom ▷ N ≫
          (α_ (Cattrace.ScalarBox.scalarBox (shWord d M)) (upperEvents d).T N).hom) ≫
        P ◁ (Cattrace.ScalarBox.scalarBox (shWord d M) ◁ (d.upperShadowDatum.triangle.inv ▷ N ≫ (λ_ N).hom)) =
      P ◁ (bigSqMergeUp d M ▷ N) := by
    rw [← hcore]
    bicategory
  have hnat := Cattrace.ScalarBox.scBoxUp_natural_right d.evDual d.coevDual (shWord d M) P
    (d.upperShadowDatum.triangle.inv ▷ N ≫ (λ_ N).hom)
  have hB' : d.dsh.map (P ◁ (ShadowEventsUpper.zigSourceMap (genSourceEvents d M) (genSourceUnit d M) ▷ N)) ≫
        d.dsh.map (P ◁ ((Cattrace.ScalarBox.zigScalarUp d.evDual d.coevDual (shWord d M)).hom ▷ N ≫
          (α_ (Cattrace.ScalarBox.scalarBox (shWord d M)) (upperEvents d).T N).hom)) ≫
        d.dsh.map (P ◁ (Cattrace.ScalarBox.scalarBox (shWord d M) ◁ (d.upperShadowDatum.triangle.inv ▷ N ≫ (λ_ N).hom))) =
      d.dsh.map (P ◁ (bigSqMergeUp d M ▷ N)) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hB]
  exact bigSq_merger_chase_up hnat hB'

end TwoDualizableData

end Cattrace
