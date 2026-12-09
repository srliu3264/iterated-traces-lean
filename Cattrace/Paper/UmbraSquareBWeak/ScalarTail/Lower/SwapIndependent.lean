import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells
import Cattrace.Paper.UmbraSquareBWeak.LeftSecondMergerOfSquares
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxNatUnit
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxNatKit
import Cattrace.Bicategory.Monoidal.ScalarBoxLeft
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.AdjunctionTriangle
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.PseudonaturalAdjointEquivalence

/-!
# The swap of a scalar box does not depend on the trivialization of the unit braiding

Seven definitions and nine theorems, proved, no `sorry` (typed and proved by SHEAF G4 hand S1V, 2026-12-02). The result, called (IND)
in the declaration docstrings:

`TwoDualizableData.bigSqBoxSwapOf_independent X s u u' : bigSqBoxSwapOf X s u' = bigSqBoxSwapOf X s u`

for a 0-cell `X`, a scalar `s : I ⟶ I` and ANY two isomorphisms `u`, `u' : b_{I,X} ⊙ R_X ≅ L_X`, and its consequence at a tensor,

`TwoDualizableData.bigSqBoxSwap_tensor_eq_split A A' s : bigSqBoxSwap (A ⊗ A') s = bigSqBoxSwapOf (A ⊗ A') s (braidUnitUSplitW A A')`.

## In words

`I` is the unit 0-cell, `U` an identity 1-cell, `b` the braiding, `L`, `R` the unitors, `L•`, `R•` their adjoint inverses. The swap
`bigSqBoxSwap X s : R•_X ⊙ (U_X ⊗ s) ⊙ R_X ≅ L•_X ⊙ (s ⊗ U_X) ⊙ L_X` of the right scalar box into the left one
(`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells`) is built from the unit cell `u_X = braidUnitUIso X : b_{I,X} ⊙ R_X ≅ L_X`
(`Cattrace.Bicategory.Monoidal.BraidingUnit`): the mate of `u_X⁻¹` on `R•_X`, the pseudonaturality square of the braiding at
`(s, U_X)` inverted, and `u_X`. `bigSqBoxSwapOf X s u` is the same text with a letter `u` in both places of `u_X`
(`bigSqBoxSwap_eq_bigSqBoxSwapOf`, by definition), and it is THE SAME 2-CELL FOR EVERY `u`.

The reason. Two isomorphisms into the equivalence 1-cell `L_X` differ by an automorphism of `L_X`, that is, by the twist
`unitTwist L Ψ = r⁻¹ ; (L ◁ Ψ) ; r` of an automorphism `Ψ` of `𝟙_X` (`iso_eq_comp_unitTwist`, from the left triangle identity of
`L_X ⊣ L•_X`). The trivialization enters the swap once inverted and once directly, so the swap changes by the conjugation of the
scalar box by `Ψ` (`swapCore_unitTwist`); and the right scalar box commutes with every 2-endomorphism of `𝟙_X`
(`scalarBox_comm_endo`).

At a tensor 0-cell the swap is therefore the one built from the split chain `braidUnitUSplitW A A'`
(`Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor`) — with no hypothesis: the proposition `BraidUnitUTensorWeak A A'` of that
module (the unit cell `u` at a tensor is the split chain; called (Ξ₂) in a declaration docstring) is not assumed. It is used in this
form in `Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.CrossBraidBMain`.

## The declarations

The abstract part, over an ARBITRARY bicategory (namespace `Cattrace`), with `L : y ⟶ x`, `L' : x ⟶ y`, a unit `ηL : 𝟙 ≅ L ≫ L'` and
a counit `ε : L' ≫ L ≅ 𝟙`:

* `unitTwist L Ψ : L ≅ L` — the twist; `iso_eq_comp_unitTwist ηL ε tri u u'` — `u' = u ≪≫ unitTwist L Ψ` for
  `Ψ = ε⁻¹ ; (L' ◁ (u⁻¹ ; u')) ; ε`, given the left triangle identity `tri`.
* `swapCore ε Mid u : Src ⟶ L' ≫ (F ≫ L)` — the swap with letters: `ε⁻¹`, `u⁻¹`, a middle cell `Mid` that does not hold `u`, `u`.
* `swapCore_unitTwist` — twisting `u` by a `Ψ` that commutes with the source box `Src` does not change `swapCore`;
  `swapCore_independent` — if `Src` commutes with every 2-endomorphism of `𝟙 x`, `swapCore ε Mid u' = swapCore ε Mid u`.
* `swapMid L' ηR n` — the middle with letters: the unit `ηR` of `R` inverted and a square `n` inverted;
  `swapText_hom_eq_swapCore` — the text of the swap (the mate through `varSrcFirst`, `varTgtLast` of
  `Cattrace.Bicategory.Monoidal.Struct`, the square inverted, `u`) is `swapCore ε (swapMid L' ηR n) u`.

The instance (namespace `TwoDualizableData`):

* `lunitRunitInvIsoOf X u`, `runitInvIsoOf X u`, `bigSqBoxSwapOf X s u` — the texts of `lunitRunitInv_iso_braidUnit X`,
  `runitInv_iso_lunitInv_braidUnit X` (`Cattrace.Bicategory.Monoidal.BraidingUnit`) and of `bigSqBoxSwap X s` with the letter `u`;
  `bigSqBoxSwap_eq_bigSqBoxSwapOf` (`rfl`).
* `bigSqBoxSwapMid X s` — `swapMid` at `L•_X`, the unit `Cattrace.ScalarBox.rUnit X` of `R_X` and the square `braidNat s (𝟙 X)`;
  `bigSqBoxSwapOf_hom` — `(bigSqBoxSwapOf X s u).hom = swapCore (lCounit X) (bigSqBoxSwapMid X s) u`.
* `scalarBox_comm_endo X s ψ` — the right scalar box commutes with `ψ : 𝟙 X ⟶ 𝟙 X`.
* `bigSqBoxSwapOf_independent`, `bigSqBoxSwap_tensor_eq_split` — the two results above.

## The class

The abstract part holds in any bicategory. The instance binds `SymmetricMonoidalBicategoryWeak`, the class over which the swap is
typed; its proofs cite no fact about the braiding — the 1-cell `b_{I,X}` and the square `braidNat s (𝟙 X)` are carried as letters.

## Proofs

* `iso_eq_comp_unitTwist`: the triangle identity solved for `L ◁ ε` and for `L ◁ ε⁻¹`, one interchange.
* `swapCore_unitTwist`: two interchanges (`whisker_exchange`), the hypothesis, and `Ψ⁻¹ ; Ψ = 𝟙`.
* `scalarBox_comm_endo`: the naturality of the centrality of the right box in the 1-cell it passes, `Cattrace.ScalarBox.scalarBoxNat_natural₂ ψ s`
  (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxNatKit`), at the identity 1-cell, where the centrality is the pair of
  unitors, `scalarBoxNatUnit X s` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxNatUnit`).
* `bigSqBoxSwapOf_independent`: `bigSqBoxSwapOf_hom` on both sides, then `swapCore_independent` at the unit `lUnit X` and the counit
  `lCounit X` of `L_X` (`Cattrace.Bicategory.Monoidal.ScalarBoxLeft`), the left triangle identity in the form
  `left_triangle_explicit` (`Cattrace.Bicategory.AdjunctionTriangle`) and `scalarBox_comm_endo X s`.
* `bigSqBoxSwap_tensor_eq_split`: `bigSqBoxSwapOf_independent` at `braidUnitUSplitW A A'` and `braidUnitUIso (A ⊗ A')`.

**Source.** No document states it; it is a remark of G4's direct route for the weak big square.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

/-! ### The abstract part (any bicategory) -/

section Abstract

variable {C : Type u} [Bicategory.{w, v} C] {x y : C}

/-- The automorphism of a 1-cell `L : y ⟶ x` given by an automorphism `Ψ` of `𝟙 x` behind it. -/
def unitTwist (L : y ⟶ x) (Ψ : 𝟙 x ≅ 𝟙 x) : L ≅ L :=
  (ρ_ L).symm ≪≫ whiskerLeftIso L Ψ ≪≫ ρ_ L

/-- Two isomorphisms into an equivalence 1-cell `L` (adjoint inverse `L'`, unit `ηL`, counit `ε`, left triangle identity) differ by
the twist of an automorphism of `𝟙 x`: `u' = u ≫ twist(ε⁻¹ ≫ L' ◁ (u⁻¹ ≫ u') ≫ ε)`. -/
theorem iso_eq_comp_unitTwist {L : y ⟶ x} {L' : x ⟶ y} {P : y ⟶ x} (ηL : 𝟙 y ≅ L ≫ L') (ε : L' ≫ L ≅ 𝟙 x)
    (tri : ηL.hom ▷ L ≫ (α_ L L' L).hom ≫ L ◁ ε.hom = (λ_ L).hom ≫ (ρ_ L).inv) (u u' : P ≅ L) :
    u' = u ≪≫ unitTwist L (ε.symm ≪≫ whiskerLeftIso L' (u.symm ≪≫ u') ≪≫ ε) := by
  have key : ∀ φ : L ⟶ L, (ρ_ L).inv ≫ L ◁ (ε.inv ≫ L' ◁ φ ≫ ε.hom) ≫ (ρ_ L).hom = φ := by
    intro φ
    have h2 : L ◁ ε.hom = (α_ L L' L).inv ≫ ηL.inv ▷ L ≫ (λ_ L).hom ≫ (ρ_ L).inv := by
      rw [← tri]
      simp
    have h1 : L ◁ ε.inv = (ρ_ L).hom ≫ (λ_ L).inv ≫ ηL.hom ▷ L ≫ (α_ L L' L).hom := by
      rw [← cancel_mono (L ◁ ε.hom), whiskerLeft_inv_hom]
      simp only [Category.assoc]
      rw [tri]
      simp
    calc (ρ_ L).inv ≫ L ◁ (ε.inv ≫ L' ◁ φ ≫ ε.hom) ≫ (ρ_ L).hom
        = (ρ_ L).inv ≫ L ◁ ε.inv ≫ L ◁ (L' ◁ φ) ≫ L ◁ ε.hom ≫ (ρ_ L).hom := by
          simp only [whiskerLeft_comp, Category.assoc]
      _ = (ρ_ L).inv ≫ ((ρ_ L).hom ≫ (λ_ L).inv ≫ ηL.hom ▷ L ≫ (α_ L L' L).hom) ≫ L ◁ (L' ◁ φ) ≫
            ((α_ L L' L).inv ≫ ηL.inv ▷ L ≫ (λ_ L).hom ≫ (ρ_ L).inv) ≫ (ρ_ L).hom := by rw [h1, h2]
      _ = (λ_ L).inv ≫ (ηL.hom ▷ L ≫ (L ≫ L') ◁ φ) ≫ ηL.inv ▷ L ≫ (λ_ L).hom := by bicategory
      _ = (λ_ L).inv ≫ (𝟙 y ◁ φ ≫ ηL.hom ▷ L) ≫ ηL.inv ▷ L ≫ (λ_ L).hom := by rw [← whisker_exchange]
      _ = φ := by simp
  apply Iso.ext
  simp only [unitTwist, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
  rw [key, Iso.hom_inv_id_assoc]

/-- The swap with letters: `ε` the counit of `L`, `u : P ≅ L` the trivialization, used once inverted and once directly around a
middle cell `Mid` that does not hold it. -/
def swapCore {L : y ⟶ x} {L' : x ⟶ y} {P : y ⟶ x} {F : y ⟶ y} {Src : x ⟶ x} (ε : L' ≫ L ≅ 𝟙 x)
    (Mid : (L' ≫ P) ≫ Src ⟶ (L' ≫ F) ≫ P) (u : P ≅ L) : Src ⟶ L' ≫ (F ≫ L) :=
  𝟙 Src ⊗≫ ε.inv ▷ Src ⊗≫ L' ◁ (u.inv ▷ Src) ⊗≫ Mid ⊗≫ (L' ≫ F) ◁ u.hom ⊗≫ 𝟙 (L' ≫ (F ≫ L))

/-- Twisting the trivialization by an automorphism `Ψ` of `𝟙 x` that commutes with the source box does not change the swap. -/
theorem swapCore_unitTwist {L : y ⟶ x} {L' : x ⟶ y} {P : y ⟶ x} {F : y ⟶ y} {Src : x ⟶ x} (ε : L' ≫ L ≅ 𝟙 x)
    (Mid : (L' ≫ P) ≫ Src ⟶ (L' ≫ F) ≫ P) (u : P ≅ L) (Ψ : 𝟙 x ≅ 𝟙 x)
    (hc : Ψ.hom ▷ Src ≫ (λ_ Src).hom ≫ (ρ_ Src).inv = (λ_ Src).hom ≫ (ρ_ Src).inv ≫ Src ◁ Ψ.hom) :
    swapCore ε Mid (u ≪≫ unitTwist L Ψ) = swapCore ε Mid u := by
  simp only [swapCore, unitTwist, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv]
  calc _ = 𝟙 Src ⊗≫ (ε.inv ▷ (𝟙 x ≫ Src) ≫ (L' ≫ L) ◁ (Ψ.inv ▷ Src)) ⊗≫ L' ◁ (u.inv ▷ Src) ⊗≫ Mid ⊗≫
          (L' ≫ F) ◁ u.hom ⊗≫ (L' ≫ (F ≫ L)) ◁ Ψ.hom ⊗≫ 𝟙 (L' ≫ (F ≫ L)) := by
        bicategory
    _ = 𝟙 Src ⊗≫ (𝟙 x ◁ (Ψ.inv ▷ Src) ≫ ε.inv ▷ (𝟙 x ≫ Src)) ⊗≫ L' ◁ (u.inv ▷ Src) ⊗≫ Mid ⊗≫
          (L' ≫ F) ◁ u.hom ⊗≫ (L' ≫ (F ≫ L)) ◁ Ψ.hom ⊗≫ 𝟙 (L' ≫ (F ≫ L)) := by
        rw [← whisker_exchange]
    _ = 𝟙 Src ⊗≫ Ψ.inv ▷ Src ⊗≫
          ((𝟙 Src ⊗≫ ε.inv ▷ Src ⊗≫ L' ◁ (u.inv ▷ Src) ⊗≫ Mid ⊗≫ (L' ≫ F) ◁ u.hom ⊗≫ 𝟙 (L' ≫ (F ≫ L))) ▷ 𝟙 x ≫
            (L' ≫ (F ≫ L)) ◁ Ψ.hom) ⊗≫ 𝟙 (L' ≫ (F ≫ L)) := by
        bicategory
    _ = 𝟙 Src ⊗≫ Ψ.inv ▷ Src ⊗≫
          (Src ◁ Ψ.hom ≫
            (𝟙 Src ⊗≫ ε.inv ▷ Src ⊗≫ L' ◁ (u.inv ▷ Src) ⊗≫ Mid ⊗≫ (L' ≫ F) ◁ u.hom ⊗≫ 𝟙 (L' ≫ (F ≫ L))) ▷ 𝟙 x) ⊗≫
          𝟙 (L' ≫ (F ≫ L)) := by
        rw [← whisker_exchange]
    _ = 𝟙 Src ⊗≫ (Ψ.inv ▷ Src ≫ (λ_ Src).hom ≫ (ρ_ Src).inv ≫ Src ◁ Ψ.hom) ⊗≫
          (𝟙 Src ⊗≫ ε.inv ▷ Src ⊗≫ L' ◁ (u.inv ▷ Src) ⊗≫ Mid ⊗≫ (L' ≫ F) ◁ u.hom ⊗≫ 𝟙 (L' ≫ (F ≫ L))) := by
        bicategory
    _ = 𝟙 Src ⊗≫ (Ψ.inv ▷ Src ≫ Ψ.hom ▷ Src ≫ (λ_ Src).hom ≫ (ρ_ Src).inv) ⊗≫
          (𝟙 Src ⊗≫ ε.inv ▷ Src ⊗≫ L' ◁ (u.inv ▷ Src) ⊗≫ Mid ⊗≫ (L' ≫ F) ◁ u.hom ⊗≫ 𝟙 (L' ≫ (F ≫ L))) := by
        rw [← hc]
    _ = 𝟙 Src ⊗≫ (Ψ.inv ≫ Ψ.hom) ▷ Src ⊗≫
          (𝟙 Src ⊗≫ ε.inv ▷ Src ⊗≫ L' ◁ (u.inv ▷ Src) ⊗≫ Mid ⊗≫ (L' ≫ F) ◁ u.hom ⊗≫ 𝟙 (L' ≫ (F ≫ L))) := by
        bicategory
    _ = _ := by
        rw [Iso.inv_hom_id]
        bicategory

/-- **(IND), abstractly**: if the source box commutes with every 2-endomorphism of `𝟙 x`, the swap is the same for any two
trivializations. -/
theorem swapCore_independent {L : y ⟶ x} {L' : x ⟶ y} {P : y ⟶ x} {F : y ⟶ y} {Src : x ⟶ x} (ηL : 𝟙 y ≅ L ≫ L')
    (ε : L' ≫ L ≅ 𝟙 x) (tri : ηL.hom ▷ L ≫ (α_ L L' L).hom ≫ L ◁ ε.hom = (λ_ L).hom ≫ (ρ_ L).inv)
    (Mid : (L' ≫ P) ≫ Src ⟶ (L' ≫ F) ≫ P)
    (hc : ∀ ψ : 𝟙 x ⟶ 𝟙 x, ψ ▷ Src ≫ (λ_ Src).hom ≫ (ρ_ Src).inv = (λ_ Src).hom ≫ (ρ_ Src).inv ≫ Src ◁ ψ)
    (u u' : P ≅ L) : swapCore ε Mid u' = swapCore ε Mid u :=
  (congrArg (swapCore ε Mid) (iso_eq_comp_unitTwist ηL ε tri u u')).trans (swapCore_unitTwist ε Mid u _ (hc _))

/-- The middle of the swap, with letters: the unit `ηR` of `R` (inverted) and the square `n` (inverted); it does not hold the
trivialization. -/
def swapMid {z : C} (L' : x ⟶ y) {R : z ⟶ x} {R' : x ⟶ z} {b : y ⟶ z} {F : y ⟶ y} {G : z ⟶ z} (ηR : 𝟙 z ≅ R ≫ R')
    (n : F ≫ b ≅ b ≫ G) : (L' ≫ (b ≫ R)) ≫ (R' ≫ (G ≫ R)) ⟶ (L' ≫ F) ≫ (b ≫ R) :=
  𝟙 ((L' ≫ (b ≫ R)) ≫ (R' ≫ (G ≫ R))) ⊗≫ (L' ≫ b) ◁ (ηR.inv ▷ (G ≫ R)) ⊗≫ L' ◁ (n.inv ▷ R) ⊗≫ 𝟙 ((L' ≫ F) ≫ (b ≫ R))

/-- The text of the swap (the mate of `u⁻¹` through `varSrcFirst`, `varTgtLast`; the square `n` inverted; `u`) is `swapCore`. -/
theorem swapText_hom_eq_swapCore {z : C} {L : y ⟶ x} {L' : x ⟶ y} {R : z ⟶ x} {R' : x ⟶ z} {b : y ⟶ z} {F : y ⟶ y}
    {G : z ⟶ z} (ε : L' ≫ L ≅ 𝟙 x) (ηR : 𝟙 z ≅ R ≫ R') (n : F ≫ b ≅ b ≫ G) (u : b ≫ R ≅ L) :
    (whiskerRightIso (varSrcFirst ε (varTgtLast ηR u.symm)) (G ≫ R) ≪⊗≫ whiskerLeftIso L' (whiskerRightIso n.symm R) ≪⊗≫
        whiskerLeftIso L' (whiskerLeftIso F u) ≪⊗≫ Iso.refl (L' ≫ (F ≫ L))).hom =
      swapCore ε (swapMid L' ηR n) u := by
  simp only [swapCore, swapMid, varSrcFirst, varTgtLast, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp]
  bicategory

end Abstract

/-! ### The instance: `bigSqBoxSwap` -/

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

noncomputable section

/-- The text of `lunitRunitInv_iso_braidUnit X` with a letter `u` in the place of `braidUnitUIso X`. -/
def lunitRunitInvIsoOf (X : B) (u : braid (unitObj B) X ≫ runit X ≅ lunit X) :
    lunit X ≫ runitInv X ≅ braid (unitObj B) X :=
  varTgtLast (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) X) u.symm

/-- The text of `runitInv_iso_lunitInv_braidUnit X` with a letter `u` in the place of `braidUnitUIso X`: the mate of `u⁻¹`. -/
def runitInvIsoOf (X : B) (u : braid (unitObj B) X ≫ runit X ≅ lunit X) :
    runitInv X ≅ lunitInv X ≫ braid (unitObj B) X :=
  varSrcFirst (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) X) (lunitRunitInvIsoOf X u)

/-- The text of `bigSqBoxSwap X s` with a letter `u` in the place of the unit cell `braidUnitUIso X` (both of its occurrences: the
mate on `R•_X` and the last cell). -/
def bigSqBoxSwapOf (X : B) (s : unitObj B ⟶ unitObj B) (u : braid (unitObj B) X ≫ runit X ≅ lunit X) :
    Cattrace.ScalarBox.scalarBox (X := X) s ≅ bigSqBoxLeft (X := X) s :=
  whiskerRightIso (runitInvIsoOf X u) ((𝟙 X ⊗ₘ s) ≫ runit X) ≪⊗≫
    whiskerLeftIso (lunitInv X) (whiskerRightIso (braidNat s (𝟙 X)).symm (runit X)) ≪⊗≫
    whiskerLeftIso (lunitInv X) (whiskerLeftIso (s ⊗ₘ 𝟙 X) u) ≪⊗≫
    Iso.refl (lunitInv X ≫ ((s ⊗ₘ 𝟙 X) ≫ lunit X))

/-- `bigSqBoxSwap X s` is `bigSqBoxSwapOf X s` at the unit cell `u_X` (by definition). -/
theorem bigSqBoxSwap_eq_bigSqBoxSwapOf (X : B) (s : unitObj B ⟶ unitObj B) :
    bigSqBoxSwap X s = bigSqBoxSwapOf X s (braidUnitUIso X) :=
  rfl

/-- The middle of the swap, which does not hold the trivialization: the unit of `R_X` (inverted) and the pseudonaturality of the
braiding at `(s, U_X)` (inverted). -/
def bigSqBoxSwapMid (X : B) (s : unitObj B ⟶ unitObj B) :
    (lunitInv X ≫ (braid (unitObj B) X ≫ runit X)) ≫ Cattrace.ScalarBox.scalarBox (X := X) s ⟶
      (lunitInv X ≫ (s ⊗ₘ 𝟙 X)) ≫ (braid (unitObj B) X ≫ runit X) :=
  swapMid (lunitInv X) (Cattrace.ScalarBox.rUnit X) (braidNat s (𝟙 X))

/-- `bigSqBoxSwapOf` in the abstract form `swapCore`. -/
theorem bigSqBoxSwapOf_hom (X : B) (s : unitObj B ⟶ unitObj B) (u : braid (unitObj B) X ≫ runit X ≅ lunit X) :
    (bigSqBoxSwapOf X s u).hom = swapCore (lCounit X) (bigSqBoxSwapMid X s) u :=
  swapText_hom_eq_swapCore (lCounit X) (Cattrace.ScalarBox.rUnit X) (braidNat s (𝟙 X)) u

/-- A right scalar box commutes with every 2-endomorphism of `𝟙 X`: the 2-cell naturality of its centrality
(`Cattrace.ScalarBox.scalarBoxNat_natural₂`) at the unit law of the centrality (`scalarBoxNatUnit`). -/
theorem scalarBox_comm_endo (X : B) (s : unitObj B ⟶ unitObj B) (ψ : 𝟙 X ⟶ 𝟙 X) :
    ψ ▷ Cattrace.ScalarBox.scalarBox (X := X) s ≫ (λ_ (Cattrace.ScalarBox.scalarBox (X := X) s)).hom ≫ (ρ_ (Cattrace.ScalarBox.scalarBox (X := X) s)).inv =
      (λ_ (Cattrace.ScalarBox.scalarBox (X := X) s)).hom ≫ (ρ_ (Cattrace.ScalarBox.scalarBox (X := X) s)).inv ≫ Cattrace.ScalarBox.scalarBox (X := X) s ◁ ψ := by
  have h := Cattrace.ScalarBox.scalarBoxNat_natural₂ ψ s
  have hu : (Cattrace.ScalarBox.scalarBoxNat (𝟙 X) s).hom =
      (ρ_ (Cattrace.ScalarBox.scalarBox (X := X) s)).hom ≫ (λ_ (Cattrace.ScalarBox.scalarBox (X := X) s)).inv := scalarBoxNatUnit X s
  rw [hu] at h
  have h' : ψ ▷ Cattrace.ScalarBox.scalarBox (X := X) s = (λ_ (Cattrace.ScalarBox.scalarBox (X := X) s)).hom ≫
      (ρ_ (Cattrace.ScalarBox.scalarBox (X := X) s)).inv ≫ (Cattrace.ScalarBox.scalarBox (X := X) s ◁ ψ ≫ (ρ_ (Cattrace.ScalarBox.scalarBox (X := X) s)).hom ≫
        (λ_ (Cattrace.ScalarBox.scalarBox (X := X) s)).inv) := by
    rw [h]
    simp
  rw [h']
  simp

/-- **(IND)**: the swap of the scalar box is the same for any two isomorphisms `b_{I,X} ⊙ R_X ≅ L_X`. -/
theorem bigSqBoxSwapOf_independent (X : B) (s : unitObj B ⟶ unitObj B) (u u' : braid (unitObj B) X ≫ runit X ≅ lunit X) :
    bigSqBoxSwapOf X s u' = bigSqBoxSwapOf X s u := by
  apply Iso.ext
  rw [bigSqBoxSwapOf_hom, bigSqBoxSwapOf_hom]
  exact swapCore_independent (lUnit X) (lCounit X) ((lunitEquiv B).app X).adj.left_triangle_explicit (bigSqBoxSwapMid X s)
    (scalarBox_comm_endo X s) u u'

/-- **The swap at a tensor object is the swap built from the split chain** — without the proposition `BraidUnitUTensorWeak A A'`. -/
theorem bigSqBoxSwap_tensor_eq_split (A A' : B) (s : unitObj B ⟶ unitObj B) :
    bigSqBoxSwap (A ⊗ A') s = bigSqBoxSwapOf (A ⊗ A') s (braidUnitUSplitW A A') :=
  bigSqBoxSwapOf_independent (A ⊗ A') s (braidUnitUSplitW A A') (braidUnitUIso (A ⊗ A'))

end

end TwoDualizableData

end Cattrace
