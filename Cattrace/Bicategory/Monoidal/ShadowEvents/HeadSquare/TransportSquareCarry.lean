import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e5a
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided

/-!
# The back-carry of a strand across a composite and along a 2-cell

Three theorems, proved, no `sorry` (proved by SHEAF G3 hand CA for G4, 2026-12-02). Generic: a 0-cell `Z` and 1-cells; no datum, no
event.

`b` is the braiding and `U_Z` the identity 1-cell. `braidNat (𝟙 Z) g : (U_Z ⊗ g) ⊙ b_{Z,Y'} ≅ b_{Z,Y} ⊙ (g ⊗ U_Z)` is the pseudonaturality
square of the braiding at `(U_Z, g)` for `g : Y ⟶ Y'`; its inverse is the BACK-CARRY of the strand `Z` across `g`.
`tensorLeftComp Z g g'` and `tensorRightComp g g' Z` are the tensorators of `U_Z ⊗ −` and of `− ⊗ U_Z`; `tlWhisk Z μ` is `U_Z ⊗ μ` and
`trWhisk μ Z` is `μ ⊗ U_Z` for a 2-isomorphism `μ`.

* `headTransportSquare_carry₂ Z g g'` — the back-carry across `g ⊙ g'`, followed by the split of `U_Z ⊗ (g ⊙ g')` (the inverse of
  `tensorLeftComp Z g g'`, whiskered by the braiding), equals the split of `(g ⊙ g') ⊗ U_Z` (the inverse of `tensorRightComp g g' Z`,
  whiskered by the braiding), the back-carry across `g` and the back-carry across `g'`, with the associators of the bicategory
  between.
* `headTransportSquare_carry₂' Z g g'` — the same with the first split undone: `tensorRightComp g g' Z`, the back-carry across
  `g ⊙ g'` and the inverse of `tensorLeftComp Z g g'` compose to the back-carry across `g` followed by the back-carry across `g'`.
  The left side is the chain of `sourcePassBack` (`Cattrace.Bicategory.Monoidal.Weak.SourcePass.Cells`).
* `headTransportSquare_carryConj Z μ` — the back-carry is natural in the 1-cell: for `μ : G' ≅ G` the back-carry across `G'` is
  `μ ⊗ U_Z` (whiskered by the braiding), the back-carry across `G`, and the inverse of `U_Z ⊗ μ` (whiskered by the braiding).

**The class.** The three theorems are typed over and bind `BraidedMonoidalBicategoryStructWeak` (a fully weak monoidal bicategory
with the braiding as a pseudonatural adjoint equivalence), the class of the two landed lemmas below.

**Proof.** The landed `braidNat_id_comp_weak` (the square at a composite is the pasting `squarePaste` of the two squares, between
the tensorators) for the first two and `braidNat_id_conj_weak` (the square is natural in the 1-cell) for the third — both in
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e5a` —, with both sides inverted and the inverse pairs
cancelled. `squarePaste` is defined in `Cattrace.Bicategory.Monoidal.SlotRemovalSteps`, `tlWhisk` and `trWhisk` in
`Cattrace.Bicategory.Monoidal.NecklaceMoves`, `braidNat` in `Cattrace.Bicategory.Monoidal.Weak.Braided`. Nothing else of the class is
used.

**The consumer.** `headTransportSquare_datum` and `headTransportSquare`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.TransportSquare`), with `Z = dR.dual`: the strand `R'` of the upper shadow
word carried back across the box word.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- The back-carry of `Z` across a composite `g ⊙ g'`, behind the split of `𝟙 Z ⊗ (g ⊙ g')`: the split of `(g ⊙ g') ⊗ 𝟙 Z`, the
back-carry across `g`, the back-carry across `g'` (`braidNat_id_comp_weak` inverted). -/
theorem headTransportSquare_carry₂ (Z : B) {Y Y' Y'' : B} (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    (braidNat (𝟙 Z) (g ≫ g')).inv ≫ (tensorLeftComp Z g g').inv ▷ braid Z Y'' =
      braid Z Y ◁ (tensorRightComp g g' Z).inv ⊗≫ (braidNat (𝟙 Z) g).inv ▷ (g' ⊗ₘ 𝟙 Z) ⊗≫
        (𝟙 Z ⊗ₘ g) ◁ (braidNat (𝟙 Z) g').inv ⊗≫ 𝟙 (((𝟙 Z ⊗ₘ g) ≫ (𝟙 Z ⊗ₘ g')) ≫ braid Z Y'') := by
  rw [braidNat_id_comp_weak]
  simp only [Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Iso.symm_inv, squarePaste, Category.assoc,
    hom_inv_whiskerRight, Category.comp_id]
  bicategory

/-- The same between the two tensorators (the form of `sourcePassBack`): the split of `(g ⊙ g') ⊗ 𝟙 Z` undone, the back-carry
across `g ⊙ g'`, the split of `𝟙 Z ⊗ (g ⊙ g')` — is the back-carry across `g`, then across `g'`. -/
theorem headTransportSquare_carry₂' (Z : B) {Y Y' Y'' : B} (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    braid Z Y ◁ (tensorRightComp g g' Z).hom ≫ (braidNat (𝟙 Z) (g ≫ g')).inv ≫ (tensorLeftComp Z g g').inv ▷ braid Z Y'' =
      𝟙 (braid Z Y ≫ (g ⊗ₘ 𝟙 Z) ≫ (g' ⊗ₘ 𝟙 Z)) ⊗≫ (braidNat (𝟙 Z) g).inv ▷ (g' ⊗ₘ 𝟙 Z) ⊗≫
        (𝟙 Z ⊗ₘ g) ◁ (braidNat (𝟙 Z) g').inv ⊗≫ 𝟙 (((𝟙 Z ⊗ₘ g) ≫ (𝟙 Z ⊗ₘ g')) ≫ braid Z Y'') := by
  calc braid Z Y ◁ (tensorRightComp g g' Z).hom ≫ (braidNat (𝟙 Z) (g ≫ g')).inv ≫ (tensorLeftComp Z g g').inv ▷ braid Z Y''
      = braid Z Y ◁ ((tensorRightComp g g' Z).hom ≫ (tensorRightComp g g' Z).inv) ⊗≫ (braidNat (𝟙 Z) g).inv ▷ (g' ⊗ₘ 𝟙 Z) ⊗≫
          (𝟙 Z ⊗ₘ g) ◁ (braidNat (𝟙 Z) g').inv ⊗≫ 𝟙 (((𝟙 Z ⊗ₘ g) ≫ (𝟙 Z ⊗ₘ g')) ≫ braid Z Y'') := by
        rw [headTransportSquare_carry₂]
        bicategory
    _ = _ := by
        rw [Iso.hom_inv_id]
        bicategory

/-- The back-carry of `Z` is natural in the 1-cell: along `μ : G' ≅ G` (`braidNat_id_conj_weak` inverted). -/
theorem headTransportSquare_carryConj (Z : B) {W W' : B} {G' G : W ⟶ W'} (μ : G' ≅ G) :
    (braidNat (𝟙 Z) G').inv =
      braid Z W ◁ (trWhisk μ Z).hom ≫ (braidNat (𝟙 Z) G).inv ≫ (tlWhisk Z μ).inv ▷ braid Z W' := by
  rw [braidNat_id_conj_weak Z μ]
  simp only [Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Iso.symm_inv, Category.assoc, whiskerLeft_hom_inv_assoc,
    hom_inv_whiskerRight, Category.comp_id]

end BraidedMonoidalBicategory

end Cattrace
