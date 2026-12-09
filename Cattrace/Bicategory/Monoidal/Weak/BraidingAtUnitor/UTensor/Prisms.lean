import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocSlotComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocNatFirstComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocInvSlotCompFirst
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCellsComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCellsNatural
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportR1

/-!
# The core of (W) of the second unit leaf (Ξ₂): the three prisms `pr1`, `pr2`, `pr3`

Part module of the second probe of the family of the weak unit leaves (owner of the statements: G3 hand GR, typed in
`lean/.sandbox/G3/xi2_faces_GR/scratch/CoreRules.lean` 158d4e8a, rules `pr1`–`pr3` of its core of (W); proofs: G3 hand BN, 2026-12-02).
Each rule is a PRISM of the associator at the 2-isomorphism `u⁻¹ = (braidUnitUIso −).symm : L ≅ b_{I,−} ≫ R` in one slot, identities in the
others: the cell of `a` (or `a•`) at `L` against the cells at `b_{I,−}` and at `R`, with `u⁻¹` under the two tensors, split.

**Proof pattern** (that of the landed `assocInvNat_id_iso_id_prism`, `Weak/BraidingAtUnitor/AssocInvPrism`): the 2-naturality of the
associator's cell at `u⁻¹` in the slot, the composition law of that cell at `b_{I,−} ≫ R`, the tensorators behind against their
inverses; coherence. The landed facts used, by rule:

* `pr3` (middle slot of `a`): `assocNat_natural`, `assocNat_id_comp_id_hom`;
* `pr1` (first slot of `a`, with the unit constraint `tensorIdRight` behind the cell, i.e. the cell `assocNatFirst`):
  `assocNat_natural₁`, `tensorIdRight_natural`, `assocNatFirst_comp_hom`;
* `pr2` (first slot of `a•`, with the unit constraint in front of the cell): `assocInvNat_natural₁`, `tensorIdRight_natural`,
  `assocInvNat_comp_id_id`, `tensorIdRight_comp_tensorRightComp_inv`, and one interchange that brings the unit constraint of
  `b_{I,−}` behind the two cells at `R`, as the rule has them.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- **Rule `pr1`**: a at (u_Z⁻¹, U_Y, U_W). -/
theorem unitTensorCore_pr1 (Y Z W : B) :
    𝟙 (((lunit Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ assoc Z Y W) ⊗≫
        (trComp₁₂ (trComp₁₂ (braidUnitUIso Z).symm Y) W).hom ▷ assoc Z Y W ⊗≫
        ((braid (unitObj B) Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ◁ (assocNat (runit Z) (𝟙 Y) (𝟙 W)).hom ⊗≫
        (((braid (unitObj B) Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ assoc (Z ⊗ (unitObj B)) Y W) ◁ (tensorIdRight (runit Z) Y W).hom ⊗≫
        (assocNat (braid (unitObj B) Z) (𝟙 Y) (𝟙 W)).hom ▷ (runit Z ⊗ₘ 𝟙 (Y ⊗ W)) ⊗≫
        assoc ((unitObj B) ⊗ Z) Y W ◁ ((tensorIdRight (braid (unitObj B) Z) Y W).hom ▷ (runit Z ⊗ₘ 𝟙 (Y ⊗ W))) ⊗≫
        𝟙 (assoc ((unitObj B) ⊗ Z) Y W ≫ (braid (unitObj B) Z ⊗ₘ 𝟙 (Y ⊗ W)) ≫ (runit Z ⊗ₘ 𝟙 (Y ⊗ W))) =
      𝟙 (((lunit Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ assoc Z Y W) ⊗≫
        (assocNat (lunit Z) (𝟙 Y) (𝟙 W)).hom ⊗≫
        assoc ((unitObj B) ⊗ Z) Y W ◁ (tensorIdRight (lunit Z) Y W).hom ⊗≫
        assoc ((unitObj B) ⊗ Z) Y W ◁ (trComp₁₂ (braidUnitUIso Z).symm (Y ⊗ W)).hom ⊗≫
        𝟙 (assoc ((unitObj B) ⊗ Z) Y W ≫ (braid (unitObj B) Z ⊗ₘ 𝟙 (Y ⊗ W)) ≫ (runit Z ⊗ₘ 𝟙 (Y ⊗ W))) := by
  -- (PRISM) the 2-naturality of `a` in its first slot at `u⁻¹`, and of the unit constraint
  have h1 : (trWhisk (trWhisk (braidUnitUIso Z).symm Y) W).hom ▷ assoc Z Y W ≫
        (assocNat (braid (unitObj B) Z ≫ runit Z) (𝟙 Y) (𝟙 W)).hom =
      (assocNat (lunit Z) (𝟙 Y) (𝟙 W)).hom ≫
        assoc ((unitObj B) ⊗ Z) Y W ◁ (tensorFun B).map₂ ((braidUnitUIso Z).symm.hom ×ₘ 𝟙 (𝟙 Y ⊗ₘ 𝟙 W)) :=
    assocNat_natural₁ (braidUnitUIso Z).symm.hom (𝟙 Y) (𝟙 W)
  have h2 : (tensorFun B).map₂ ((braidUnitUIso Z).symm.hom ×ₘ 𝟙 (𝟙 Y ⊗ₘ 𝟙 W)) ≫
        (tensorIdRight (braid (unitObj B) Z ≫ runit Z) Y W).hom =
      (tensorIdRight (lunit Z) Y W).hom ≫ (trWhisk (braidUnitUIso Z).symm (Y ⊗ W)).hom :=
    tensorIdRight_natural (braidUnitUIso Z).symm.hom Y W
  have hNF : (trWhisk (trWhisk (braidUnitUIso Z).symm Y) W).hom ▷ assoc Z Y W ≫
        (assocNatFirst (braid (unitObj B) Z ≫ runit Z) Y W).hom =
      (assocNatFirst (lunit Z) Y W).hom ≫
        assoc ((unitObj B) ⊗ Z) Y W ◁ (trWhisk (braidUnitUIso Z).symm (Y ⊗ W)).hom := by
    simp only [assocNatFirst, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
    rw [reassoc_of% h1, ← whiskerLeft_comp, h2, whiskerLeft_comp]
  -- (COMPOSITION) the first-slot cell of `a` at `b ≫ R` between the tensorators
  have hC := assocNatFirst_comp_hom (braid (unitObj B) Z) (runit Z) Y W
  have hL : (trComp₁₂ (trComp₁₂ (braidUnitUIso Z).symm Y) W).hom =
      (trWhisk (trWhisk (braidUnitUIso Z).symm Y) W).hom ≫
        (trWhisk (tensorRightComp (braid (unitObj B) Z) (runit Z) Y) W).inv ≫
        (tensorRightComp (braid (unitObj B) Z ⊗ₘ 𝟙 Y) (runit Z ⊗ₘ 𝟙 Y) W).inv := by
    simp only [trComp₁₂, trWhisk_trans_weak, trWhisk_symm_weak, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  have hR : (trComp₁₂ (braidUnitUIso Z).symm (Y ⊗ W)).hom =
      (trWhisk (braidUnitUIso Z).symm (Y ⊗ W)).hom ≫ (tensorRightComp (braid (unitObj B) Z) (runit Z) (Y ⊗ W)).inv := by
    simp only [trComp₁₂, Iso.trans_hom, Iso.symm_hom]
  have hT : assoc ((unitObj B) ⊗ Z) Y W ◁ (tensorRightComp (braid (unitObj B) Z) (runit Z) (Y ⊗ W)).hom ≫
      assoc ((unitObj B) ⊗ Z) Y W ◁ (tensorRightComp (braid (unitObj B) Z) (runit Z) (Y ⊗ W)).inv = 𝟙 _ := by
    rw [← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id]
  have hM : (tensorFun B).map₂ ((tensorRightComp (braid (unitObj B) Z) (runit Z) Y).inv ×ₘ 𝟙 (𝟙 W)) =
      (trWhisk (tensorRightComp (braid (unitObj B) Z) (runit Z) Y) W).inv := rfl
  -- the prism in terms of the first-slot cells `assocNatFirst`
  have core : (assocNatFirst (lunit Z) Y W).hom ≫
        assoc ((unitObj B) ⊗ Z) Y W ◁ (trComp₁₂ (braidUnitUIso Z).symm (Y ⊗ W)).hom =
      (trComp₁₂ (trComp₁₂ (braidUnitUIso Z).symm Y) W).hom ▷ assoc Z Y W ⊗≫
        ((braid (unitObj B) Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ◁ (assocNatFirst (runit Z) Y W).hom ⊗≫
        (assocNatFirst (braid (unitObj B) Z) Y W).hom ▷ (runit Z ⊗ₘ 𝟙 (Y ⊗ W)) ⊗≫ 𝟙 _ := by
    rw [hL, hR, whiskerLeft_comp, ← reassoc_of% hNF, hC]
    simp only [Category.assoc]
    rw [hT, Category.comp_id, hM]
    bicategory
  have hF : ∀ {X X' : B} (g : X ⟶ X'), (assocNatFirst g Y W).hom =
      (assocNat g (𝟙 Y) (𝟙 W)).hom ≫ assoc X Y W ◁ (tensorIdRight g Y W).hom := fun g => by
    simp only [assocNatFirst, Iso.trans_hom, whiskerLeftIso_hom]
  simp only [hF] at core
  symm
  calc _ = 𝟙 _ ⊗≫ (((assocNat (lunit Z) (𝟙 Y) (𝟙 W)).hom ≫
              assoc ((unitObj B) ⊗ Z) Y W ◁ (tensorIdRight (lunit Z) Y W).hom) ≫
            assoc ((unitObj B) ⊗ Z) Y W ◁ (trComp₁₂ (braidUnitUIso Z).symm (Y ⊗ W)).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [core]; bicategory

/-- **Rule `pr2`**: a• at (u_Z⁻¹, U_W, U_Y). -/
theorem unitTensorCore_pr2 (Y Z W : B) :
    𝟙 ((lunit Z ⊗ₘ 𝟙 (W ⊗ Y)) ≫ assocInv Z W Y) ⊗≫
        (trComp₁₂ (braidUnitUIso Z).symm (W ⊗ Y)).hom ▷ assocInv Z W Y ⊗≫
        (braid (unitObj B) Z ⊗ₘ 𝟙 (W ⊗ Y)) ◁ ((tensorIdRight (runit Z) W Y).inv ▷ assocInv Z W Y) ⊗≫
        (braid (unitObj B) Z ⊗ₘ 𝟙 (W ⊗ Y)) ◁ (assocInvNat (runit Z) (𝟙 W) (𝟙 Y)).hom ⊗≫
        (tensorIdRight (braid (unitObj B) Z) W Y).inv ▷ (assocInv (Z ⊗ (unitObj B)) W Y ≫ ((runit Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y)) ⊗≫
        (assocInvNat (braid (unitObj B) Z) (𝟙 W) (𝟙 Y)).hom ▷ ((runit Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ⊗≫
        𝟙 (assocInv ((unitObj B) ⊗ Z) W Y ≫ ((braid (unitObj B) Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ ((runit Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y)) =
      𝟙 ((lunit Z ⊗ₘ 𝟙 (W ⊗ Y)) ≫ assocInv Z W Y) ⊗≫
        (tensorIdRight (lunit Z) W Y).inv ▷ assocInv Z W Y ⊗≫
        (assocInvNat (lunit Z) (𝟙 W) (𝟙 Y)).hom ⊗≫
        assocInv ((unitObj B) ⊗ Z) W Y ◁ (trComp₁₂ (trComp₂₁ (braidUnitUIso Z) W).symm Y).hom ⊗≫
        𝟙 (assocInv ((unitObj B) ⊗ Z) W Y ≫ ((braid (unitObj B) Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ ((runit Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y)) := by
  have e₂ : (trComp₂₁ (braidUnitUIso Z) W).symm = trComp₁₂ (braidUnitUIso Z).symm W := by
    simp only [trComp₂₁, trComp₁₂, Iso.trans_symm, trWhisk_symm_weak]
  rw [e₂]
  -- (PRISM) the 2-naturality of `a•` in its first slot at `u⁻¹`, and of the unit constraint
  have h1 : (tensorFun B).map₂ ((braidUnitUIso Z).symm.hom ×ₘ 𝟙 (𝟙 W ⊗ₘ 𝟙 Y)) ▷ assocInv Z W Y ≫
        (assocInvNat (braid (unitObj B) Z ≫ runit Z) (𝟙 W) (𝟙 Y)).hom =
      (assocInvNat (lunit Z) (𝟙 W) (𝟙 Y)).hom ≫
        assocInv ((unitObj B) ⊗ Z) W Y ◁ (trWhisk (trWhisk (braidUnitUIso Z).symm W) Y).hom :=
    assocInvNat_natural₁ (braidUnitUIso Z).symm.hom (𝟙 W) (𝟙 Y)
  have h2 : (tensorFun B).map₂ ((braidUnitUIso Z).symm.hom ×ₘ 𝟙 (𝟙 W ⊗ₘ 𝟙 Y)) ≫
        (tensorIdRight (braid (unitObj B) Z ≫ runit Z) W Y).hom =
      (tensorIdRight (lunit Z) W Y).hom ≫ (trWhisk (braidUnitUIso Z).symm (W ⊗ Y)).hom :=
    tensorIdRight_natural (braidUnitUIso Z).symm.hom W Y
  have h2' : (tensorIdRight (lunit Z) W Y).inv ≫ (tensorFun B).map₂ ((braidUnitUIso Z).symm.hom ×ₘ 𝟙 (𝟙 W ⊗ₘ 𝟙 Y)) =
      (trWhisk (braidUnitUIso Z).symm (W ⊗ Y)).hom ≫ (tensorIdRight (braid (unitObj B) Z ≫ runit Z) W Y).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact h2
  have hNF : (trWhisk (braidUnitUIso Z).symm (W ⊗ Y)).hom ▷ assocInv Z W Y ≫
        (tensorIdRight (braid (unitObj B) Z ≫ runit Z) W Y).inv ▷ assocInv Z W Y ≫
        (assocInvNat (braid (unitObj B) Z ≫ runit Z) (𝟙 W) (𝟙 Y)).hom =
      (tensorIdRight (lunit Z) W Y).inv ▷ assocInv Z W Y ≫ (assocInvNat (lunit Z) (𝟙 W) (𝟙 Y)).hom ≫
        assocInv ((unitObj B) ⊗ Z) W Y ◁ (trWhisk (trWhisk (braidUnitUIso Z).symm W) Y).hom := by
    rw [← comp_whiskerRight_assoc, ← h2', comp_whiskerRight_assoc, h1]
  -- (COMPOSITION) the first-slot cell of `a•` at `b ≫ R`, and the unit constraint at `b ≫ R`
  have hA := assocInvNat_comp_id_id (Y := W) (Z := Y) (braid (unitObj B) Z) (runit Z)
  have hK := tensorIdRight_comp_tensorRightComp_inv Y W (braid (unitObj B) Z) (runit Z)
  have hL : (trComp₁₂ (trComp₁₂ (braidUnitUIso Z).symm W) Y).hom =
      (trWhisk (trWhisk (braidUnitUIso Z).symm W) Y).hom ≫
        (trWhisk (tensorRightComp (braid (unitObj B) Z) (runit Z) W) Y).inv ≫
        (tensorRightComp (braid (unitObj B) Z ⊗ₘ 𝟙 W) (runit Z ⊗ₘ 𝟙 W) Y).inv := by
    simp only [trComp₁₂, trWhisk_trans_weak, trWhisk_symm_weak, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  have hR : (trComp₁₂ (braidUnitUIso Z).symm (W ⊗ Y)).hom =
      (trWhisk (braidUnitUIso Z).symm (W ⊗ Y)).hom ≫ (tensorRightComp (braid (unitObj B) Z) (runit Z) (W ⊗ Y)).inv := by
    simp only [trComp₁₂, Iso.trans_hom, Iso.symm_hom]
  have hQ : (tensorFun B).map₂ ((tensorRightComp (braid (unitObj B) Z) (runit Z) W).hom ×ₘ 𝟙 (𝟙 Y)) =
      (trWhisk (tensorRightComp (braid (unitObj B) Z) (runit Z) W) Y).hom := rfl
  have hT : assocInv ((unitObj B) ⊗ Z) W Y ◁ ((tensorRightComp (braid (unitObj B) Z ⊗ₘ 𝟙 W) (runit Z ⊗ₘ 𝟙 W) Y).hom ≫
        (tensorFun B).map₂ ((tensorRightComp (braid (unitObj B) Z) (runit Z) W).hom ×ₘ 𝟙 (𝟙 Y))) ≫
      assocInv ((unitObj B) ⊗ Z) W Y ◁ ((trWhisk (tensorRightComp (braid (unitObj B) Z) (runit Z) W) Y).inv ≫
        (tensorRightComp (braid (unitObj B) Z ⊗ₘ 𝟙 W) (runit Z ⊗ₘ 𝟙 W) Y).inv) = 𝟙 _ := by
    rw [← whiskerLeft_comp, Category.assoc, hQ, Iso.hom_inv_id_assoc, Iso.hom_inv_id, whiskerLeft_id]
  -- the prism, the unit constraint of `b` in front of the cells at `R`
  have core : (tensorIdRight (lunit Z) W Y).inv ▷ assocInv Z W Y ≫ (assocInvNat (lunit Z) (𝟙 W) (𝟙 Y)).hom ≫
        assocInv ((unitObj B) ⊗ Z) W Y ◁ (trComp₁₂ (trComp₁₂ (braidUnitUIso Z).symm W) Y).hom =
      (trComp₁₂ (braidUnitUIso Z).symm (W ⊗ Y)).hom ▷ assocInv Z W Y ⊗≫
        ((tensorIdRight (braid (unitObj B) Z) W Y).inv ▷ ((runit Z ⊗ₘ 𝟙 (W ⊗ Y)) ≫ assocInv Z W Y) ≫
          (braid (unitObj B) Z ⊗ₘ (𝟙 W ⊗ₘ 𝟙 Y)) ◁ ((tensorIdRight (runit Z) W Y).inv ▷ assocInv Z W Y ≫
            (assocInvNat (runit Z) (𝟙 W) (𝟙 Y)).hom)) ⊗≫
        (assocInvNat (braid (unitObj B) Z) (𝟙 W) (𝟙 Y)).hom ▷ ((runit Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ⊗≫ 𝟙 _ := by
    rw [hL, hR, whiskerLeft_comp (assocInv ((unitObj B) ⊗ Z) W Y), ← reassoc_of% hNF, hA]
    simp only [Category.assoc]
    rw [← comp_whiskerRight_assoc (tensorIdRight (braid (unitObj B) Z ≫ runit Z) W Y).inv, hK, hT, Category.comp_id]
    bicategory
  symm
  calc _ = 𝟙 _ ⊗≫ ((tensorIdRight (lunit Z) W Y).inv ▷ assocInv Z W Y ≫ (assocInvNat (lunit Z) (𝟙 W) (𝟙 Y)).hom ≫
            assocInv ((unitObj B) ⊗ Z) W Y ◁ (trComp₁₂ (trComp₁₂ (braidUnitUIso Z).symm W) Y).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (trComp₁₂ (braidUnitUIso Z).symm (W ⊗ Y)).hom ▷ assocInv Z W Y ⊗≫
          ((tensorIdRight (braid (unitObj B) Z) W Y).inv ▷ ((runit Z ⊗ₘ 𝟙 (W ⊗ Y)) ≫ assocInv Z W Y) ≫
            (braid (unitObj B) Z ⊗ₘ (𝟙 W ⊗ₘ 𝟙 Y)) ◁ ((tensorIdRight (runit Z) W Y).inv ▷ assocInv Z W Y ≫
              (assocInvNat (runit Z) (𝟙 W) (𝟙 Y)).hom)) ⊗≫
          (assocInvNat (braid (unitObj B) Z) (𝟙 W) (𝟙 Y)).hom ▷ ((runit Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ⊗≫ 𝟙 _ := by
        rw [core]; bicategory
    _ = 𝟙 _ ⊗≫ (trComp₁₂ (braidUnitUIso Z).symm (W ⊗ Y)).hom ▷ assocInv Z W Y ⊗≫
          ((braid (unitObj B) Z ⊗ₘ 𝟙 (W ⊗ Y)) ◁ ((tensorIdRight (runit Z) W Y).inv ▷ assocInv Z W Y ≫
              (assocInvNat (runit Z) (𝟙 W) (𝟙 Y)).hom) ≫
            (tensorIdRight (braid (unitObj B) Z) W Y).inv ▷ (assocInv (Z ⊗ (unitObj B)) W Y ≫ ((runit Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y))) ⊗≫
          (assocInvNat (braid (unitObj B) Z) (𝟙 W) (𝟙 Y)).hom ▷ ((runit Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- **Rule `pr3`**: a at (U_Z, u_W⁻¹, U_Y). -/
theorem unitTensorCore_pr3 (Y Z W : B) :
    𝟙 (((𝟙 Z ⊗ₘ lunit W) ⊗ₘ 𝟙 Y) ≫ assoc Z W Y) ⊗≫
        (assocNat (𝟙 Z) (lunit W) (𝟙 Y)).hom ⊗≫
        assoc Z ((unitObj B) ⊗ W) Y ◁ (tlComp₁₂ Z (trComp₁₂ (braidUnitUIso W).symm Y)).hom ⊗≫
        (assocNat (𝟙 Z) (braid (unitObj B) W) (𝟙 Y)).inv ▷ (𝟙 Z ⊗ₘ (runit W ⊗ₘ 𝟙 Y)) ⊗≫
        𝟙 (((𝟙 Z ⊗ₘ braid (unitObj B) W) ⊗ₘ 𝟙 Y) ≫ assoc Z (W ⊗ (unitObj B)) Y ≫ (𝟙 Z ⊗ₘ (runit W ⊗ₘ 𝟙 Y))) =
      𝟙 (((𝟙 Z ⊗ₘ lunit W) ⊗ₘ 𝟙 Y) ≫ assoc Z W Y) ⊗≫
        (trComp₁₂ (tlComp₂₁ Z (braidUnitUIso W)).symm Y).hom ▷ assoc Z W Y ⊗≫
        ((𝟙 Z ⊗ₘ braid (unitObj B) W) ⊗ₘ 𝟙 Y) ◁ (assocNat (𝟙 Z) (runit W) (𝟙 Y)).hom ⊗≫
        𝟙 (((𝟙 Z ⊗ₘ braid (unitObj B) W) ⊗ₘ 𝟙 Y) ≫ assoc Z (W ⊗ (unitObj B)) Y ≫ (𝟙 Z ⊗ₘ (runit W ⊗ₘ 𝟙 Y))) := by
  have e₁ : (tlComp₂₁ Z (braidUnitUIso W)).symm = tlComp₁₂ Z (braidUnitUIso W).symm := by
    simp only [tlComp₂₁, tlComp₁₂, Iso.trans_symm, tlWhisk_symm]
  rw [e₁]
  -- (PRISM) the 2-naturality of `a` at `(1, u⁻¹, 1)`
  have hN : (trWhisk (tlWhisk Z (braidUnitUIso W).symm) Y).hom ▷ assoc Z W Y ≫
        (assocNat (𝟙 Z) (braid (unitObj B) W ≫ runit W) (𝟙 Y)).hom =
      (assocNat (𝟙 Z) (lunit W) (𝟙 Y)).hom ≫
        assoc Z ((unitObj B) ⊗ W) Y ◁ (tlWhisk Z (trWhisk (braidUnitUIso W).symm Y)).hom :=
    assocNat_natural (𝟙 (𝟙 Z)) (braidUnitUIso W).symm.hom (𝟙 (𝟙 Y))
  -- (COMPOSITION) the cell of `a` at `b ≫ R` between the tensorators
  have hC := assocNat_id_comp_id_hom (X := Z) (Z := Y) (braid (unitObj B) W) (runit W)
  -- the two split cells, written with the tensorators
  have hL : (tlComp₁₂ Z (trComp₁₂ (braidUnitUIso W).symm Y)).hom =
      (tlWhisk Z (trWhisk (braidUnitUIso W).symm Y)).hom ≫
        (tlWhisk Z (tensorRightComp (braid (unitObj B) W) (runit W) Y)).inv ≫
        (tensorLeftComp Z (braid (unitObj B) W ⊗ₘ 𝟙 Y) (runit W ⊗ₘ 𝟙 Y)).inv := by
    simp only [trComp₁₂, tlComp₁₂, tlWhisk_trans, tlWhisk_symm, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  have hR : (trComp₁₂ (tlComp₁₂ Z (braidUnitUIso W).symm) Y).hom =
      (trWhisk (tlWhisk Z (braidUnitUIso W).symm) Y).hom ≫
        (trWhisk (tensorLeftComp Z (braid (unitObj B) W) (runit W)) Y).inv ≫
        (tensorRightComp (𝟙 Z ⊗ₘ braid (unitObj B) W) (𝟙 Z ⊗ₘ runit W) Y).inv := by
    simp only [trComp₁₂, tlComp₁₂, trWhisk_trans_weak, trWhisk_symm_weak, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  -- the tensorators behind meet their inverses
  have hQ : (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (tensorRightComp (braid (unitObj B) W) (runit W) Y).hom) =
      (tlWhisk Z (tensorRightComp (braid (unitObj B) W) (runit W) Y)).hom := rfl
  have hT : assoc Z ((unitObj B) ⊗ W) Y ◁ ((tensorLeftComp Z (braid (unitObj B) W ⊗ₘ 𝟙 Y) (runit W ⊗ₘ 𝟙 Y)).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (tensorRightComp (braid (unitObj B) W) (runit W) Y).hom)) ≫
      assoc Z ((unitObj B) ⊗ W) Y ◁ ((tlWhisk Z (tensorRightComp (braid (unitObj B) W) (runit W) Y)).inv ≫
        (tensorLeftComp Z (braid (unitObj B) W ⊗ₘ 𝟙 Y) (runit W ⊗ₘ 𝟙 Y)).inv) = 𝟙 _ := by
    rw [← whiskerLeft_comp, Category.assoc, hQ, Iso.hom_inv_id_assoc, Iso.hom_inv_id, whiskerLeft_id]
  have hM : (tensorFun B).map₂ ((tensorLeftComp Z (braid (unitObj B) W) (runit W)).inv ×ₘ 𝟙 (𝟙 Y)) =
      (trWhisk (tensorLeftComp Z (braid (unitObj B) W) (runit W)) Y).inv := rfl
  -- the prism with every cell in its `hom` direction
  have core : (assocNat (𝟙 Z) (lunit W) (𝟙 Y)).hom ≫
        assoc Z ((unitObj B) ⊗ W) Y ◁ (tlComp₁₂ Z (trComp₁₂ (braidUnitUIso W).symm Y)).hom =
      (trComp₁₂ (tlComp₁₂ Z (braidUnitUIso W).symm) Y).hom ▷ assoc Z W Y ⊗≫
        ((𝟙 Z ⊗ₘ braid (unitObj B) W) ⊗ₘ 𝟙 Y) ◁ (assocNat (𝟙 Z) (runit W) (𝟙 Y)).hom ⊗≫
        (assocNat (𝟙 Z) (braid (unitObj B) W) (𝟙 Y)).hom ▷ (𝟙 Z ⊗ₘ (runit W ⊗ₘ 𝟙 Y)) ⊗≫ 𝟙 _ := by
    rw [hL, hR, whiskerLeft_comp, ← reassoc_of% hN, hC]
    simp only [Category.assoc]
    rw [hT, Category.comp_id, hM]
    bicategory
  calc _ = 𝟙 _ ⊗≫ ((assocNat (𝟙 Z) (lunit W) (𝟙 Y)).hom ≫
            assoc Z ((unitObj B) ⊗ W) Y ◁ (tlComp₁₂ Z (trComp₁₂ (braidUnitUIso W).symm Y)).hom) ⊗≫
          (assocNat (𝟙 Z) (braid (unitObj B) W) (𝟙 Y)).inv ▷ (𝟙 Z ⊗ₘ (runit W ⊗ₘ 𝟙 Y)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (trComp₁₂ (tlComp₁₂ Z (braidUnitUIso W).symm) Y).hom ▷ assoc Z W Y ⊗≫
          ((𝟙 Z ⊗ₘ braid (unitObj B) W) ⊗ₘ 𝟙 Y) ◁ (assocNat (𝟙 Z) (runit W) (𝟙 Y)).hom ⊗≫
          ((assocNat (𝟙 Z) (braid (unitObj B) W) (𝟙 Y)).hom ≫ (assocNat (𝟙 Z) (braid (unitObj B) W) (𝟙 Y)).inv) ▷
            (𝟙 Z ⊗ₘ (runit W ⊗ₘ 𝟙 Y)) ⊗≫ 𝟙 _ := by
        rw [core]; bicategory
    _ = _ := by
        rw [Iso.hom_inv_id]; bicategory

end Cattrace.BraidedMonoidalBicategory
