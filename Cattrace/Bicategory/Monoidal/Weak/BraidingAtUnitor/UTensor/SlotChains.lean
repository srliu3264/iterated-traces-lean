import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorLunit
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportR1
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportR2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportHexS
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f1a
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# The unit cell of the braiding at a tensor, weak (Ξ₂): the two slot chains of the probe's typed rules

Part module of the family of the weak unit leaves, probe (P2) of `lem_braiding_unit_u_tensor_weak` (owner of the probe and of the
statements: G3 hand GR, typed rules file `lean/.sandbox/G3/xi2_faces_GR/scratch/CoreRules.lean` 158d4e8a; this module: G3 hand UE3,
2026-12-02). The two statements are GR's, letter for letter.

* `unitTensorCore_exp_zsplit`: the split chain `braidNatLunitFirstSplitW Y Z` of the leaf (Ξ₄) at `(Y, Z)` under `− ⊗ U_W`, letter by
  letter — the right twin of BN's landed `whiskerNatLeft_braidNatLunitFirstSplitW` (`…/SplitLeftLetters`), by the recipe of TT's landed
  `whiskerNatRight_braidNatRunitSplitW` (`…/SplitRightLetters`).
* `unitTensorCore_exp_vsplit`: the inverse of G4's split `braidUnitUSplitW Z W` of (Ξ₂) under `− ⊗ U_Y`, letter by letter, the hexagon
  `hexRVar₁ I Z W` opened into `hexR I Z W` under the tensor between the tensored counit and unit of `a`.

**Proof (both).** The cell is the transport `trWhisk · V` of the chain between tensorators (landed `whiskerNatRight_id_eq_trWhisk` for
the first; the definition of `trComp₁₂` for the second). The chain is written with its associators explicit, the last re-association
as the structural isomorphism of six letters; `trWhisk · V` is pushed through the composite, the whiskerings and the associators
(landed `trWhisk_trans_weak`, `trWhisk_whiskerLeftIso_weak`, `trWhisk_whiskerRightIso_weak`, `trWhisk_associator_weak`,
`trWhisk_symm_weak`), through the re-association (landed `trWhisk_assoc₆_last`) and through the hexagon (landed `trWhisk_hexSVar₁`,
with `whiskerRightEquivUnit_symm_eq`, `whiskerRightEquivCounit_symm_eq`; landed `trWhisk_hexRVar₁`). The tensorators between
consecutive steps cancel; what is left is the typed chain up to coherence. No datum; no axiom of the braiding beyond the definitions
of `hexSVar₁`, `hexRVar₁`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- **Expansion `zsplit`**: the split chain of the leaf at `(Y,Z)` under `− ⊗ U_W`, letter by letter (the right twin of `whiskerNatLeft_braidNatLunitFirstSplitW`). -/
theorem unitTensorCore_exp_zsplit (Y Z W : B) :
    (whiskerNatRight (braidNatLunitFirstSplitW Y Z) (𝟙 W)).hom =
      𝟙 (((lunit Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (braid Y Z ⊗ₘ 𝟙 W)) ⊗≫
            (trComp₁₂ (leftTwoUnitor Y Z) W).hom ▷ (braid Y Z ⊗ₘ 𝟙 W) ⊗≫
            (assoc (unitObj B) Y Z ⊗ₘ 𝟙 W) ◁ (trComp₂₂ (lunitNat (braid Y Z)).symm W).hom ⊗≫
            ((assoc (unitObj B) Y Z ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W)) ◁ (trComp₁₂ (leftTwoUnitorAssocInv Z Y).symm W).hom ⊗≫
            ((assoc (unitObj B) Y Z ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ≫ (assocInv (unitObj B) Z Y ⊗ₘ 𝟙 W)) ◁ (trComp₁₂ (trComp₁₂ (braidUnitUIso Z).symm Y) W).hom ⊗≫
            ((assoc (unitObj B) Y Z ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ≫ (assocInv (unitObj B) Z Y ⊗ₘ 𝟙 W) ≫ ((braid (unitObj B) Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)) ◁ (trComp₁₂ (middleTwoUnitor Z Y) W).hom ⊗≫
            (assoc (unitObj B) Y Z ⊗ₘ 𝟙 W) ◁ ((tensorRightIso₃₃ (hexS (unitObj B) Y Z) W).inv ▷ ((assoc Z (unitObj B) Y ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ lunit Y) ⊗ₘ 𝟙 W))) ⊗≫
            (whiskerRightEquivUnit (assocUnit (unitObj B) Y Z) W).inv ▷ ((braid ((unitObj B) ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ (assocInv Z (unitObj B) Y ⊗ₘ 𝟙 W) ≫ (assoc Z (unitObj B) Y ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ lunit Y) ⊗ₘ 𝟙 W)) ⊗≫
            (braid ((unitObj B) ⊗ Y) Z ⊗ₘ 𝟙 W) ◁ ((whiskerRightEquivCounit (assocCounit Z (unitObj B) Y) W).hom ▷ ((𝟙 Z ⊗ₘ lunit Y) ⊗ₘ 𝟙 W)) ⊗≫
            𝟙 ((braid ((unitObj B) ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ lunit Y) ⊗ₘ 𝟙 W)) := by
  have hθ : braidNatLunitFirstSplitW Y Z =
      whiskerRightIso (leftTwoUnitor Y Z) (braid Y Z) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (assoc (unitObj B) Y Z)
          ((lunitNat (braid Y Z)).symm ≪≫
            whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ braid Y Z)
              ((leftTwoUnitorAssocInv Z Y).symm ≪≫
                whiskerLeftIso (assocInv (unitObj B) Z Y)
                  (trComp₁₂ (braidUnitUIso Z).symm Y ≪≫
                    whiskerLeftIso (braid (unitObj B) Z ⊗ₘ 𝟙 Y) (middleTwoUnitor Z Y)))) ≪≫
        (⊗𝟙 : assoc (unitObj B) Y Z ≫ (𝟙 (unitObj B) ⊗ₘ braid Y Z) ≫ assocInv (unitObj B) Z Y ≫
            (braid (unitObj B) Z ⊗ₘ 𝟙 Y) ≫ assoc Z (unitObj B) Y ≫ (𝟙 Z ⊗ₘ lunit Y) ≅
          (assoc (unitObj B) Y Z ≫ (𝟙 (unitObj B) ⊗ₘ braid Y Z) ≫ assocInv (unitObj B) Z Y ≫
            (braid (unitObj B) Z ⊗ₘ 𝟙 Y) ≫ assoc Z (unitObj B) Y) ≫ (𝟙 Z ⊗ₘ lunit Y)) ≪≫
        whiskerRightIso (hexSVar₁ (unitObj B) Y Z).symm (𝟙 Z ⊗ₘ lunit Y) := by
    unfold braidNatLunitFirstSplitW
    ext
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  -- cancellation of a tensorator pair under two and three whiskerings
  have c2 : ∀ {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) {x y : c ⟶ d} (η : x ≅ y) {z : a ⟶ d} (h : f ≫ g ≫ x ⟶ z),
      f ◁ g ◁ η.hom ≫ f ◁ g ◁ η.inv ≫ h = h := by
    intro a b c d f g x y η z h
    rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, whiskerLeft_id, Category.id_comp]
  have c3 : ∀ {a b c d e : B} (f : a ⟶ b) (g : b ⟶ c) (k : c ⟶ d) {x y : d ⟶ e} (η : x ≅ y) {z : a ⟶ e}
      (h : f ≫ g ≫ k ≫ x ⟶ z), f ◁ g ◁ k ◁ η.hom ≫ f ◁ g ◁ k ◁ η.inv ≫ h = h := by
    intro a b c d e f g k x y η z h
    rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, whiskerLeft_id,
      whiskerLeft_id, Category.id_comp]
  rw [whiskerNatRight_id_eq_trWhisk, hθ]
  simp only [trWhisk_trans_weak, trWhisk_whiskerLeftIso_weak, trWhisk_whiskerRightIso_weak, trWhisk_symm_weak, trWhisk_associator_weak]
  rw [trWhisk_assoc₆_last, trWhisk_hexSVar₁ W Z Y (unitObj B)]
  rw [whiskerRightEquivUnit_symm_eq (assocCounit Z (unitObj B) Y) W, whiskerRightEquivCounit_symm_eq (assocUnit (unitObj B) Y Z) W]
  simp only [trComp₁₂, trComp₂₂, varSrcLast, varSrcFirst, tensorRightComp₆, tensorRightComp₃, bicategoricalIsoComp, Iso.trans_hom,
    Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id,
    Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight_assoc, c2, c3]
  bicategory

/-- **Expansion `vsplit`**: `v⁻¹ ⊗ U_Y` at G4's split `v = braidUnitUSplitW Z W`, letter by letter; the hexagon as `R̂(I,Z,W) ⊗ U_Y` between the tensored counit and unit. -/
theorem unitTensorCore_exp_vsplit (Y Z W : B) :
    (trComp₁₂ (braidUnitUSplitW Z W).symm Y).hom =
      𝟙 ((lunit (Z ⊗ W) ⊗ₘ 𝟙 Y)) ⊗≫
            (trComp₁₂ (leftTwoUnitorAssocInv Z W).symm Y).hom ⊗≫
            (assocInv (unitObj B) Z W ⊗ₘ 𝟙 Y) ◁ (trComp₁₂ (trComp₂₁ (braidUnitUIso Z) W).symm Y).hom ⊗≫
            ((assocInv (unitObj B) Z W ⊗ₘ 𝟙 Y) ≫ ((braid (unitObj B) Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y)) ◁ (trComp₁₂ (middleTwoUnitor Z W) Y).hom ⊗≫
            ((assocInv (unitObj B) Z W ⊗ₘ 𝟙 Y) ≫ ((braid (unitObj B) Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc Z (unitObj B) W ⊗ₘ 𝟙 Y)) ◁ (trComp₁₂ (tlComp₂₁ Z (braidUnitUIso W)).symm Y).hom ⊗≫
            ((assocInv (unitObj B) Z W ⊗ₘ 𝟙 Y) ≫ ((braid (unitObj B) Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc Z (unitObj B) W ⊗ₘ 𝟙 Y) ≫ ((𝟙 Z ⊗ₘ braid (unitObj B) W) ⊗ₘ 𝟙 Y)) ◁ (trComp₁₂ (rightTwoUnitorAssocInv Z W).symm Y).hom ⊗≫
            (assocInv (unitObj B) Z W ⊗ₘ 𝟙 Y) ◁ ((tensorRightIso₃₃ (hexR (unitObj B) Z W) Y).inv ▷ ((assocInv Z W (unitObj B) ⊗ₘ 𝟙 Y) ≫ (runit (Z ⊗ W) ⊗ₘ 𝟙 Y))) ⊗≫
            (whiskerRightEquivCounit (assocCounit (unitObj B) Z W) Y).hom ▷ ((braid (unitObj B) (Z ⊗ W) ⊗ₘ 𝟙 Y) ≫ (assoc Z W (unitObj B) ⊗ₘ 𝟙 Y) ≫ (assocInv Z W (unitObj B) ⊗ₘ 𝟙 Y) ≫ (runit (Z ⊗ W) ⊗ₘ 𝟙 Y)) ⊗≫
            (braid (unitObj B) (Z ⊗ W) ⊗ₘ 𝟙 Y) ◁ ((whiskerRightEquivUnit (assocUnit Z W (unitObj B)) Y).inv ▷ (runit (Z ⊗ W) ⊗ₘ 𝟙 Y)) ⊗≫
            𝟙 ((braid (unitObj B) (Z ⊗ W) ⊗ₘ 𝟙 Y) ≫ (runit (Z ⊗ W) ⊗ₘ 𝟙 Y)) := by
  have hθ : (braidUnitUSplitW Z W).symm =
      (leftTwoUnitorAssocInv Z W).symm ≪≫
        whiskerLeftIso (assocInv (unitObj B) Z W)
          ((trComp₂₁ (braidUnitUIso Z) W).symm ≪≫
            whiskerLeftIso (braid (unitObj B) Z ⊗ₘ 𝟙 W)
              (middleTwoUnitor Z W ≪≫
                whiskerLeftIso (assoc Z (unitObj B) W)
                  ((tlComp₂₁ Z (braidUnitUIso W)).symm ≪≫
                    whiskerLeftIso (𝟙 Z ⊗ₘ braid (unitObj B) W) (rightTwoUnitorAssocInv Z W).symm))) ≪≫
        (⊗𝟙 : assocInv (unitObj B) Z W ≫ (braid (unitObj B) Z ⊗ₘ 𝟙 W) ≫ assoc Z (unitObj B) W ≫
            (𝟙 Z ⊗ₘ braid (unitObj B) W) ≫ assocInv Z W (unitObj B) ≫ runit (Z ⊗ W) ≅
          (assocInv (unitObj B) Z W ≫ (braid (unitObj B) Z ⊗ₘ 𝟙 W) ≫ assoc Z (unitObj B) W ≫
            (𝟙 Z ⊗ₘ braid (unitObj B) W) ≫ assocInv Z W (unitObj B)) ≫ runit (Z ⊗ W)) ≪≫
        whiskerRightIso (hexRVar₁ (unitObj B) Z W).symm (runit (Z ⊗ W)) := by
    unfold braidUnitUSplitW
    rw [show varTgtFirst (assocCounit (unitObj B) Z W) (leftTwoUnitor Z W) = leftTwoUnitorAssocInv Z W from rfl]
    ext
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
      whiskerLeftIso_inv, whiskerRightIso_inv]
    bicategory
  -- cancellation of a tensorator pair under two and three whiskerings
  have c2 : ∀ {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) {x y : c ⟶ d} (η : x ≅ y) {z : a ⟶ d} (h : f ≫ g ≫ x ⟶ z),
      f ◁ g ◁ η.hom ≫ f ◁ g ◁ η.inv ≫ h = h := by
    intro a b c d f g x y η z h
    rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, whiskerLeft_id, Category.id_comp]
  have c3 : ∀ {a b c d e : B} (f : a ⟶ b) (g : b ⟶ c) (k : c ⟶ d) {x y : d ⟶ e} (η : x ≅ y) {z : a ⟶ e}
      (h : f ≫ g ≫ k ≫ x ⟶ z), f ◁ g ◁ k ◁ η.hom ≫ f ◁ g ◁ k ◁ η.inv ≫ h = h := by
    intro a b c d e f g k x y η z h
    rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, whiskerLeft_id,
      whiskerLeft_id, Category.id_comp]
  rw [show trComp₁₂ (braidUnitUSplitW Z W).symm Y =
      trWhisk (braidUnitUSplitW Z W).symm Y ≪≫
        (tensorRightComp (braid (unitObj B) (Z ⊗ W)) (runit (Z ⊗ W)) Y).symm from rfl, hθ]
  simp only [trWhisk_trans_weak, trWhisk_whiskerLeftIso_weak, trWhisk_whiskerRightIso_weak, trWhisk_symm_weak]
  rw [trWhisk_assoc₆_last, trWhisk_hexRVar₁ (unitObj B) Z W Y]
  simp only [trComp₁₂, varSrcLast, varSrcFirst, tensorRightComp₆, tensorRightComp₃, bicategoricalIsoComp, Iso.trans_hom,
    Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id,
    Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight_assoc, c2, c3]
  bicategory

end Cattrace.BraidedMonoidalBicategory
