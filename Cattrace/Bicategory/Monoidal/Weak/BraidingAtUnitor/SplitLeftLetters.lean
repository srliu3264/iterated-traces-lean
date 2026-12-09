import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorLunit
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemateMirror
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportR1
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportR2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportHexS
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f1a

/-!
# The bridge of the weak unit leaves, region (BS-3b): the split chain of lunitFirst under `U_X ⊗ −`, letter by letter

Part module of the family of the weak unit leaves (owner of the bridge: G3 hand KT; this module: G3 hand BN, 2026-12-02; statement and
definition typed by KT, `lean/.sandbox/G3/unit_leaves_KT/scratch/P1Regions.lean` f83b6a10, region T2 of its `FOR TT:`). Nodes
`lem_braiding_naturality_unitor_bridge_weak`, `lem_braiding_naturality_lunit_first_weak`. The LEFT TWIN of hand TT's
`Weak/BraidingAtUnitor/SplitRightLetters` (region (BS-3a)), in the same form.

`braidNatLunitFirstSplitSlotW X Z W` is the split chain `braidNatLunitFirstSplitW Z W` of the leaf lunitFirst
(`Weak/BraidingAtUnitorLunit`) with every letter and every cell under `U_X ⊗ −`: one named cell per step (`tlComp₁₂ X …`,
`tlComp₂₂ X …`), and the hexagon `hexSVar₁ I Z W` opened into `hexS I Z W` under the tensor (`tensorLeftIso₃₃`) between the tensored
unit and counit of `a` — the form in which the bridge meets the faces of the solved `shuffle_3_1`.
`whiskerNatLeft_braidNatLunitFirstSplitW`: `whiskerNatLeft (𝟙 X) (braidNatLunitFirstSplitW Z W)`, the cell that the bridge carries,
IS that slot chain.

**Proof.** `whiskerNatLeft (𝟙 X) n` is `tlWhisk X n` between two tensorators (landed `whiskerNatLeft_id_eq_tlWhisk`). The chain `n` is
written with its associators explicit, the last re-association as the structural isomorphism of six letters; `tlWhisk X ·` is pushed
through the composite, the whiskerings and the associator (landed `tlWhisk_trans`, `tlWhisk_whiskerLeftIso_weak`,
`tlWhisk_whiskerRightIso_weak`, `tlWhisk_associator_weak`, `tlWhisk_symm`), through the re-association (landed
`tlWhisk_assoc₆_last`) and through the hexagon (landed `tlWhisk_hexSVar₁`, whose letterwise form is `hexS` under the tensor between
`whiskerLeftEquivUnit X (assocCounit …).symm` and `whiskerLeftEquivCounit X (assocUnit …).symm`: the landed
`whiskerRightEquivUnit_symm_eq_mirror`, `whiskerLeftEquivCounit_symm_eq` turn these into the inverses of the tensored counit and
unit). The tensorators between consecutive steps cancel; what is left is the slot chain up to coherence.

**The class.** The definition is typed under `BraidedMonoidalBicategoryHexStructWeak` (as the split chain); the theorem binds
`BraidedMonoidalBicategoryWeak`, the class of the landed `tlWhisk_hexSVar₁` that it cites (the bridge binds the same class) — as in
the right twin.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

section Slot

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- `braidNatLunitFirstSplitW Z W` under `U_X ⊗ −`, letter by letter: `U_X ⊗ λ_{Z,W}`, `U_X ⊗ L_{b_{Z,W}}⁻¹`, `U_X ⊗ λ•_{W,Z}⁻¹`, `U_X ⊗ (u_W⁻¹ ⊗ U_Z)`,
`U_X ⊗ μ_{W,Z}`, `(U_X ⊗ S_{I,Z,W})⁻¹`, `U_X ⊗ η_a⁻¹` at `(I,Z,W)`, `U_X ⊗ ε_a` at `(W,I,Z)`. -/
def braidNatLunitFirstSplitSlotW (X Z W : B) :
    (𝟙 X ⊗ₘ (lunit Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ braid Z W) ≅ (𝟙 X ⊗ₘ braid (unitObj B ⊗ Z) W) ≫ (𝟙 X ⊗ₘ (𝟙 W ⊗ₘ lunit Z)) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tlComp₁₂ X (leftTwoUnitor Z W)) (𝟙 X ⊗ₘ braid Z W) ≪⊗≫
    whiskerLeftIso (𝟙 X ⊗ₘ assoc (unitObj B) Z W) (tlComp₂₂ X (lunitNat (braid Z W)).symm) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc (unitObj B) Z W) ≫ (𝟙 X ⊗ₘ (𝟙 (unitObj B) ⊗ₘ braid Z W)))
      (tlComp₁₂ X (leftTwoUnitorAssocInv W Z).symm) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc (unitObj B) Z W) ≫ (𝟙 X ⊗ₘ (𝟙 (unitObj B) ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv (unitObj B) W Z))
      (tlComp₁₂ X (trComp₁₂ (braidUnitUIso W).symm Z)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc (unitObj B) Z W) ≫ (𝟙 X ⊗ₘ (𝟙 (unitObj B) ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv (unitObj B) W Z) ≫
        (𝟙 X ⊗ₘ (braid (unitObj B) W ⊗ₘ 𝟙 Z)))
      (tlComp₁₂ X (middleTwoUnitor W Z)) ≪⊗≫
    whiskerLeftIso (𝟙 X ⊗ₘ assoc (unitObj B) Z W)
      (whiskerRightIso (tensorLeftIso₃₃ X (hexS (unitObj B) Z W)).symm
        ((𝟙 X ⊗ₘ assoc W (unitObj B) Z) ≫ (𝟙 X ⊗ₘ (𝟙 W ⊗ₘ lunit Z)))) ≪⊗≫
    whiskerRightIso (whiskerLeftEquivUnit X (assocUnit (unitObj B) Z W)).symm
      ((𝟙 X ⊗ₘ braid (unitObj B ⊗ Z) W) ≫ (𝟙 X ⊗ₘ assocInv W (unitObj B) Z) ≫ (𝟙 X ⊗ₘ assoc W (unitObj B) Z) ≫
        (𝟙 X ⊗ₘ (𝟙 W ⊗ₘ lunit Z))) ≪⊗≫
    whiskerLeftIso (𝟙 X ⊗ₘ braid (unitObj B ⊗ Z) W)
      (whiskerRightIso (whiskerLeftEquivCounit X (assocCounit W (unitObj B) Z)) (𝟙 X ⊗ₘ (𝟙 W ⊗ₘ lunit Z))) ≪⊗≫
    Iso.refl _

end Slot

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

set_option maxHeartbeats 1600000 in
/-- (BS-3b) The split chain of lunitFirst under `U_X ⊗ −` is its slot chain. -/
theorem whiskerNatLeft_braidNatLunitFirstSplitW (X Z W : B) :
    whiskerNatLeft (𝟙 X) (braidNatLunitFirstSplitW Z W) = braidNatLunitFirstSplitSlotW X Z W := by
  have hθ : braidNatLunitFirstSplitW Z W =
      whiskerRightIso (leftTwoUnitor Z W) (braid Z W) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (assoc (unitObj B) Z W)
          ((lunitNat (braid Z W)).symm ≪≫
            whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ braid Z W)
              ((leftTwoUnitorAssocInv W Z).symm ≪≫
                whiskerLeftIso (assocInv (unitObj B) W Z)
                  (trComp₁₂ (braidUnitUIso W).symm Z ≪≫
                    whiskerLeftIso (braid (unitObj B) W ⊗ₘ 𝟙 Z) (middleTwoUnitor W Z)))) ≪≫
        (⊗𝟙 : assoc (unitObj B) Z W ≫ (𝟙 (unitObj B) ⊗ₘ braid Z W) ≫ assocInv (unitObj B) W Z ≫
            (braid (unitObj B) W ⊗ₘ 𝟙 Z) ≫ assoc W (unitObj B) Z ≫ (𝟙 W ⊗ₘ lunit Z) ≅
          (assoc (unitObj B) Z W ≫ (𝟙 (unitObj B) ⊗ₘ braid Z W) ≫ assocInv (unitObj B) W Z ≫
            (braid (unitObj B) W ⊗ₘ 𝟙 Z) ≫ assoc W (unitObj B) Z) ≫ (𝟙 W ⊗ₘ lunit Z)) ≪≫
        whiskerRightIso (hexSVar₁ (unitObj B) Z W).symm (𝟙 W ⊗ₘ lunit Z) := by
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
  rw [whiskerNatLeft_id_eq_tlWhisk, hθ]
  simp only [tlWhisk_trans, tlWhisk_whiskerLeftIso_weak, tlWhisk_whiskerRightIso_weak, tlWhisk_symm, tlWhisk_associator_weak]
  rw [tlWhisk_assoc₆_last, tlWhisk_hexSVar₁ W Z (unitObj B) X]
  unfold braidNatLunitFirstSplitSlotW
  rw [whiskerRightEquivUnit_symm_eq_mirror (assocCounit W (unitObj B) Z) X, whiskerLeftEquivCounit_symm_eq X (assocUnit (unitObj B) Z W)]
  ext
  simp only [tlComp₁₂, tlComp₂₂, varSrcLast, varSrcFirst, tensorLeftComp₆, tensorLeftComp₃, bicategoricalIsoComp, Iso.trans_hom,
    Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id,
    Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight_assoc, c2, c3]
  bicategory

end Cattrace.BraidedMonoidalBicategory
