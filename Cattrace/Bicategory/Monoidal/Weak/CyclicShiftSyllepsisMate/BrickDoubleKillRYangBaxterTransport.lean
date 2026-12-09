import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickDoubleKillRYangBaxter
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f1a
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportR4
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate

/-!
# BRK-KK₂ᵐ transported along `V ⊗ −`, right strand

Brick for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02; CS's fit of 2026-12-02 for the
right-strand twins: at the lower argument lists, beside the lower brick). The right-strand twin of LA's `BrickDoubleKillYangBaxterTransport` (md5 4e0bb4c0): `braid_double_killR_through_yangBaxter_eq_tensorLeft X Y Z V`: the brick with every letter whiskered by `V` on the left and every cell
transported letter by letter (LA's transport functor `fstL` of BrickTransportR4; the lower proof uses `fstR`, the two kits exchange). One
bridging line, as in BrickKillRYangBaxterTransport: the transported unit cells are identified with the statement's by
`whiskerLeftEquivCounit_symm_eq` (ThreeBlockCells/FullMateDemate).
Every declaration is the letterwise mirror (hand BB's generic mirror `gm.py`, run from `BB3/s3/`: objects reversed, `assoc ↔ assocInv`, `assocNat ↔ assocInvNat`, `hexR ↔ hexS` with their variations, `pentagonator ↔ pentRev`, `pentVar₁/₂ X Y Z W ↦ pentVar₁/₂Mirror W Z Y X`, `tensorIdLeft ↔ tensorIdRight`, `tensorLeftIso… X e ↔ tensorRightIso… eᵐ X`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `braidNat f g ↦ braidNat gᵐ fᵐ`, `braidInterchange X Y Z W ↦ (braidInterchange W Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`)
of the lower declaration of the same place, statement and proof, at the same argument list (`braid_double_kill… ↦ braid_double_killR…`, `…_tensorRight ↦ …_tensorLeft`; the two bricks inside are BRK-Kᵐ and BRK-K′ᵐ (BrickKillRYangBaxter, BrickKillRYangBaxterSecond)).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- The letterwise mirror of `braid_double_kill_through_yangBaxter_eq_tensorRight` (BrickDoubleKillYangBaxterTransport), at the same arguments. -/
theorem braid_double_killR_through_yangBaxter_eq_tensorLeft (X Y Z V : B) :
    (Iso.refl _ ≪⊗≫ whiskerLeftIso ((𝟙 V ⊗ₘ assoc Z Y X) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ≫ (𝟙 V ⊗ₘ assocInv Z X Y) ≫ (𝟙 V ⊗ₘ (braid Z X ⊗ₘ 𝟙 Y))) (tensorLeftIso₆₆ V (breenFramedIsoMirrorR X Z Y).symm) ≪⊗≫
      whiskerRightIso (tensorLeftIso₆₆ V (breenFramedIsoMirrorR Z Y X)) ((𝟙 V ⊗ₘ assocInv X Y Z) ≫ (𝟙 V ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 V ⊗ₘ assoc Y X Z) ≫ (𝟙 V ⊗ₘ (𝟙 Y ⊗ₘ braid X Z))) ≪⊗≫
      whiskerLeftIso ((𝟙 V ⊗ₘ (braid Z Y ⊗ₘ 𝟙 X)) ≫ (𝟙 V ⊗ₘ assoc Y Z X) ≫ (𝟙 V ⊗ₘ (𝟙 Y ⊗ₘ braid Z X)) ≫ (𝟙 V ⊗ₘ assocInv Y X Z) ≫ (𝟙 V ⊗ₘ (braid Y X ⊗ₘ 𝟙 Z))) (whiskerRightIso (whiskerLeftEquivCounit V ((assocUnit X Y Z).symm)) ((𝟙 V ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 V ⊗ₘ assoc Y X Z) ≫ (𝟙 V ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)))) ≪⊗≫
      whiskerLeftIso ((𝟙 V ⊗ₘ (braid Z Y ⊗ₘ 𝟙 X)) ≫ (𝟙 V ⊗ₘ assoc Y Z X) ≫ (𝟙 V ⊗ₘ (𝟙 Y ⊗ₘ braid Z X)) ≫ (𝟙 V ⊗ₘ assocInv Y X Z)) (whiskerRightIso (whiskerLeftEquivCounit V (whiskerRightEquivCounit (syllepsis Y X) Z)) ((𝟙 V ⊗ₘ assoc Y X Z) ≫ (𝟙 V ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)))) ≪⊗≫
      whiskerLeftIso ((𝟙 V ⊗ₘ (braid Z Y ⊗ₘ 𝟙 X)) ≫ (𝟙 V ⊗ₘ assoc Y Z X) ≫ (𝟙 V ⊗ₘ (𝟙 Y ⊗ₘ braid Z X))) (whiskerRightIso ((whiskerLeftEquivUnit V ((assocCounit Y X Z).symm)).symm) ((𝟙 V ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)))) ≪⊗≫
      whiskerLeftIso ((𝟙 V ⊗ₘ (braid Z Y ⊗ₘ 𝟙 X)) ≫ (𝟙 V ⊗ₘ assoc Y Z X)) (whiskerLeftEquivCounit V (whiskerLeftEquivCounit Y (syllepsis Z X))) ≪⊗≫
      Iso.refl _ : (𝟙 V ⊗ₘ assoc Z Y X) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ≫ (𝟙 V ⊗ₘ assocInv Z X Y) ≫ (𝟙 V ⊗ₘ (braid Z X ⊗ₘ 𝟙 Y)) ≫ (𝟙 V ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 V ⊗ₘ assoc Z X Y) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 V ⊗ₘ assocInv Z Y X) ≫ (𝟙 V ⊗ₘ (braid Z Y ⊗ₘ 𝟙 X)) ≫ (𝟙 V ⊗ₘ assoc Y Z X) ≅
      (𝟙 V ⊗ₘ (braid Z Y ⊗ₘ 𝟙 X)) ≫ (𝟙 V ⊗ₘ assoc Y Z X)) =
      (Iso.refl _ ≪⊗≫ whiskerLeftIso ((𝟙 V ⊗ₘ assoc Z Y X) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ≫ (𝟙 V ⊗ₘ assocInv Z X Y)) (whiskerRightIso (whiskerLeftEquivCounit V (whiskerRightEquivCounit (syllepsis Z X) Y)) ((𝟙 V ⊗ₘ assoc Z X Y) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 V ⊗ₘ assocInv Z Y X) ≫ (𝟙 V ⊗ₘ (braid Z Y ⊗ₘ 𝟙 X)) ≫ (𝟙 V ⊗ₘ assoc Y Z X))) ≪⊗≫
      whiskerLeftIso ((𝟙 V ⊗ₘ assoc Z Y X) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid Y X))) (whiskerRightIso ((whiskerLeftEquivUnit V ((assocCounit Z X Y).symm)).symm) ((𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 V ⊗ₘ assocInv Z Y X) ≫ (𝟙 V ⊗ₘ (braid Z Y ⊗ₘ 𝟙 X)) ≫ (𝟙 V ⊗ₘ assoc Y Z X))) ≪⊗≫
      whiskerLeftIso ((𝟙 V ⊗ₘ assoc Z Y X)) (whiskerRightIso (whiskerLeftEquivCounit V (whiskerLeftEquivCounit Z (syllepsis Y X))) ((𝟙 V ⊗ₘ assocInv Z Y X) ≫ (𝟙 V ⊗ₘ (braid Z Y ⊗ₘ 𝟙 X)) ≫ (𝟙 V ⊗ₘ assoc Y Z X))) ≪⊗≫
      whiskerRightIso (whiskerLeftEquivCounit V ((assocUnit Z Y X).symm)) ((𝟙 V ⊗ₘ (braid Z Y ⊗ₘ 𝟙 X)) ≫ (𝟙 V ⊗ₘ assoc Y Z X)) ≪⊗≫
      Iso.refl _ : (𝟙 V ⊗ₘ assoc Z Y X) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ≫ (𝟙 V ⊗ₘ assocInv Z X Y) ≫ (𝟙 V ⊗ₘ (braid Z X ⊗ₘ 𝟙 Y)) ≫ (𝟙 V ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 V ⊗ₘ assoc Z X Y) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 V ⊗ₘ assocInv Z Y X) ≫ (𝟙 V ⊗ₘ (braid Z Y ⊗ₘ 𝟙 X)) ≫ (𝟙 V ⊗ₘ assoc Y Z X) ≅
      (𝟙 V ⊗ₘ (braid Z Y ⊗ₘ 𝟙 X)) ≫ (𝟙 V ⊗ₘ assoc Y Z X)) := by
  have h := congrArg (fun e => (fstL V e).hom) (braid_double_killR_through_yangBaxter_eq X Y Z)
  simp only [bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, fstL_trans, fstL_symm, fstL_refl, fstL_whiskerLeft, fstL_whiskerRight, fstL_associator, fstL_leftUnitor, fstL_rightUnitor, sobjL_comp, sobjL_letter, sobjL_id] at h
  simp only [fstL_six, fstL_counit, fstL_unit, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Category.id_comp, Category.comp_id, id_whiskerRight] at h
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, tensorLeftIso₆₆_symm, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Category.id_comp, Category.comp_id, id_whiskerRight]
  have hu : ∀ {a b : B} {s : a ⟶ b} {s' : b ⟶ a} (ε : s' ≫ s ≅ 𝟙 b), whiskerLeftEquivUnit V ε.symm = (whiskerLeftEquivCounit V ε).symm := fun ε => by
    have h' := whiskerLeftEquivCounit_symm_eq V ε.symm
    rw [Iso.symm_symm_eq] at h'
    rw [h', Iso.symm_symm_eq]
  simp only [whiskerLeftEquivCounit_symm_eq, hu, Iso.symm_hom, Iso.symm_inv]
  exact h

end BraidedMonoidalBicategory
end Cattrace

