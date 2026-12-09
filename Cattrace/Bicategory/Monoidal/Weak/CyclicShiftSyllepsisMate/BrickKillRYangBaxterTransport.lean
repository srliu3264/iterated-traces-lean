import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillRYangBaxter
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillRYangBaxterSecond
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f1a
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportR4
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate

/-!
# BRK-Kᵐ and BRK-K′ᵐ transported along `V ⊗ −` and `− ⊗ V`, right strand

Generic brick for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02; CS's fit of 2026-12-02: the twins at
the lower argument lists, beside the lower brick). The right-strand twins of the four statements of `BrickKillYangBaxterTransport` (md5 d0f4a4b2):
`braid_killR_through_yangBaxter_eq` and `braid_killR_through_yangBaxter_second_eq` (BrickKillRYangBaxter, BrickKillRYangBaxterSecond) with every letter
whiskered by `V` and every cell transported letter by letter. Statements and proofs are the letterwise mirror (BB's `cs/s3/gm.py`: objects reversed, `assoc ↔ assocInv`, `hexR ↔ hexS` and their variations `hexSVarFirst/Last ↔ hexRVarFirst/Last`, `hexRVar₁ ↔ hexSVar₁`, `braidNat f g ↦ braidNat gᵐ fᵐ`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`)
of the lower ones; LA's transport functors exchange
(`fstR V e ↔ fstL V e`: along `− ⊗ V` ↦ along `V ⊗ −`), so `…_tensorRight ↦ …_tensorLeft` and back, at the same argument lists.
One bridging line per proof (not in the lower text): the transported brick carries the unit cells as `(whiskerLeftEquivUnit V η)⁻¹` /
`whiskerLeftEquivCounit V ε` (LA's `fstL_unit`, `fstL_counit` after `fstL_symm`), the mirrored statement as `whiskerLeftEquivCounit V η.symm` /
`(whiskerLeftEquivUnit V ε.symm)⁻¹`; `whiskerLeftEquivCounit_symm_eq` (ThreeBlockCells/FullMateDemate) identifies them — for the unit of `ε.symm` it is
applied at `ε.symm` inside the proof (`hu`; the landed statement of that fact, `whiskerRightEquivUnit_symm_eq_mirror` of FullMateDemateMirror, is not
yet in G1's green build) —, and the right twins `whiskerRightEquivCounit_symm_eq`, `whiskerRightEquivUnit_symm_eq` in the `− ⊗ V` proofs.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- The letterwise mirror of `braid_kill_through_yangBaxter_eq_tensorRight` (BrickKillYangBaxterTransport), at the same arguments. -/
theorem braid_killR_through_yangBaxter_eq_tensorLeft (X Y Z V : B) :
    (Iso.refl _ ≪⊗≫ whiskerRightIso (tensorLeftIso₆₆ V (breenFramedIsoMirrorR Z Y X)) ((𝟙 V ⊗ₘ assocInv X Y Z) ≫ (𝟙 V ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 V ⊗ₘ assoc Y X Z)) ≪⊗≫
      whiskerLeftIso ((𝟙 V ⊗ₘ (braid Z Y ⊗ₘ 𝟙 X)) ≫ (𝟙 V ⊗ₘ assoc Y Z X) ≫ (𝟙 V ⊗ₘ (𝟙 Y ⊗ₘ braid Z X)) ≫ (𝟙 V ⊗ₘ assocInv Y X Z) ≫ (𝟙 V ⊗ₘ (braid Y X ⊗ₘ 𝟙 Z))) (whiskerRightIso (whiskerLeftEquivCounit V ((assocUnit X Y Z).symm)) ((𝟙 V ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 V ⊗ₘ assoc Y X Z))) ≪⊗≫
      whiskerLeftIso ((𝟙 V ⊗ₘ (braid Z Y ⊗ₘ 𝟙 X)) ≫ (𝟙 V ⊗ₘ assoc Y Z X) ≫ (𝟙 V ⊗ₘ (𝟙 Y ⊗ₘ braid Z X)) ≫ (𝟙 V ⊗ₘ assocInv Y X Z)) (whiskerRightIso (whiskerLeftEquivCounit V (whiskerRightEquivCounit (syllepsis Y X) Z)) (𝟙 V ⊗ₘ assoc Y X Z)) ≪⊗≫
      whiskerLeftIso ((𝟙 V ⊗ₘ (braid Z Y ⊗ₘ 𝟙 X)) ≫ (𝟙 V ⊗ₘ assoc Y Z X) ≫ (𝟙 V ⊗ₘ (𝟙 Y ⊗ₘ braid Z X))) (whiskerLeftEquivUnit V ((assocCounit Y X Z).symm)).symm ≪⊗≫
      Iso.refl _ : (𝟙 V ⊗ₘ assoc Z Y X) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ≫ (𝟙 V ⊗ₘ assocInv Z X Y) ≫ (𝟙 V ⊗ₘ (braid Z X ⊗ₘ 𝟙 Y)) ≫ (𝟙 V ⊗ₘ assoc X Z Y) ≫ (𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ≫ (𝟙 V ⊗ₘ assocInv X Y Z) ≫ (𝟙 V ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 V ⊗ₘ assoc Y X Z) ≅
      (𝟙 V ⊗ₘ (braid Z Y ⊗ₘ 𝟙 X)) ≫ (𝟙 V ⊗ₘ assoc Y Z X) ≫ (𝟙 V ⊗ₘ (𝟙 Y ⊗ₘ braid Z X))) =
      (Iso.refl _ ≪⊗≫ whiskerLeftIso ((𝟙 V ⊗ₘ assoc Z Y X) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ≫ (𝟙 V ⊗ₘ assocInv Z X Y)) (tensorLeftIso₆₆ V (breenFramedIsoMirrorR Z X Y).symm) ≪⊗≫
      whiskerLeftIso (𝟙 V ⊗ₘ assoc Z Y X) (whiskerLeftIso (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) (whiskerRightIso (whiskerLeftEquivUnit V ((assocCounit Z X Y).symm)).symm ((𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 V ⊗ₘ assocInv Z Y X) ≫ (𝟙 V ⊗ₘ (braid Z Y ⊗ₘ 𝟙 X)) ≫ (𝟙 V ⊗ₘ assoc Y Z X) ≫ (𝟙 V ⊗ₘ (𝟙 Y ⊗ₘ braid Z X))))) ≪⊗≫
      whiskerLeftIso (𝟙 V ⊗ₘ assoc Z Y X) (whiskerRightIso (whiskerLeftEquivCounit V (whiskerLeftEquivCounit Z (syllepsis Y X))) ((𝟙 V ⊗ₘ assocInv Z Y X) ≫ (𝟙 V ⊗ₘ (braid Z Y ⊗ₘ 𝟙 X)) ≫ (𝟙 V ⊗ₘ assoc Y Z X) ≫ (𝟙 V ⊗ₘ (𝟙 Y ⊗ₘ braid Z X)))) ≪⊗≫
      whiskerRightIso (whiskerLeftEquivCounit V ((assocUnit Z Y X).symm)) ((𝟙 V ⊗ₘ (braid Z Y ⊗ₘ 𝟙 X)) ≫ (𝟙 V ⊗ₘ assoc Y Z X) ≫ (𝟙 V ⊗ₘ (𝟙 Y ⊗ₘ braid Z X))) ≪⊗≫
      Iso.refl _ : (𝟙 V ⊗ₘ assoc Z Y X) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ≫ (𝟙 V ⊗ₘ assocInv Z X Y) ≫ (𝟙 V ⊗ₘ (braid Z X ⊗ₘ 𝟙 Y)) ≫ (𝟙 V ⊗ₘ assoc X Z Y) ≫ (𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ≫ (𝟙 V ⊗ₘ assocInv X Y Z) ≫ (𝟙 V ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 V ⊗ₘ assoc Y X Z) ≅
      (𝟙 V ⊗ₘ (braid Z Y ⊗ₘ 𝟙 X)) ≫ (𝟙 V ⊗ₘ assoc Y Z X) ≫ (𝟙 V ⊗ₘ (𝟙 Y ⊗ₘ braid Z X))) := by
  have h := congrArg (fun e => (fstL V e).hom) (braid_killR_through_yangBaxter_eq X Y Z)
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

/-- The letterwise mirror of `braid_kill_through_yangBaxter_eq_tensorLeft` (BrickKillYangBaxterTransport), at the same arguments. -/
theorem braid_killR_through_yangBaxter_eq_tensorRight (V X Y Z : B) :
    (Iso.refl _ ≪⊗≫ whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirrorR Z Y X) V) ((assocInv X Y Z ⊗ₘ 𝟙 V) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc Y X Z ⊗ₘ 𝟙 V)) ≪⊗≫
      whiskerLeftIso (((braid Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ≫ (assoc Y Z X ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid Z X) ⊗ₘ 𝟙 V) ≫ (assocInv Y X Z ⊗ₘ 𝟙 V) ≫ ((braid Y X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V)) (whiskerRightIso (whiskerRightEquivCounit ((assocUnit X Y Z).symm) V) (((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc Y X Z ⊗ₘ 𝟙 V))) ≪⊗≫
      whiskerLeftIso (((braid Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ≫ (assoc Y Z X ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid Z X) ⊗ₘ 𝟙 V) ≫ (assocInv Y X Z ⊗ₘ 𝟙 V)) (whiskerRightIso (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis Y X) Z) V) (assoc Y X Z ⊗ₘ 𝟙 V)) ≪⊗≫
      whiskerLeftIso (((braid Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ≫ (assoc Y Z X ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid Z X) ⊗ₘ 𝟙 V)) (whiskerRightEquivUnit ((assocCounit Y X Z).symm) V).symm ≪⊗≫
      Iso.refl _ : (assoc Z Y X ⊗ₘ 𝟙 V) ≫ ((𝟙 Z ⊗ₘ braid Y X) ⊗ₘ 𝟙 V) ≫ (assocInv Z X Y ⊗ₘ 𝟙 V) ≫ ((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V) ≫ (assoc X Z Y ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ braid Z Y) ⊗ₘ 𝟙 V) ≫ (assocInv X Y Z ⊗ₘ 𝟙 V) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc Y X Z ⊗ₘ 𝟙 V) ≅
      ((braid Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ≫ (assoc Y Z X ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid Z X) ⊗ₘ 𝟙 V)) =
      (Iso.refl _ ≪⊗≫ whiskerLeftIso ((assoc Z Y X ⊗ₘ 𝟙 V) ≫ ((𝟙 Z ⊗ₘ braid Y X) ⊗ₘ 𝟙 V) ≫ (assocInv Z X Y ⊗ₘ 𝟙 V)) (tensorRightIso₆₆ (breenFramedIsoMirrorR Z X Y).symm V) ≪⊗≫
      whiskerLeftIso (assoc Z Y X ⊗ₘ 𝟙 V) (whiskerLeftIso ((𝟙 Z ⊗ₘ braid Y X) ⊗ₘ 𝟙 V) (whiskerRightIso (whiskerRightEquivUnit ((assocCounit Z X Y).symm) V).symm (((𝟙 Z ⊗ₘ braid X Y) ⊗ₘ 𝟙 V) ≫ (assocInv Z Y X ⊗ₘ 𝟙 V) ≫ ((braid Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ≫ (assoc Y Z X ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid Z X) ⊗ₘ 𝟙 V)))) ≪⊗≫
      whiskerLeftIso (assoc Z Y X ⊗ₘ 𝟙 V) (whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit Z (syllepsis Y X)) V) ((assocInv Z Y X ⊗ₘ 𝟙 V) ≫ ((braid Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ≫ (assoc Y Z X ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid Z X) ⊗ₘ 𝟙 V))) ≪⊗≫
      whiskerRightIso (whiskerRightEquivCounit ((assocUnit Z Y X).symm) V) (((braid Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ≫ (assoc Y Z X ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid Z X) ⊗ₘ 𝟙 V)) ≪⊗≫
      Iso.refl _ : (assoc Z Y X ⊗ₘ 𝟙 V) ≫ ((𝟙 Z ⊗ₘ braid Y X) ⊗ₘ 𝟙 V) ≫ (assocInv Z X Y ⊗ₘ 𝟙 V) ≫ ((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V) ≫ (assoc X Z Y ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ braid Z Y) ⊗ₘ 𝟙 V) ≫ (assocInv X Y Z ⊗ₘ 𝟙 V) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc Y X Z ⊗ₘ 𝟙 V) ≅
      ((braid Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ≫ (assoc Y Z X ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid Z X) ⊗ₘ 𝟙 V)) := by
  have h := congrArg (fun e => (fstR V e).hom) (braid_killR_through_yangBaxter_eq X Y Z)
  simp only [bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, fstR_trans, fstR_symm, fstR_refl, fstR_whiskerLeft, fstR_whiskerRight, fstR_associator, fstR_leftUnitor, fstR_rightUnitor, sobj_comp, sobj_letter, sobj_id] at h
  simp only [fstR_six, fstR_counit, fstR_unit, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Category.id_comp, Category.comp_id, id_whiskerRight] at h
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, tensorRightIso₆₆_symm, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Category.id_comp, Category.comp_id, id_whiskerRight]
  simp only [whiskerRightEquivCounit_symm_eq, whiskerRightEquivUnit_symm_eq, Iso.symm_hom, Iso.symm_inv]
  exact h

/-- The letterwise mirror of `braid_kill_through_yangBaxter_second_eq_tensorRight` (BrickKillYangBaxterTransport), at the same arguments. -/
theorem braid_killR_through_yangBaxter_second_eq_tensorLeft (X Y Z V : B) :
    (Iso.refl _ ≪⊗≫ whiskerLeftIso (𝟙 V ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) (tensorLeftIso₆₆ V (breenFramedIsoMirrorR Z Y X)) ≪⊗≫
      whiskerRightIso (whiskerLeftEquivCounit V (whiskerRightEquivCounit (syllepsis Y Z) X)) ((𝟙 V ⊗ₘ assoc Y Z X) ≫ (𝟙 V ⊗ₘ (𝟙 Y ⊗ₘ braid Z X)) ≫ (𝟙 V ⊗ₘ assocInv Y X Z) ≫ (𝟙 V ⊗ₘ (braid Y X ⊗ₘ 𝟙 Z)) ≫ (𝟙 V ⊗ₘ assoc X Y Z)) ≪⊗≫
      Iso.refl _ : (𝟙 V ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ≫ (𝟙 V ⊗ₘ assoc Z Y X) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ≫ (𝟙 V ⊗ₘ assocInv Z X Y) ≫ (𝟙 V ⊗ₘ (braid Z X ⊗ₘ 𝟙 Y)) ≫ (𝟙 V ⊗ₘ assoc X Z Y) ≫ (𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ≅
      (𝟙 V ⊗ₘ assoc Y Z X) ≫ (𝟙 V ⊗ₘ (𝟙 Y ⊗ₘ braid Z X)) ≫ (𝟙 V ⊗ₘ assocInv Y X Z) ≫ (𝟙 V ⊗ₘ (braid Y X ⊗ₘ 𝟙 Z)) ≫ (𝟙 V ⊗ₘ assoc X Y Z)) =
      (Iso.refl _ ≪⊗≫ whiskerRightIso (tensorLeftIso₆₆ V (breenFramedIsoMirrorR Y Z X).symm) (𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ≪⊗≫
      whiskerLeftIso ((𝟙 V ⊗ₘ assoc Y Z X) ≫ (𝟙 V ⊗ₘ (𝟙 Y ⊗ₘ braid Z X)) ≫ (𝟙 V ⊗ₘ assocInv Y X Z) ≫ (𝟙 V ⊗ₘ (braid Y X ⊗ₘ 𝟙 Z)) ≫ (𝟙 V ⊗ₘ assoc X Y Z)) (whiskerLeftEquivCounit V (whiskerLeftEquivCounit X (syllepsis Y Z))) ≪⊗≫
      Iso.refl _ : (𝟙 V ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ≫ (𝟙 V ⊗ₘ assoc Z Y X) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ≫ (𝟙 V ⊗ₘ assocInv Z X Y) ≫ (𝟙 V ⊗ₘ (braid Z X ⊗ₘ 𝟙 Y)) ≫ (𝟙 V ⊗ₘ assoc X Z Y) ≫ (𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ≅
      (𝟙 V ⊗ₘ assoc Y Z X) ≫ (𝟙 V ⊗ₘ (𝟙 Y ⊗ₘ braid Z X)) ≫ (𝟙 V ⊗ₘ assocInv Y X Z) ≫ (𝟙 V ⊗ₘ (braid Y X ⊗ₘ 𝟙 Z)) ≫ (𝟙 V ⊗ₘ assoc X Y Z)) := by
  have h := congrArg (fun e => (fstL V e).hom) (braid_killR_through_yangBaxter_second_eq X Y Z)
  simp only [bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, fstL_trans, fstL_symm, fstL_refl, fstL_whiskerLeft, fstL_whiskerRight, fstL_associator, fstL_leftUnitor, fstL_rightUnitor, sobjL_comp, sobjL_letter, sobjL_id] at h
  simp only [fstL_six, fstL_counit, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Category.id_comp, Category.comp_id, id_whiskerRight] at h
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, tensorLeftIso₆₆_symm, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Category.id_comp, Category.comp_id, id_whiskerRight]
  exact h

/-- The letterwise mirror of `braid_kill_through_yangBaxter_second_eq_tensorLeft` (BrickKillYangBaxterTransport), at the same arguments. -/
theorem braid_killR_through_yangBaxter_second_eq_tensorRight (V X Y Z : B) :
    (Iso.refl _ ≪⊗≫ whiskerLeftIso ((braid Y Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) (tensorRightIso₆₆ (breenFramedIsoMirrorR Z Y X) V) ≪⊗≫
      whiskerRightIso (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis Y Z) X) V) ((assoc Y Z X ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid Z X) ⊗ₘ 𝟙 V) ≫ (assocInv Y X Z ⊗ₘ 𝟙 V) ≫ ((braid Y X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc X Y Z ⊗ₘ 𝟙 V)) ≪⊗≫
      Iso.refl _ : ((braid Y Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ≫ (assoc Z Y X ⊗ₘ 𝟙 V) ≫ ((𝟙 Z ⊗ₘ braid Y X) ⊗ₘ 𝟙 V) ≫ (assocInv Z X Y ⊗ₘ 𝟙 V) ≫ ((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V) ≫ (assoc X Z Y ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ braid Z Y) ⊗ₘ 𝟙 V) ≅
      (assoc Y Z X ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid Z X) ⊗ₘ 𝟙 V) ≫ (assocInv Y X Z ⊗ₘ 𝟙 V) ≫ ((braid Y X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc X Y Z ⊗ₘ 𝟙 V)) =
      (Iso.refl _ ≪⊗≫ whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirrorR Y Z X).symm V) ((𝟙 X ⊗ₘ braid Z Y) ⊗ₘ 𝟙 V) ≪⊗≫
      whiskerLeftIso ((assoc Y Z X ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid Z X) ⊗ₘ 𝟙 V) ≫ (assocInv Y X Z ⊗ₘ 𝟙 V) ≫ ((braid Y X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc X Y Z ⊗ₘ 𝟙 V)) (whiskerRightEquivCounit (whiskerLeftEquivCounit X (syllepsis Y Z)) V) ≪⊗≫
      Iso.refl _ : ((braid Y Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ≫ (assoc Z Y X ⊗ₘ 𝟙 V) ≫ ((𝟙 Z ⊗ₘ braid Y X) ⊗ₘ 𝟙 V) ≫ (assocInv Z X Y ⊗ₘ 𝟙 V) ≫ ((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V) ≫ (assoc X Z Y ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ braid Z Y) ⊗ₘ 𝟙 V) ≅
      (assoc Y Z X ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid Z X) ⊗ₘ 𝟙 V) ≫ (assocInv Y X Z ⊗ₘ 𝟙 V) ≫ ((braid Y X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc X Y Z ⊗ₘ 𝟙 V)) := by
  have h := congrArg (fun e => (fstR V e).hom) (braid_killR_through_yangBaxter_second_eq X Y Z)
  simp only [bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, fstR_trans, fstR_symm, fstR_refl, fstR_whiskerLeft, fstR_whiskerRight, fstR_associator, fstR_leftUnitor, fstR_rightUnitor, sobj_comp, sobj_letter, sobj_id] at h
  simp only [fstR_six, fstR_counit, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Category.id_comp, Category.comp_id, id_whiskerRight] at h
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, tensorRightIso₆₆_symm, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Category.id_comp, Category.comp_id, id_whiskerRight]
  exact h

end BraidedMonoidalBicategory
end Cattrace

