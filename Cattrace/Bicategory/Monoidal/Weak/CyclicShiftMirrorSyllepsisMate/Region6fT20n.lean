import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT9
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideRAssocFree
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT20j
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Modif

/-!
# Region 6f (mirror), Θ-half, Stage 3, part 20n — H3bᵐ: the merge of `cyclicShiftMirrorThetaLCoreL3` against its split in BRK-Aᵐ

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02): the mirror of CR's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20n` (md5 87200b30). Generic part (twins at CR's argument lists): BRK-Aᵐ's eleven faces split into head and tail (`slideRAssocInvHexSHead/Tail`,
`slideRAssocInvHexS_split`), the frame-free slide into `slideRAssocInvFreePre/Post` (`slideRAssocInvFree_split`), two unit-cell lemmas. Specific part:
the pentagon frame against its core (`thetaH3PentFrameMirror_eq_core`), the zigzag forms, the chain `cyclicShiftMirrorThetaH3P₁–P₈` and
`thetaL3SlideMirror_eq`.
A letterwise transcription (generator `BB/cs/s3/gen_region.py` on the generic mirror `gm.py`: objects reversed, `assoc ↔ assocInv`, `hexR ↔ hexS`, `hexRTgt ↔ hexSTgt`, `assocNat ↔ assocInvNat`, `whiskerNatLeft ↔ whiskerNatRight`, `tensorLeftComp S f g ↦ tensorRightComp fᵐ gᵐ S`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `braidNatSndViaBreen X Y Z ↦ braidNatFstViaBreenR Z Y X`, `cyclicShiftX ↦ cyclicShiftMirrorX` at the same `R R' S S'`; the generic slide forms keep the lower argument lists).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letterwise mirror of `slideAssocHexRHead` (lower module Region6fT20n). -/
def slideRAssocInvHexSHead (X Y Z W : B) :
    (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ≅
      (𝟙 W ⊗ₘ assocInv Z Y X) ≫ (𝟙 W ⊗ₘ braid (Z ⊗ Y) X) ≫ assocInv W X (Z ⊗ Y) ≫ (braid W X ⊗ₘ 𝟙 (Z ⊗ Y)) ≫ assocInv (X ⊗ W) Z Y :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X) (pentRev X W Z Y) ≪⊗≫
    whiskerLeftIso (𝟙 W ⊗ₘ assocInv Z Y X) (whiskerRightIso (hexS W (Z ⊗ Y) X) (assocInv (X ⊗ W) Z Y)) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `slideAssocHexRTail` (lower module Region6fT20n). -/
def slideRAssocInvHexSTail (X Y Z W : B) :
    (𝟙 W ⊗ₘ assocInv Z Y X) ≫ (𝟙 W ⊗ₘ braid (Z ⊗ Y) X) ≫ assocInv W X (Z ⊗ Y) ≫ (braid W X ⊗ₘ 𝟙 (Z ⊗ Y)) ≫ assocInv (X ⊗ W) Z Y ≅
      (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ (𝟙 W ⊗ₘ braid (Z ⊗ Y) X) ≫ assocInv W X (Z ⊗ Y)) (whiskerRightIso (tensorIdRight (braid W X) Z Y).symm (assocInv (X ⊗ W) Z Y) ≪≫ assocInvNat (braid W X) (𝟙 Z) (𝟙 Y)) ≪⊗≫
    whiskerLeftIso ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ (𝟙 W ⊗ₘ braid (Z ⊗ Y) X)) (whiskerRightIso (pentRev W X Z Y).symm ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y)) ≪⊗≫
    whiskerRightIso (tensorLeftIso₃₃ W (hexS Z Y X)) (assocInv W (X ⊗ Z) Y ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y)) ≪⊗≫
    whiskerLeftIso ((𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ≫ (𝟙 W ⊗ₘ assocInv Z X Y)) (whiskerRightIso (assocInvNat (𝟙 W) (braid Z X) (𝟙 Y)) ((assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y))) ≪⊗≫
    whiskerLeftIso ((𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ≫ (𝟙 W ⊗ₘ assocInv Z X Y) ≫ assocInv W (Z ⊗ X) Y) (tensorRightIso₃₃ (hexS W Z X) Y).symm ≪⊗≫
    whiskerLeftIso (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) (whiskerRightIso (pentRev W Z X Y) ((braid (W ⊗ Z) X ⊗ₘ 𝟙 Y) ≫ (assocInv X W Z ⊗ₘ 𝟙 Y))) ≪⊗≫
    whiskerRightIso (assocInvNat (𝟙 W) (𝟙 Z) (braid Y X) ≪≫ whiskerLeftIso (assocInv W Z (Y ⊗ X)) (tensorIdLeft W Z (braid Y X))) (assocInv (W ⊗ Z) X Y ≫ (braid (W ⊗ Z) X ⊗ₘ 𝟙 Y) ≫ (assocInv X W Z ⊗ₘ 𝟙 Y)) ≪⊗≫
    whiskerLeftIso (assocInv W Z (Y ⊗ X)) (whiskerRightIso (hexS (W ⊗ Z) Y X).symm (assocInv X W Z ⊗ₘ 𝟙 Y)) ≪⊗≫
    whiskerRightIso (pentRev W Z Y X).symm (braid ((W ⊗ Z) ⊗ Y) X ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `slideAssocHexR_split` (lower module Region6fT20n). -/
theorem slideRAssocInvHexS_split (X Y Z W : B) :
    slideRAssocInvHexS X Y Z W = slideRAssocInvHexSHead X Y Z W ≪≫ slideRAssocInvHexSTail X Y Z W := by
  unfold slideRAssocInvHexS slideRAssocInvHexSHead slideRAssocInvHexSTail
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The letterwise mirror of `slideAssocFreePre` (lower module Region6fT20n). -/
def slideRAssocInvFreePre (X Y Z W : B) :
    braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≅
      assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (assocUnit W (Z ⊗ Y) X) (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X) (whiskerRightIso (whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).symm (assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y))) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ((assocCounit X (W ⊗ Z) Y).symm) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≫ assocInv X (W ⊗ Z) Y) (whiskerRightIso (whiskerRightEquivUnit ((assocCounit X W Z).symm) Y) (assoc X (W ⊗ Z) Y)) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `slideAssocFreePost` (lower module Region6fT20n). -/
def slideRAssocInvFreePost (X Y Z W : B) :
    assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y ≅
      (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X ≫ assocInv X (W ⊗ Z) Y) (whiskerRightIso (whiskerRightEquivUnit ((assocCounit X W Z).symm) Y).symm (assoc X (W ⊗ Z) Y)) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) (assocCounit X (W ⊗ Z) Y) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X) (whiskerRightIso (whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)) (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X)) ≪⊗≫
    whiskerRightIso ((assocUnit W (Z ⊗ Y) X).symm) ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `slideAssocFree_split` (lower module Region6fT20n). -/
theorem slideRAssocInvFree_split (X Y Z W : B) :
    slideRAssocInvFree X Y Z W = slideRAssocInvFreePre X Y Z W ≪⊗≫
      whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X)) (whiskerRightIso (slideRAssocInvHexS X Y Z W) ((assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y)) ≪⊗≫
      slideRAssocInvFreePost X Y Z W := by
  unfold slideRAssocInvFree slideRAssocInvFreePre slideRAssocInvFreePost
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The letterwise mirror of `assoc_whiskerLeft_counit_eq` (lower module Region6fT20n). -/
theorem assocInv_whiskerLeft_unit_eq (X Y Z : B) :
    assocInv Z Y X ◁ (assocUnit Z Y X).inv = (α_ _ _ _).inv ≫ (assocCounit Z Y X).hom ▷ assocInv Z Y X ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
  rw [← assocUnit_assocCounit_left_mirror X Y Z]
  simp only [hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc]

/-- The letterwise mirror of `assoc_whiskerLeft_counit_whiskerRight_eq` (lower module Region6fT20n). -/
theorem assocInv_whiskerLeft_unit_whiskerRight_eq (X Y Z : B) {c : B} (W : (Z ⊗ Y) ⊗ X ⟶ c) :
    assocInv Z Y X ◁ ((assocUnit Z Y X).inv ▷ W) =
      (𝟙 _ ⊗≫ (assocCounit Z Y X).hom ▷ (assocInv Z Y X ≫ W) ⊗≫
      𝟙 _ : assocInv Z Y X ≫ (assoc Z Y X ≫ assocInv Z Y X) ≫ W ⟶
      assocInv Z Y X ≫ 𝟙 _ ≫ W) := by
  rw [whisker_assoc_symm, assocInv_whiskerLeft_unit_eq]
  bicategory

/-- The letterwise mirror of `cyclicShiftThetaH3PentFrame` (lower module Region6fT20n). -/
def cyclicShiftMirrorThetaH3PentFrame (R R' S S' : B) :
    assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≅
      assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S)) ((assocCounit R (S' ⊗ R') S).symm) ≪⊗≫
    whiskerLeftIso (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) (whiskerRightIso (whiskerRightEquivUnit ((assocCounit R S' R').symm) S) (assoc R (S' ⊗ R') S)) ≪⊗≫
    whiskerLeftIso (assoc R S' (R' ⊗ S)) (whiskerRightIso (pentRev R S' R' S) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S)) ≪⊗≫
    whiskerRightIso ((assocUnit R S' (R' ⊗ S)).symm) (assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftThetaH3PentCore` (lower module Region6fT20n). -/
def cyclicShiftMirrorThetaH3PentCore (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv S' R' S) ≅ assocInv R S' (R' ⊗ S) ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S' R' S)) ((assocCounit R (S' ⊗ R') S).symm) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) (whiskerRightIso (whiskerRightEquivUnit ((assocCounit R S' R').symm) S) (assoc R (S' ⊗ R') S)) ≪⊗≫
    whiskerRightIso (pentRev R S' R' S) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `thetaH3PentFrame_eq_core` (lower module Region6fT20n). -/
theorem thetaH3PentFrameMirror_eq_core (R R' S S' : B) :
    cyclicShiftMirrorThetaH3PentFrame R R' S S' =
      (whiskerLeftIso (assoc R S' (R' ⊗ S)) (cyclicShiftMirrorThetaH3PentCore R R' S S') ≪⊗≫
      whiskerRightIso ((assocUnit R S' (R' ⊗ S)).symm) (assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ≪⊗≫
      Iso.refl _ : assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≅
      assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) := by
  unfold cyclicShiftMirrorThetaH3PentFrame cyclicShiftMirrorThetaH3PentCore
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The letterwise mirror of `cyclicShiftThetaH3Zig` (lower module Region6fT20n). -/
def cyclicShiftMirrorThetaH3Zig (R R' S S' : B) :
    assocInv R S' (R' ⊗ S) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≅
      assocInv R S' (R' ⊗ S) ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (assocCounit R S' (R' ⊗ S)) ((𝟙 R ⊗ₘ assocInv S' R' S)) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S' R' S)) ((assocCounit R (S' ⊗ R') S).symm) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) (whiskerRightIso (whiskerRightEquivUnit ((assocCounit R S' R').symm) S) (assoc R (S' ⊗ R') S)) ≪⊗≫
    whiskerRightIso (pentRev R S' R' S) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `thetaH3Zig_eq₁` (lower module Region6fT20n). -/
theorem thetaH3ZigMirror_eq₁ (R R' S S' : B) :
    cyclicShiftMirrorThetaH3Zig R R' S S' = (Iso.refl _ ≪⊗≫
      (whiskerRightIso (assocCounit R S' (R' ⊗ S)) ((𝟙 R ⊗ₘ assocInv S' R' S)) ≪≫ whiskerLeftIso (𝟙 _) (cyclicShiftMirrorThetaH3PentCore R R' S S')) ≪⊗≫
      Iso.refl _ : assocInv R S' (R' ⊗ S) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≅
      assocInv R S' (R' ⊗ S) ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) := by
  unfold cyclicShiftMirrorThetaH3Zig cyclicShiftMirrorThetaH3PentCore
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The letterwise mirror of `thetaH3Zig_eq₂` (lower module Region6fT20n). -/
theorem thetaH3ZigMirror_eq₂ (R R' S S' : B) :
    cyclicShiftMirrorThetaH3Zig R R' S S' = (Iso.refl _ ≪⊗≫
      (whiskerLeftIso (assocInv R S' (R' ⊗ S) ≫ assoc R S' (R' ⊗ S)) (cyclicShiftMirrorThetaH3PentCore R R' S S') ≪≫ whiskerRightIso (assocCounit R S' (R' ⊗ S)) (assocInv R S' (R' ⊗ S) ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S)) ≪⊗≫
      Iso.refl _ : assocInv R S' (R' ⊗ S) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≅
      assocInv R S' (R' ⊗ S) ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) := by
  rw [thetaH3ZigMirror_eq₁, ← whiskerIso_exchange_left_right]

/-- The letterwise mirror of `thetaH3Zig_eq_pentFrame` (lower module Region6fT20n). -/
theorem thetaH3ZigMirror_eq_pentFrame (R R' S S' : B) :
    cyclicShiftMirrorThetaH3Zig R R' S S' = whiskerLeftIso (assocInv R S' (R' ⊗ S)) (cyclicShiftMirrorThetaH3PentFrame R R' S S') := by
  rw [thetaH3ZigMirror_eq₂, thetaH3PentFrameMirror_eq_core]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeft_comp]
  rw [assocInv_whiskerLeft_unit_whiskerRight_eq]
  bicategory

/-! ## The main chain of H3b -/

/-- The letterwise mirror of `cyclicShiftThetaH3P₁` (lower module Region6fT20n). -/
def cyclicShiftMirrorThetaH3P₁ (R R' S S' : B) :
    (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≅
      assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (whiskerLeftIso (assoc S' (R' ⊗ S) R) (whiskerRightIso (hexS S' (R' ⊗ S) R).symm (assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S)) ≪⊗≫
    whiskerRightIso (whiskerRightIso ((assocUnit S' (R' ⊗ S) R).symm) (braid (S' ⊗ (R' ⊗ S)) R ≫ assocInv R S' (R' ⊗ S) ≫ assoc R S' (R' ⊗ S))) ((𝟙 R ⊗ₘ assocInv S' R' S)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (braid (S' ⊗ (R' ⊗ S)) R) (assocCounit R S' (R' ⊗ S))) ((𝟙 R ⊗ₘ assocInv S' R' S)) ≪⊗≫
    whiskerRightIso (assocUnit S' (R' ⊗ S) R) (braid (S' ⊗ (R' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv S' R' S)) ≪⊗≫
    whiskerLeftIso (assoc S' (R' ⊗ S) R) (whiskerRightIso (whiskerLeftEquivCounit S' ((assocUnit R' S R).symm)).symm (assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv S' R' S))) ≪⊗≫
    whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv S' R' S)) ((assocCounit R (S' ⊗ R') S).symm) ≪⊗≫
    whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) (whiskerRightIso (whiskerRightEquivUnit ((assocCounit R S' R').symm) S) (assoc R (S' ⊗ R') S)) ≪⊗≫
    whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R' S R) ≫ assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R) (pentRev R S' R' S)) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S)) ≪⊗≫
    whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (whiskerLeftIso (𝟙 S' ⊗ₘ assocInv R' S R) (whiskerRightIso (hexS S' (R' ⊗ S) R) (assocInv (R ⊗ S') R' S))) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S)) ≪⊗≫
    Iso.refl _


/-- The letterwise mirror of `cyclicShiftThetaH3P₂` (lower module Region6fT20n). -/
def cyclicShiftMirrorThetaH3P₂ (R R' S S' : B) :
    (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≅
      assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (whiskerLeftIso (assoc S' (R' ⊗ S) R) (whiskerRightIso (hexS S' (R' ⊗ S) R).symm (assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R) ((assocCounit R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S)) ≪⊗≫
    whiskerRightIso (whiskerRightIso ((assocUnit S' (R' ⊗ S) R).symm) (braid (S' ⊗ (R' ⊗ S)) R)) ((𝟙 R ⊗ₘ assocInv S' R' S)) ≪⊗≫
    whiskerRightIso (assocUnit S' (R' ⊗ S) R) (braid (S' ⊗ (R' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv S' R' S)) ≪⊗≫
    whiskerLeftIso (assoc S' (R' ⊗ S) R) (whiskerRightIso (whiskerLeftEquivCounit S' ((assocUnit R' S R).symm)).symm (assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv S' R' S))) ≪⊗≫
    whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv S' R' S)) ((assocCounit R (S' ⊗ R') S).symm) ≪⊗≫
    whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) (whiskerRightIso (whiskerRightEquivUnit ((assocCounit R S' R').symm) S) (assoc R (S' ⊗ R') S)) ≪⊗≫
    whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R' S R) ≫ assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R) (pentRev R S' R' S)) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S)) ≪⊗≫
    whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (whiskerLeftIso (𝟙 S' ⊗ₘ assocInv R' S R) (whiskerRightIso (hexS S' (R' ⊗ S) R) (assocInv (R ⊗ S') R' S))) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S)) ≪⊗≫
    Iso.refl _


/-- The letterwise mirror of `cyclicShiftThetaH3P₃` (lower module Region6fT20n). -/
def cyclicShiftMirrorThetaH3P₃ (R R' S S' : B) :
    (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≅
      assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (whiskerLeftIso (assoc S' (R' ⊗ S) R) (whiskerRightIso (hexS S' (R' ⊗ S) R).symm (assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R) ((assocCounit R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S)) ≪⊗≫
    whiskerLeftIso (assoc S' (R' ⊗ S) R) (whiskerRightIso (whiskerLeftEquivCounit S' ((assocUnit R' S R).symm)).symm (assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv S' R' S))) ≪⊗≫
    whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv S' R' S)) ((assocCounit R (S' ⊗ R') S).symm) ≪⊗≫
    whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) (whiskerRightIso (whiskerRightEquivUnit ((assocCounit R S' R').symm) S) (assoc R (S' ⊗ R') S)) ≪⊗≫
    whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R' S R) ≫ assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R) (pentRev R S' R' S)) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S)) ≪⊗≫
    whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (whiskerLeftIso (𝟙 S' ⊗ₘ assocInv R' S R) (whiskerRightIso (hexS S' (R' ⊗ S) R) (assocInv (R ⊗ S') R' S))) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S)) ≪⊗≫
    Iso.refl _


/-- The letterwise mirror of `cyclicShiftThetaH3P₄` (lower module Region6fT20n). -/
def cyclicShiftMirrorThetaH3P₄ (R R' S S' : B) :
    (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≅
      assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assoc S' (R' ⊗ S) R) (whiskerRightIso ((whiskerLeftEquivCounit S' ((assocUnit R' S R).symm)).symm) ((𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S))) ≪⊗≫
    whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R)) (whiskerRightIso ((hexS S' (R' ⊗ S) R).symm) (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S))) ≪⊗≫
    whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R) (whiskerRightIso ((assocCounit R S' (R' ⊗ S))) ((𝟙 R ⊗ₘ assocInv S' R' S))) ≪⊗≫
    whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv S' R' S)) ((assocCounit R (S' ⊗ R') S).symm) ≪⊗≫
    whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) (whiskerRightIso (whiskerRightEquivUnit ((assocCounit R S' R').symm) S) (assoc R (S' ⊗ R') S)) ≪⊗≫
    whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R' S R) ≫ assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R) (pentRev R S' R' S)) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S)) ≪⊗≫
    whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (whiskerLeftIso (𝟙 S' ⊗ₘ assocInv R' S R) (whiskerRightIso (hexS S' (R' ⊗ S) R) (assocInv (R ⊗ S') R' S))) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S)) ≪⊗≫
    Iso.refl _


/-- The letterwise mirror of `cyclicShiftThetaH3P₅` (lower module Region6fT20n). -/
def cyclicShiftMirrorThetaH3P₅ (R R' S S' : B) :
    (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≅
      assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assoc S' (R' ⊗ S) R) (whiskerRightIso ((whiskerLeftEquivCounit S' ((assocUnit R' S R).symm)).symm) ((𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S))) ≪⊗≫
    whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R)) (whiskerRightIso ((hexS S' (R' ⊗ S) R).symm) (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S))) ≪⊗≫
    whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R) (cyclicShiftMirrorThetaH3Zig R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (whiskerLeftIso (𝟙 S' ⊗ₘ assocInv R' S R) (whiskerRightIso (hexS S' (R' ⊗ S) R) (assocInv (R ⊗ S') R' S))) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S)) ≪⊗≫
    Iso.refl _


/-- The letterwise mirror of `cyclicShiftThetaH3P₆` (lower module Region6fT20n). -/
def cyclicShiftMirrorThetaH3P₆ (R R' S S' : B) :
    (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≅
      assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assoc S' (R' ⊗ S) R) (whiskerRightIso ((whiskerLeftEquivCounit S' ((assocUnit R' S R).symm)).symm) ((𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S))) ≪⊗≫
    whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R)) (whiskerRightIso ((hexS S' (R' ⊗ S) R).symm) (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S))) ≪⊗≫
    whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R) (whiskerLeftIso (assocInv R S' (R' ⊗ S)) (cyclicShiftMirrorThetaH3PentFrame R R' S S')) ≪⊗≫
    whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (whiskerLeftIso (𝟙 S' ⊗ₘ assocInv R' S R) (whiskerRightIso (hexS S' (R' ⊗ S) R) (assocInv (R ⊗ S') R' S))) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S)) ≪⊗≫
    Iso.refl _


/-- The letterwise mirror of `cyclicShiftThetaH3P₇` (lower module Region6fT20n). -/
def cyclicShiftMirrorThetaH3P₇ (R R' S S' : B) :
    (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≅
      assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assoc S' (R' ⊗ S) R) (whiskerRightIso ((whiskerLeftEquivCounit S' ((assocUnit R' S R).symm)).symm) ((𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S))) ≪⊗≫
    whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (cyclicShiftMirrorThetaH3PentFrame R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R)) (whiskerRightIso (hexS S' (R' ⊗ S) R).symm (assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ≪≫ whiskerRightIso (hexS S' (R' ⊗ S) R) (assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S)) ≪⊗≫
    Iso.refl _


/-- The letterwise mirror of `cyclicShiftThetaH3P₈` (lower module Region6fT20n). -/
def cyclicShiftMirrorThetaH3P₈ (R R' S S' : B) :
    (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≅
      assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assoc S' (R' ⊗ S) R) (whiskerRightIso ((whiskerLeftEquivCounit S' ((assocUnit R' S R).symm)).symm) ((𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S))) ≪⊗≫
    whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (cyclicShiftMirrorThetaH3PentFrame R R' S S') ≪⊗≫
    Iso.refl _



/-- The letterwise mirror of `cyclicShiftThetaL3Slide` (lower module Region6fT20n). -/
def cyclicShiftMirrorThetaL3Slide (R R' S S' : B) :
    (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≅
      (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ braid ((S' ⊗ R') ⊗ S) R :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assoc S' (R' ⊗ S) R) (whiskerRightIso ((whiskerLeftEquivCounit S' ((assocUnit R' S R).symm)).symm) ((𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S))) ≪⊗≫
    whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (cyclicShiftMirrorThetaH3PentFrame R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (slideRAssocInvHexSTail R S R' S') ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S)) ≪⊗≫
    slideRAssocInvFreePost R S R' S' ≪⊗≫ Iso.refl _

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `thetaL3Slide_eq₁` (lower module Region6fT20n). -/
theorem thetaL3SlideMirror_eq₁ (R R' S S' : B) :
    whiskerRightIso (cyclicShiftMirrorThetaLCoreL3 R R' S S') ((𝟙 R ⊗ₘ assocInv S' R' S)) ≪≫ slideRAssocInvFree R S R' S' =
      (cyclicShiftMirrorThetaH3P₁ R R' S S' ≪⊗≫ whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (slideRAssocInvHexSTail R S R' S') ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S)) ≪⊗≫
      slideRAssocInvFreePost R S R' S' ≪⊗≫ Iso.refl _ : (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≅
      (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ braid ((S' ⊗ R') ⊗ S) R) := by
  rw [slideRAssocInvFree_split, slideRAssocInvHexS_split]
  unfold cyclicShiftMirrorThetaLCoreL3 slideRAssocInvFreePre slideRAssocInvHexSHead cyclicShiftMirrorThetaH3P₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `thetaH3P₁_eq_a` (lower module Region6fT20n). -/
theorem thetaH3PMirror₁_eq_a (R R' S S' : B) :
    cyclicShiftMirrorThetaH3P₁ R R' S S' = (Iso.refl _ ≪⊗≫
      whiskerRightIso (whiskerLeftIso (assoc S' (R' ⊗ S) R) (whiskerRightIso (hexS S' (R' ⊗ S) R).symm (assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S)) ≪⊗≫
      (whiskerRightIso ((assocUnit S' (R' ⊗ S) R).symm) (braid (S' ⊗ (R' ⊗ S)) R ≫ (assocInv R S' (R' ⊗ S) ≫ assoc R S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assocInv S' R' S)) ≪≫ whiskerLeftIso (𝟙 _) (whiskerLeftIso (braid (S' ⊗ (R' ⊗ S)) R) (whiskerRightIso (assocCounit R S' (R' ⊗ S)) ((𝟙 R ⊗ₘ assocInv S' R' S))))) ≪⊗≫
      whiskerRightIso (assocUnit S' (R' ⊗ S) R) (braid (S' ⊗ (R' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv S' R' S)) ≪⊗≫
      whiskerLeftIso (assoc S' (R' ⊗ S) R) (whiskerRightIso (whiskerLeftEquivCounit S' ((assocUnit R' S R).symm)).symm (assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv S' R' S))) ≪⊗≫
      whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv S' R' S)) ((assocCounit R (S' ⊗ R') S).symm) ≪⊗≫
      whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) (whiskerRightIso (whiskerRightEquivUnit ((assocCounit R S' R').symm) S) (assoc R (S' ⊗ R') S)) ≪⊗≫
      whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R' S R) ≫ assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R) (pentRev R S' R' S)) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S)) ≪⊗≫
      whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (whiskerLeftIso (𝟙 S' ⊗ₘ assocInv R' S R) (whiskerRightIso (hexS S' (R' ⊗ S) R) (assocInv (R ⊗ S') R' S))) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S)) ≪⊗≫
      Iso.refl _ : (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≅
      assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) := by
  unfold cyclicShiftMirrorThetaH3P₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory


set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `thetaH3P₂_eq_a` (lower module Region6fT20n). -/
theorem thetaH3PMirror₂_eq_a (R R' S S' : B) :
    cyclicShiftMirrorThetaH3P₂ R R' S S' = (Iso.refl _ ≪⊗≫
      whiskerRightIso (whiskerLeftIso (assoc S' (R' ⊗ S) R) (whiskerRightIso (hexS S' (R' ⊗ S) R).symm (assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S)) ≪⊗≫
      (whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ assocInv S' (R' ⊗ S) R) (whiskerLeftIso (braid (S' ⊗ (R' ⊗ S)) R) (whiskerRightIso (assocCounit R S' (R' ⊗ S)) ((𝟙 R ⊗ₘ assocInv S' R' S)))) ≪≫ whiskerRightIso ((assocUnit S' (R' ⊗ S) R).symm) (braid (S' ⊗ (R' ⊗ S)) R ≫ 𝟙 _ ≫ (𝟙 R ⊗ₘ assocInv S' R' S))) ≪⊗≫
      whiskerRightIso (assocUnit S' (R' ⊗ S) R) (braid (S' ⊗ (R' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv S' R' S)) ≪⊗≫
      whiskerLeftIso (assoc S' (R' ⊗ S) R) (whiskerRightIso (whiskerLeftEquivCounit S' ((assocUnit R' S R).symm)).symm (assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv S' R' S))) ≪⊗≫
      whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv S' R' S)) ((assocCounit R (S' ⊗ R') S).symm) ≪⊗≫
      whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) (whiskerRightIso (whiskerRightEquivUnit ((assocCounit R S' R').symm) S) (assoc R (S' ⊗ R') S)) ≪⊗≫
      whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R' S R) ≫ assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R) (pentRev R S' R' S)) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S)) ≪⊗≫
      whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (whiskerLeftIso (𝟙 S' ⊗ₘ assocInv R' S R) (whiskerRightIso (hexS S' (R' ⊗ S) R) (assocInv (R ⊗ S') R' S))) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S)) ≪⊗≫
      Iso.refl _ : (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≅
      assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) := by
  unfold cyclicShiftMirrorThetaH3P₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory


/-- The letterwise mirror of `thetaH3P₁_eq₂` (lower module Region6fT20n). -/
theorem thetaH3PMirror₁_eq₂ (R R' S S' : B) :
    cyclicShiftMirrorThetaH3P₁ R R' S S' = cyclicShiftMirrorThetaH3P₂ R R' S S' := by
  rw [thetaH3PMirror₁_eq_a, thetaH3PMirror₂_eq_a, ← whiskerIso_exchange_left_right]

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `thetaH3P₂_eq_b` (lower module Region6fT20n). -/
theorem thetaH3PMirror₂_eq_b (R R' S S' : B) :
    cyclicShiftMirrorThetaH3P₂ R R' S S' = (Iso.refl _ ≪⊗≫
      whiskerRightIso (whiskerLeftIso (assoc S' (R' ⊗ S) R) (whiskerRightIso (hexS S' (R' ⊗ S) R).symm (assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S)) ≪⊗≫
      whiskerRightIso (whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R) ((assocCounit R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S)) ≪⊗≫
      (whiskerRightIso ((assocUnit S' (R' ⊗ S) R).symm) (braid (S' ⊗ (R' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv S' R' S)) ≪≫ whiskerRightIso (assocUnit S' (R' ⊗ S) R) (braid (S' ⊗ (R' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv S' R' S))) ≪⊗≫
      whiskerLeftIso (assoc S' (R' ⊗ S) R) (whiskerRightIso (whiskerLeftEquivCounit S' ((assocUnit R' S R).symm)).symm (assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv S' R' S))) ≪⊗≫
      whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv S' R' S)) ((assocCounit R (S' ⊗ R') S).symm) ≪⊗≫
      whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) (whiskerRightIso (whiskerRightEquivUnit ((assocCounit R S' R').symm) S) (assoc R (S' ⊗ R') S)) ≪⊗≫
      whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R' S R) ≫ assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R) (pentRev R S' R' S)) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S)) ≪⊗≫
      whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (whiskerLeftIso (𝟙 S' ⊗ₘ assocInv R' S R) (whiskerRightIso (hexS S' (R' ⊗ S) R) (assocInv (R ⊗ S') R' S))) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S)) ≪⊗≫
      Iso.refl _ : (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≅
      assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) := by
  unfold cyclicShiftMirrorThetaH3P₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory


set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `thetaH3P₃_eq_b` (lower module Region6fT20n). -/
theorem thetaH3PMirror₃_eq_b (R R' S S' : B) :
    cyclicShiftMirrorThetaH3P₃ R R' S S' = (Iso.refl _ ≪⊗≫
      whiskerRightIso (whiskerLeftIso (assoc S' (R' ⊗ S) R) (whiskerRightIso (hexS S' (R' ⊗ S) R).symm (assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S)) ≪⊗≫
      whiskerRightIso (whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R) ((assocCounit R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S)) ≪⊗≫
      (Iso.refl ((assoc S' (R' ⊗ S) R ≫ assocInv S' (R' ⊗ S) R) ≫ braid (S' ⊗ (R' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv S' R' S))) ≪⊗≫
      whiskerLeftIso (assoc S' (R' ⊗ S) R) (whiskerRightIso (whiskerLeftEquivCounit S' ((assocUnit R' S R).symm)).symm (assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv S' R' S))) ≪⊗≫
      whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv S' R' S)) ((assocCounit R (S' ⊗ R') S).symm) ≪⊗≫
      whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) (whiskerRightIso (whiskerRightEquivUnit ((assocCounit R S' R').symm) S) (assoc R (S' ⊗ R') S)) ≪⊗≫
      whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R' S R) ≫ assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R) (pentRev R S' R' S)) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S)) ≪⊗≫
      whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (whiskerLeftIso (𝟙 S' ⊗ₘ assocInv R' S R) (whiskerRightIso (hexS S' (R' ⊗ S) R) (assocInv (R ⊗ S') R' S))) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S)) ≪⊗≫
      Iso.refl _ : (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≅
      assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) := by
  unfold cyclicShiftMirrorThetaH3P₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory


/-- The letterwise mirror of `thetaH3P₂_eq₃` (lower module Region6fT20n). -/
theorem thetaH3PMirror₂_eq₃ (R R' S S' : B) :
    cyclicShiftMirrorThetaH3P₂ R R' S S' = cyclicShiftMirrorThetaH3P₃ R R' S S' := by
  rw [thetaH3PMirror₂_eq_b, thetaH3PMirror₃_eq_b, whiskerRightIso_symm_self]

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `thetaH3P₃_eq_c` (lower module Region6fT20n). -/
theorem thetaH3PMirror₃_eq_c (R R' S S' : B) :
    cyclicShiftMirrorThetaH3P₃ R R' S S' = (Iso.refl _ ≪⊗≫
      whiskerLeftIso (assoc S' (R' ⊗ S) R) (whiskerLeftIso (𝟙 _) (Iso.refl _ ≪⊗≫ whiskerRightIso (hexS S' (R' ⊗ S) R).symm (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S)) ≪⊗≫ whiskerLeftIso (assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R) (whiskerRightIso (assocCounit R S' (R' ⊗ S)) ((𝟙 R ⊗ₘ assocInv S' R' S))) ≪⊗≫ Iso.refl _ : (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≅ assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R ≫ 𝟙 _ ≫ (𝟙 R ⊗ₘ assocInv S' R' S)) ≪≫ whiskerRightIso (whiskerLeftEquivCounit S' ((assocUnit R' S R).symm)).symm (assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R ≫ 𝟙 _ ≫ (𝟙 R ⊗ₘ assocInv S' R' S))) ≪⊗≫
      whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv S' R' S)) ((assocCounit R (S' ⊗ R') S).symm) ≪⊗≫
      whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) (whiskerRightIso (whiskerRightEquivUnit ((assocCounit R S' R').symm) S) (assoc R (S' ⊗ R') S)) ≪⊗≫
      whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R' S R) ≫ assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R) (pentRev R S' R' S)) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S)) ≪⊗≫
      whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (whiskerLeftIso (𝟙 S' ⊗ₘ assocInv R' S R) (whiskerRightIso (hexS S' (R' ⊗ S) R) (assocInv (R ⊗ S') R' S))) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S)) ≪⊗≫
      Iso.refl _ : (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≅
      assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) := by
  unfold cyclicShiftMirrorThetaH3P₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory


set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `thetaH3P₄_eq_c` (lower module Region6fT20n). -/
theorem thetaH3PMirror₄_eq_c (R R' S S' : B) :
    cyclicShiftMirrorThetaH3P₄ R R' S S' = (Iso.refl _ ≪⊗≫
      whiskerLeftIso (assoc S' (R' ⊗ S) R) (whiskerRightIso (whiskerLeftEquivCounit S' ((assocUnit R' S R).symm)).symm ((𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S)) ≪≫ whiskerLeftIso ((𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R)) (Iso.refl _ ≪⊗≫ whiskerRightIso (hexS S' (R' ⊗ S) R).symm (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S)) ≪⊗≫ whiskerLeftIso (assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R) (whiskerRightIso (assocCounit R S' (R' ⊗ S)) ((𝟙 R ⊗ₘ assocInv S' R' S))) ≪⊗≫ Iso.refl _ : (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≅ assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R ≫ 𝟙 _ ≫ (𝟙 R ⊗ₘ assocInv S' R' S))) ≪⊗≫
      whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv S' R' S)) ((assocCounit R (S' ⊗ R') S).symm) ≪⊗≫
      whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) (whiskerRightIso (whiskerRightEquivUnit ((assocCounit R S' R').symm) S) (assoc R (S' ⊗ R') S)) ≪⊗≫
      whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R' S R) ≫ assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R) (pentRev R S' R' S)) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S)) ≪⊗≫
      whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (whiskerLeftIso (𝟙 S' ⊗ₘ assocInv R' S R) (whiskerRightIso (hexS S' (R' ⊗ S) R) (assocInv (R ⊗ S') R' S))) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S)) ≪⊗≫
      Iso.refl _ : (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≅
      assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) := by
  unfold cyclicShiftMirrorThetaH3P₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory


/-- The letterwise mirror of `thetaH3P₃_eq₄` (lower module Region6fT20n). -/
theorem thetaH3PMirror₃_eq₄ (R R' S S' : B) :
    cyclicShiftMirrorThetaH3P₃ R R' S S' = cyclicShiftMirrorThetaH3P₄ R R' S S' := by
  rw [thetaH3PMirror₃_eq_c, thetaH3PMirror₄_eq_c, whiskerIso_exchange_left_right]

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `thetaH3P₄_eq₅` (lower module Region6fT20n). -/
theorem thetaH3PMirror₄_eq₅ (R R' S S' : B) :
    cyclicShiftMirrorThetaH3P₄ R R' S S' = cyclicShiftMirrorThetaH3P₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaH3P₄ cyclicShiftMirrorThetaH3P₅ cyclicShiftMirrorThetaH3Zig
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory


/-- The letterwise mirror of `thetaH3P₅_eq₆` (lower module Region6fT20n). -/
theorem thetaH3PMirror₅_eq₆ (R R' S S' : B) :
    cyclicShiftMirrorThetaH3P₅ R R' S S' = cyclicShiftMirrorThetaH3P₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaH3P₅ cyclicShiftMirrorThetaH3P₆
  rw [thetaH3ZigMirror_eq_pentFrame]

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `thetaH3P₆_eq_d` (lower module Region6fT20n). -/
theorem thetaH3PMirror₆_eq_d (R R' S S' : B) :
    cyclicShiftMirrorThetaH3P₆ R R' S S' = (Iso.refl _ ≪⊗≫
      whiskerLeftIso (assoc S' (R' ⊗ S) R) (whiskerRightIso ((whiskerLeftEquivCounit S' ((assocUnit R' S R).symm)).symm) ((𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S))) ≪⊗≫
      whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R)) (whiskerRightIso (hexS S' (R' ⊗ S) R).symm (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S)) ≪≫ whiskerLeftIso (assocInv S' (R' ⊗ S) R ≫ braid (S' ⊗ (R' ⊗ S)) R ≫ assocInv R S' (R' ⊗ S)) (cyclicShiftMirrorThetaH3PentFrame R R' S S')) ≪⊗≫
      whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (whiskerLeftIso (𝟙 S' ⊗ₘ assocInv R' S R) (whiskerRightIso (hexS S' (R' ⊗ S) R) (assocInv (R ⊗ S') R' S))) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S)) ≪⊗≫
      Iso.refl _ : (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≅
      assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) := by
  unfold cyclicShiftMirrorThetaH3P₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory


set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `thetaH3P₇_eq_d` (lower module Region6fT20n). -/
theorem thetaH3PMirror₇_eq_d (R R' S S' : B) :
    cyclicShiftMirrorThetaH3P₇ R R' S S' = (Iso.refl _ ≪⊗≫
      whiskerLeftIso (assoc S' (R' ⊗ S) R) (whiskerRightIso ((whiskerLeftEquivCounit S' ((assocUnit R' S R).symm)).symm) ((𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S))) ≪⊗≫
      whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R)) (whiskerLeftIso ((𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (cyclicShiftMirrorThetaH3PentFrame R R' S S') ≪≫ whiskerRightIso (hexS S' (R' ⊗ S) R).symm (assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S)) ≪⊗≫
      whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (whiskerLeftIso (𝟙 S' ⊗ₘ assocInv R' S R) (whiskerRightIso (hexS S' (R' ⊗ S) R) (assocInv (R ⊗ S') R' S))) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S)) ≪⊗≫
      Iso.refl _ : (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≅
      assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) := by
  unfold cyclicShiftMirrorThetaH3P₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory


/-- The letterwise mirror of `thetaH3P₆_eq₇` (lower module Region6fT20n). -/
theorem thetaH3PMirror₆_eq₇ (R R' S S' : B) :
    cyclicShiftMirrorThetaH3P₆ R R' S S' = cyclicShiftMirrorThetaH3P₇ R R' S S' := by
  rw [thetaH3PMirror₆_eq_d, thetaH3PMirror₇_eq_d, ← whiskerIso_exchange_left_right]

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `thetaH3P₈_eq_e` (lower module Region6fT20n). -/
theorem thetaH3PMirror₈_eq_e (R R' S S' : B) :
    cyclicShiftMirrorThetaH3P₈ R R' S S' = (Iso.refl _ ≪⊗≫
      whiskerLeftIso (assoc S' (R' ⊗ S) R) (whiskerRightIso ((whiskerLeftEquivCounit S' ((assocUnit R' S R).symm)).symm) ((𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S))) ≪⊗≫
      whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (cyclicShiftMirrorThetaH3PentFrame R R' S S') ≪⊗≫
      whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R)) (Iso.refl (((𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S)) ≪⊗≫
      Iso.refl _ : (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≅
      assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) := by
  unfold cyclicShiftMirrorThetaH3P₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory


/-- The letterwise mirror of `thetaH3P₇_eq₈` (lower module Region6fT20n). -/
theorem thetaH3PMirror₇_eq₈ (R R' S S' : B) :
    cyclicShiftMirrorThetaH3P₇ R R' S S' = cyclicShiftMirrorThetaH3P₈ R R' S S' := by
  rw [thetaH3PMirror₈_eq_e]
  unfold cyclicShiftMirrorThetaH3P₇
  rw [whiskerRightIso_symm_self]

/-- The letterwise mirror of `thetaL3Slide_eq` (lower module Region6fT20n). -/
theorem thetaL3SlideMirror_eq (R R' S S' : B) :
    whiskerRightIso (cyclicShiftMirrorThetaLCoreL3 R R' S S') ((𝟙 R ⊗ₘ assocInv S' R' S)) ≪≫ slideRAssocInvFree R S R' S' =
      cyclicShiftMirrorThetaL3Slide R R' S S' := by
  rw [thetaL3SlideMirror_eq₁, thetaH3PMirror₁_eq₂, thetaH3PMirror₂_eq₃, thetaH3PMirror₃_eq₄, thetaH3PMirror₄_eq₅, thetaH3PMirror₅_eq₆, thetaH3PMirror₆_eq₇, thetaH3PMirror₇_eq₈]
  unfold cyclicShiftMirrorThetaH3P₈ cyclicShiftMirrorThetaL3Slide
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace

