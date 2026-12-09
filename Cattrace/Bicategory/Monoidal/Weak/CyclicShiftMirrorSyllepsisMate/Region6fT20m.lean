import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT20l
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideRAssocFree

/-!
# Region 6f (mirror), Θ-half, Stage 3, part 20m — the head split for H3ᵐ: `HeadΘᵐ₁₃ = HeadAᵐ ≪≫ ThetaLRestBᵐ`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02): the mirror of CR's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20m` (md5 3715ebfb). `cyclicShiftMirrorMiddleHeadΘ₁₃` (`middleThetaMirror_head₁₃`), its split at the far move (`headThetaMirror₁₃_split`), `cyclicShiftMirrorMiddleΘ₁₇`
(`middleThetaMirror_eq_stage3c`) and the associator slide of the first part in its frame-free form (BRK-Aᵐ: `braidNatR_assocInv_symm_eq_free`,
BrickSlideRAssocFree).
A letterwise transcription (generator `BB/cs/s3/gen_region.py` on the generic mirror `gm.py`: objects reversed, `assoc ↔ assocInv`, `hexR ↔ hexS`, `hexRTgt ↔ hexSTgt`, `assocNat ↔ assocInvNat`, `whiskerNatLeft ↔ whiskerNatRight`, `tensorLeftComp S f g ↦ tensorRightComp fᵐ gᵐ S`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `braidNatSndViaBreen X Y Z ↦ braidNatFstViaBreenR Z Y X`, `cyclicShiftX ↦ cyclicShiftMirrorX` at the same `R R' S S'`; the generic slide forms keep the lower argument lists).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letterwise mirror of `cyclicShiftThetaFN1TRfar` (lower module Region6fT20m). -/
def cyclicShiftMirrorThetaFN1TRfar (R R' S S' : B) :
    ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) ≅
      (assoc (R' ⊗ S') S R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (assocNat (braid R' S') (𝟙 S) (𝟙 R)) ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S') S R) (whiskerRightIso (tensorIdRight (braid R' S') S R) ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S))) ≪⊗≫
    whiskerLeftIso ((assoc (R' ⊗ S') S R) ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R)) (whiskerRightIso (tensorIdRight (braid S' R') R S) ((assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S))) ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S') S R) (whiskerRightIso (braidInterchange R' S S' R) ((braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S))) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftThetaFN1TRkill` (lower module Region6fT20m). -/
def cyclicShiftMirrorThetaFN1TRkill (R R' S S' : B) :
    (assoc (R' ⊗ S') S R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) ≅
      braid ((R' ⊗ S') ⊗ S) R :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((assoc (R' ⊗ S') S R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R)) (whiskerRightIso (whiskerRightEquivCounit (syllepsis R' S') (R ⊗ S)) ((assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S))) ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S') S R) (whiskerRightIso (hexS (R' ⊗ S') S R).symm (assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso ((assoc (R' ⊗ S') S R) ≫ (assocInv (R' ⊗ S') S R) ≫ braid ((R' ⊗ S') ⊗ S) R) (assocCounit R (R' ⊗ S') S) ≪⊗≫
    whiskerRightIso ((assocUnit (R' ⊗ S') S R).symm) (braid ((R' ⊗ S') ⊗ S) R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `thetaFN1TR_split` (lower module Region6fT20m). -/
theorem thetaFN1TRMirror_split (R R' S S' : B) :
    cyclicShiftMirrorThetaFN1TR R R' S S' = cyclicShiftMirrorThetaFN1TRfar R R' S S' ≪≫ cyclicShiftMirrorThetaFN1TRkill R R' S S' := by
  unfold cyclicShiftMirrorThetaFN1TR cyclicShiftMirrorThetaFN1TRfar cyclicShiftMirrorThetaFN1TRkill
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The letterwise mirror of `thetaFN1R_split` (lower module Region6fT20m). -/
theorem thetaFN1RMirror_split (R R' S S' : B) :
    cyclicShiftMirrorThetaFN1R R R' S S' = cyclicShiftMirrorThetaFN1Pre R R' S S' ≪≫ cyclicShiftMirrorThetaFN1TRfar R R' S S' ≪≫ cyclicShiftMirrorThetaFN1TRkill R R' S S' := by
  unfold cyclicShiftMirrorThetaFN1R
  rw [thetaFN1TRMirror_split]

/-- The letterwise mirror of `cyclicShiftThetaLRestA` (lower module Region6fT20m). -/
def cyclicShiftMirrorThetaLRestA (R R' S S' : B) :
    (assocInv (R' ⊗ S) S' R ≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) ≫ braid (S' ⊗ (R' ⊗ S)) R ≫ ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≫ ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc (R' ⊗ S') S R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) (whiskerRightIso (braidNat (assocInv S' R' S) (𝟙 R)).symm ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerRightEquivCounit ((assocUnit S' R' S).symm) R) (braid ((S' ⊗ R') ⊗ S) R ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaFN1Pre R R' S S' ≪≫ cyclicShiftMirrorThetaFN1TRfar R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftThetaLRestB` (lower module Region6fT20m). -/
def cyclicShiftMirrorThetaLRestB (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc (R' ⊗ S') S R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') ≅
      cyclicShiftMirrorMid S S' R R' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaFN1TRkill R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (braidNat (assoc R' S' S) (𝟙 R)).symm ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (slideRWhiskerLeftFreeBreenI R S S' R').symm ((𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R)) (whiskerRightIso (braidNat (assocInv R' S S') (𝟙 R)).symm ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerRightEquivCounit (assocCounit R' S' S) R) (((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S) ⊗ S') R ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R' (syllepsis S S')) R) ((assocInv R' S S' ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S) ⊗ S') R ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (whiskerRightEquivCounit ((assocUnit R' S S').symm) R) (braid ((R' ⊗ S) ⊗ S') R ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 2000000 in
/-- The letterwise mirror of `thetaLRest₁₀_split` (lower module Region6fT20m). -/
theorem thetaLRestMirror₁₀_split (R R' S S' : B) :
    cyclicShiftMirrorThetaLRest₁₀ R R' S S' = cyclicShiftMirrorThetaLRestA R R' S S' ≪≫ cyclicShiftMirrorThetaLRestB R R' S S' := by
  unfold cyclicShiftMirrorThetaLRest₁₀ cyclicShiftMirrorThetaLRestA cyclicShiftMirrorThetaLRestB
  rw [thetaFN1RMirror_split]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The letterwise mirror of `cyclicShiftMiddleHeadΘ₁₃` (lower module Region6fT20m). -/
def cyclicShiftMirrorMiddleHeadΘ₁₃ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀Θ R R' S S' ≅ cyclicShiftMirrorMid S S' R R' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) (whiskerLeftIso (assocInv (S' ⊗ R) R' S) (whiskerRightIso (whiskerLeftIso (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) (cyclicShiftMirrorPBrickPFrame S S' R R').symm) (assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaPSideLeftF R R' S S') (((𝟙 R ⊗ₘ assocInv S' R' S) ≫ ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ≫ (𝟙 R ⊗ₘ assocInv R' S S')) ≫ ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaLRest₁₀ R R' S S' ≪⊗≫ Iso.refl _

/-- The letterwise mirror of `middleΘ_head₁₃` (lower module Region6fT20m). -/
theorem middleThetaMirror_head₁₃ (R R' S S' : B) :
    cyclicShiftMirrorMiddleHeadΘ₁₂ R R' S S' = cyclicShiftMirrorMiddleHeadΘ₁₃ R R' S S' := by
  unfold cyclicShiftMirrorMiddleHeadΘ₁₂ cyclicShiftMirrorMiddleHeadΘ₁₃
  rw [thetaLRestMirror₈_eq₉, thetaLRestMirror₉_eq₁₀]

/-- The letterwise mirror of `cyclicShiftThetaHeadA` (lower module Region6fT20m). -/
def cyclicShiftMirrorThetaHeadA (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀Θ R R' S S' ≅ assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc (R' ⊗ S') S R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) (whiskerLeftIso (assocInv (S' ⊗ R) R' S) (whiskerRightIso (whiskerLeftIso (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) (cyclicShiftMirrorPBrickPFrame S S' R R').symm) (assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaPSideLeftF R R' S S') (((𝟙 R ⊗ₘ assocInv S' R' S) ≫ ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ≫ (𝟙 R ⊗ₘ assocInv R' S S')) ≫ ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaLRestA R R' S S' ≪⊗≫ Iso.refl _

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `headΘ₁₃_split` (lower module Region6fT20m). -/
theorem headThetaMirror₁₃_split (R R' S S' : B) :
    cyclicShiftMirrorMiddleHeadΘ₁₃ R R' S S' = cyclicShiftMirrorThetaHeadA R R' S S' ≪≫ cyclicShiftMirrorThetaLRestB R R' S S' := by
  unfold cyclicShiftMirrorMiddleHeadΘ₁₃ cyclicShiftMirrorThetaHeadA
  rw [thetaLRestMirror₁₀_split]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The letterwise mirror of `cyclicShiftMiddleΘ₁₇` (lower module Region6fT20m). -/
def cyclicShiftMirrorMiddleΘ₁₇ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀Θ R R' S S' ≅ cyclicShiftMirrorOpenWord₅Θ R R' S S' :=
  cyclicShiftMirrorMiddleHeadΘ₁₃ R R' S S' ≪≫ cyclicShiftMirrorMiddleTailΘ₁₂ R R' S S'

/-- The letterwise mirror of `middleΘ_eq₁₇` (lower module Region6fT20m). -/
theorem middleThetaMirror_eq₁₇ (R R' S S' : B) :
    cyclicShiftMirrorMiddleΘ₁₆ R R' S S' = cyclicShiftMirrorMiddleΘ₁₇ R R' S S' := by
  unfold cyclicShiftMirrorMiddleΘ₁₆ cyclicShiftMirrorMiddleΘ₁₇
  rw [middleThetaMirror_head₁₃]

/-- The letterwise mirror of `middleΘ_eq_stage3c` (lower module Region6fT20m). -/
theorem middleThetaMirror_eq_stage3c (R R' S S' : B) :
    cyclicShiftMirrorMiddleΘ R R' S S' = cyclicShiftMirrorMiddleΘ₁₇ R R' S S' := by
  rw [middleThetaMirror_eq_stage3b, middleThetaMirror_eq₁₇]

/-- The letterwise mirror of `cyclicShiftThetaLRestA'` (lower module Region6fT20m). -/
def cyclicShiftMirrorThetaLRestA' (R R' S S' : B) :
    (assocInv (R' ⊗ S) S' R ≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) ≫ braid (S' ⊗ (R' ⊗ S)) R ≫ ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≫ ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc (R' ⊗ S') S R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) (whiskerRightIso (slideRAssocInvFree R S R' S') ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerRightEquivCounit ((assocUnit S' R' S).symm) R) (braid ((S' ⊗ R') ⊗ S) R ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaFN1Pre R R' S S' ≪≫ cyclicShiftMirrorThetaFN1TRfar R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `thetaLRestA_eq_A'` (lower module Region6fT20m). -/
theorem thetaLRestAMirror_eq_A' (R R' S S' : B) :
    cyclicShiftMirrorThetaLRestA R R' S S' = cyclicShiftMirrorThetaLRestA' R R' S S' := by
  unfold cyclicShiftMirrorThetaLRestA cyclicShiftMirrorThetaLRestA'
  rw [braidNatR_assocInv_symm_eq_free]

/-- The letterwise mirror of `cyclicShiftThetaHeadA'` (lower module Region6fT20m). -/
def cyclicShiftMirrorThetaHeadA' (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀Θ R R' S S' ≅ assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc (R' ⊗ S') S R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) (whiskerLeftIso (assocInv (S' ⊗ R) R' S) (whiskerRightIso (whiskerLeftIso (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) (cyclicShiftMirrorPBrickPFrame S S' R R').symm) (assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaPSideLeftF R R' S S') (((𝟙 R ⊗ₘ assocInv S' R' S) ≫ ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ≫ (𝟙 R ⊗ₘ assocInv R' S S')) ≫ ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaLRestA' R R' S S' ≪⊗≫ Iso.refl _

/-- The letterwise mirror of `thetaHeadA_eq_A'` (lower module Region6fT20m). -/
theorem thetaHeadAMirror_eq_A' (R R' S S' : B) :
    cyclicShiftMirrorThetaHeadA R R' S S' = cyclicShiftMirrorThetaHeadA' R R' S S' := by
  unfold cyclicShiftMirrorThetaHeadA cyclicShiftMirrorThetaHeadA'
  rw [thetaLRestAMirror_eq_A']

end BraidedMonoidalBicategory
end Cattrace

