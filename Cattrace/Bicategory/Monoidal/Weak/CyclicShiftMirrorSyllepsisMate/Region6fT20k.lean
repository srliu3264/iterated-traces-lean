import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT20e
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20g
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillInterchange
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT20j

/-!
# Region 6f (mirror), Θ-half, Stage 3, part 20k — H2ᵐ (FN#1ᵐ): the first letter slide and the kill by BRK-N's other route

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02): the mirror of CR's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20k` (md5 aad7e639). The first letter slide of the mirror head (far move, then the kill `ν_{R',S'}` under `(− ⊗ S) ⊗ R`) is rewritten by BRK-N — LA's generic brick, cited:
the mirror uses its LEFT-factor form `braid_kill_through_interchange_left_eq` where CR uses the right-factor form, sides exchanged — between the frame
steps `cyclicShiftMirrorThetaFN1TLa–d`, `TRa–d`, `Lam₁–₁₃` (the nested-counit lemma is CR's `whiskerRightEquivCounit_nested_eq`, Region6fT20g, cited; the
mate step is (M)ᵐ `assocNat_symm_unit_eq`, Region6fT20jᵐ). Result: `thetaFN1Mirror_eq`.
A letterwise transcription (generator `BB/cs/s3/gen_region.py` on the generic mirror `gm.py`: objects reversed, `assoc ↔ assocInv`, `hexR ↔ hexS`, `hexRTgt ↔ hexSTgt`, `assocNat ↔ assocInvNat`, `whiskerNatLeft ↔ whiskerNatRight`, `tensorLeftComp S f g ↦ tensorRightComp fᵐ gᵐ S`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `braidNatSndViaBreen X Y Z ↦ braidNatFstViaBreenR Z Y X`, `cyclicShiftX ↦ cyclicShiftMirrorX` at the same `R R' S S'`; the generic slide forms keep the lower argument lists).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letterwise mirror of `cyclicShiftThetaFN1L` (lower module Region6fT20k). -/
def cyclicShiftMirrorThetaFN1L (R R' S S' : B) :
    ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ braid ((S' ⊗ R') ⊗ S) R ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      braid ((R' ⊗ S') ⊗ S) R :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) (slideRWhiskerRightFreeBreenI R S R' S').symm ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis R' S') S) R) (braid ((R' ⊗ S') ⊗ S) R) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftThetaFN1Pre` (lower module Region6fT20k). -/
def cyclicShiftMirrorThetaFN1Pre (R R' S S' : B) :
    ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ braid ((S' ⊗ R') ⊗ S) R ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) (whiskerRightIso (assocUnit (S' ⊗ R') S R) (braid ((S' ⊗ R') ⊗ S) R ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (assocInv (S' ⊗ R') S R) ≫ braid ((S' ⊗ R') ⊗ S) R ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ((assocCounit R (R' ⊗ S') S).symm) ≪⊗≫
    whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (assocInv (S' ⊗ R') S R) ≫ braid ((S' ⊗ R') ⊗ S) R) (whiskerRightIso (assocInvNat (𝟙 R) (braid S' R') (𝟙 S)) (assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R)) (whiskerRightIso (hexS (S' ⊗ R') S R) (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S))) ≪⊗≫
    whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (assocInv (S' ⊗ R') R S)) (whiskerRightIso (whiskerNatRight (braidNatFstViaBreenR S' R' R) (𝟙 S)).symm (assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R)) (whiskerRightIso (assocInvNat (braid S' R') (𝟙 R) (𝟙 S)).symm ((braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S))) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftThetaFN1TL` (lower module Region6fT20k). -/
def cyclicShiftMirrorThetaFN1TL (R R' S S' : B) :
    ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) ≅
      braid ((R' ⊗ S') ⊗ S) R :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R)) (whiskerRightIso (tensorIdRight (braid S' R') R S) ((assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S))) ≪⊗≫
    whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R)) (whiskerRightIso ((braidInterchange S' S R' R).symm) ((assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S))) ≪⊗≫
    whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R)) (whiskerRightIso (tensorIdRight (braid S' R') S R).symm ((𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S))) ≪⊗≫
    whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (braid S' R' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R))) (whiskerRightIso (hexS (R' ⊗ S') S R).symm (assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R)) (whiskerRightIso (assocInvNat (braid S' R') (𝟙 S) (𝟙 R)) (braid ((R' ⊗ S') ⊗ S) R ≫ (assocInv R (R' ⊗ S') S) ≫ (assoc R (R' ⊗ S') S))) ≪⊗≫
    whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (assocInv (S' ⊗ R') S R) ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S') ⊗ S) R) (assocCounit R (R' ⊗ S') S) ≪⊗≫
    whiskerLeftIso ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) (whiskerRightIso ((assocUnit (S' ⊗ R') S R).symm) (((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S') ⊗ S) R)) ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis R' S') S) R) (braid ((R' ⊗ S') ⊗ S) R) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftThetaFN1TR` (lower module Region6fT20k). -/
def cyclicShiftMirrorThetaFN1TR (R R' S S' : B) :
    ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) ≅
      braid ((R' ⊗ S') ⊗ S) R :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (assocNat (braid R' S') (𝟙 S) (𝟙 R)) ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S') S R) (whiskerRightIso (tensorIdRight (braid R' S') S R) ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S))) ≪⊗≫
    whiskerLeftIso ((assoc (R' ⊗ S') S R) ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R)) (whiskerRightIso (tensorIdRight (braid S' R') R S) ((assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S))) ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S') S R) (whiskerRightIso (Iso.refl _ ≪⊗≫ whiskerRightIso (braidInterchange R' S S' R) (braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≪⊗≫ whiskerLeftIso (𝟙 (R' ⊗ S') ⊗ₘ braid S R) (whiskerRightEquivCounit (syllepsis R' S') (R ⊗ S)) ≪⊗≫ Iso.refl _ : (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≅ (𝟙 (R' ⊗ S') ⊗ₘ braid S R)) ((assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S))) ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S') S R) (whiskerRightIso (hexS (R' ⊗ S') S R).symm (assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso ((assoc (R' ⊗ S') S R) ≫ (assocInv (R' ⊗ S') S R) ≫ braid ((R' ⊗ S') ⊗ S) R) (assocCounit R (R' ⊗ S') S) ≪⊗≫
    whiskerRightIso ((assocUnit (R' ⊗ S') S R).symm) (braid ((R' ⊗ S') ⊗ S) R) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftThetaFN1R` (lower module Region6fT20k). -/
def cyclicShiftMirrorThetaFN1R (R R' S S' : B) :
    ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ braid ((S' ⊗ R') ⊗ S) R ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      braid ((R' ⊗ S') ⊗ S) R :=
  cyclicShiftMirrorThetaFN1Pre R R' S S' ≪≫ cyclicShiftMirrorThetaFN1TR R R' S S'

/-- The letterwise mirror of `cyclicShiftThetaFN1TR'` (lower module Region6fT20k). -/
def cyclicShiftMirrorThetaFN1TR' (R R' S S' : B) :
    ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) ≅
      braid ((R' ⊗ S') ⊗ S) R :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (assocNat (braid R' S') (𝟙 S) (𝟙 R)) ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S') S R) (whiskerRightIso (tensorIdRight (braid R' S') S R) ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S))) ≪⊗≫
    whiskerLeftIso ((assoc (R' ⊗ S') S R) ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R)) (whiskerRightIso (tensorIdRight (braid S' R') R S) ((assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S))) ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S') S R) (whiskerRightIso (Iso.refl _ ≪⊗≫ whiskerLeftIso (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ((braidInterchange S' S R' R).symm) ≪⊗≫ whiskerRightIso (whiskerRightEquivCounit (syllepsis R' S') (S ⊗ R)) (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≪⊗≫ Iso.refl _ : (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≅ (𝟙 (R' ⊗ S') ⊗ₘ braid S R)) ((assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S))) ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S') S R) (whiskerRightIso (hexS (R' ⊗ S') S R).symm (assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso ((assoc (R' ⊗ S') S R) ≫ (assocInv (R' ⊗ S') S R) ≫ braid ((R' ⊗ S') ⊗ S) R) (assocCounit R (R' ⊗ S') S) ≪⊗≫
    whiskerRightIso ((assocUnit (R' ⊗ S') S R).symm) (braid ((R' ⊗ S') ⊗ S) R) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `thetaFN1TR_eq_TR'` (lower module Region6fT20k). -/
theorem thetaFN1TRMirror_eq_TR' (R R' S S' : B) :
    cyclicShiftMirrorThetaFN1TR R R' S S' = cyclicShiftMirrorThetaFN1TR' R R' S S' := by
  unfold cyclicShiftMirrorThetaFN1TR cyclicShiftMirrorThetaFN1TR'
  rw [braid_kill_through_interchange_left_eq]

set_option maxHeartbeats 2000000 in
/-- The letterwise mirror of `thetaFN1L_eq_pre_TL` (lower module Region6fT20k). -/
theorem thetaFN1LMirror_eq_pre_TL (R R' S S' : B) :
    cyclicShiftMirrorThetaFN1L R R' S S' = cyclicShiftMirrorThetaFN1Pre R R' S S' ≪≫ cyclicShiftMirrorThetaFN1TL R R' S S' := by
  unfold cyclicShiftMirrorThetaFN1L cyclicShiftMirrorThetaFN1Pre cyclicShiftMirrorThetaFN1TL slideRWhiskerRightFreeBreenI slideRWhiskerRightHexSBreenI
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The letterwise mirror of `cyclicShiftThetaFN1LamL` (lower module Region6fT20k). -/
def cyclicShiftMirrorThetaFN1LamL (R R' S S' : B) :
    ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (braid S' R' ⊗ₘ 𝟙 (S ⊗ R)) ≫ (assocInv (R' ⊗ S') S R) ≅
      𝟙 (((R' ⊗ S') ⊗ S) ⊗ R) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R)) (whiskerRightIso (tensorIdRight (braid S' R') S R).symm (assocInv (R' ⊗ S') S R)) ≪⊗≫
    whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R)) (assocInvNat (braid S' R') (𝟙 S) (𝟙 R)) ≪⊗≫
    whiskerLeftIso ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) (whiskerRightIso ((assocUnit (S' ⊗ R') S R).symm) ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ≪⊗≫
    (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis R' S') S) R) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftThetaFN1LamR` (lower module Region6fT20k). -/
def cyclicShiftMirrorThetaFN1LamR (R R' S S' : B) :
    ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (braid S' R' ⊗ₘ 𝟙 (S ⊗ R)) ≫ (assocInv (R' ⊗ S') S R) ≅
      𝟙 (((R' ⊗ S') ⊗ S) ⊗ R) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (assocNat (braid R' S') (𝟙 S) (𝟙 R)) ((braid S' R' ⊗ₘ 𝟙 (S ⊗ R)) ≫ (assocInv (R' ⊗ S') S R)) ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S') S R) (whiskerRightIso (tensorIdRight (braid R' S') S R) ((braid S' R' ⊗ₘ 𝟙 (S ⊗ R)) ≫ (assocInv (R' ⊗ S') S R))) ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S') S R) (whiskerRightIso (whiskerRightEquivCounit (syllepsis R' S') (S ⊗ R)) (assocInv (R' ⊗ S') S R)) ≪⊗≫
    (assocUnit (R' ⊗ S') S R).symm ≪⊗≫ Iso.refl _

/-- The letterwise mirror of `cyclicShiftThetaFN1TLa` (lower module Region6fT20k). -/
def cyclicShiftMirrorThetaFN1TLa (R R' S S' : B) :
    ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) ≅
      (braid ((R' ⊗ S') ⊗ S) R) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R)) (whiskerRightIso (tensorIdRight (braid S' R') R S) ((assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S))) ≪⊗≫
    whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R)) (whiskerRightIso ((braidInterchange S' S R' R).symm) ((assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S))) ≪⊗≫
    whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R)) (whiskerRightIso (tensorIdRight (braid S' R') S R).symm (((𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S)) ≫ (assoc R (R' ⊗ S') S)) ≪≫ whiskerLeftIso (braid S' R' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R)) (whiskerRightIso (hexS (R' ⊗ S') S R).symm (assoc R (R' ⊗ S') S))) ≪⊗≫
    whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R)) (whiskerRightIso (assocInvNat (braid S' R') (𝟙 S) (𝟙 R)) ((braid ((R' ⊗ S') ⊗ S) R) ≫ (assocInv R (R' ⊗ S') S) ≫ (assoc R (R' ⊗ S') S))) ≪⊗≫
    whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (assocInv (S' ⊗ R') S R) ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (braid ((R' ⊗ S') ⊗ S) R)) (assocCounit R (R' ⊗ S') S) ≪⊗≫
    whiskerLeftIso ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) (whiskerRightIso ((assocUnit (S' ⊗ R') S R).symm) (((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (braid ((R' ⊗ S') ⊗ S) R))) ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis R' S') S) R) (braid ((R' ⊗ S') ⊗ S) R) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftThetaFN1TLb` (lower module Region6fT20k). -/
def cyclicShiftMirrorThetaFN1TLb (R R' S S' : B) :
    ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) ≅
      (braid ((R' ⊗ S') ⊗ S) R) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R)) (whiskerRightIso (tensorIdRight (braid S' R') R S) ((assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S))) ≪⊗≫
    whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R)) (whiskerRightIso ((braidInterchange S' S R' R).symm) ((assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S))) ≪⊗≫
    whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R)) (whiskerLeftIso (braid S' R' ⊗ₘ 𝟙 (S ⊗ R)) (whiskerRightIso (hexS (R' ⊗ S') S R).symm (assoc R (R' ⊗ S') S)) ≪≫ whiskerRightIso (tensorIdRight (braid S' R') S R).symm (((assocInv (R' ⊗ S') S R) ≫ (braid ((R' ⊗ S') ⊗ S) R) ≫ (assocInv R (R' ⊗ S') S)) ≫ (assoc R (R' ⊗ S') S))) ≪⊗≫
    whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R)) (whiskerRightIso (assocInvNat (braid S' R') (𝟙 S) (𝟙 R)) ((braid ((R' ⊗ S') ⊗ S) R) ≫ (assocInv R (R' ⊗ S') S) ≫ (assoc R (R' ⊗ S') S))) ≪⊗≫
    whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (assocInv (S' ⊗ R') S R) ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (braid ((R' ⊗ S') ⊗ S) R)) (assocCounit R (R' ⊗ S') S) ≪⊗≫
    whiskerLeftIso ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) (whiskerRightIso ((assocUnit (S' ⊗ R') S R).symm) (((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (braid ((R' ⊗ S') ⊗ S) R))) ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis R' S') S) R) (braid ((R' ⊗ S') ⊗ S) R) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftThetaFN1TLc` (lower module Region6fT20k). -/
def cyclicShiftMirrorThetaFN1TLc (R R' S S' : B) :
    ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) ≅
      (braid ((R' ⊗ S') ⊗ S) R) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R)) (whiskerRightIso (tensorIdRight (braid S' R') R S) ((assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S))) ≪⊗≫
    whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R)) (whiskerRightIso ((braidInterchange S' S R' R).symm) ((assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S))) ≪⊗≫
    whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (braid S' R' ⊗ₘ 𝟙 (S ⊗ R))) (whiskerRightIso (hexS (R' ⊗ S') S R).symm (assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R)) (whiskerRightIso (Iso.refl _ ≪⊗≫ whiskerRightIso (tensorIdRight (braid S' R') S R).symm (assocInv (R' ⊗ S') S R) ≪⊗≫ assocInvNat (braid S' R') (𝟙 S) (𝟙 R) ≪⊗≫ Iso.refl _ : (braid S' R' ⊗ₘ 𝟙 (S ⊗ R)) ≫ (assocInv (R' ⊗ S') S R) ≅ (assocInv (S' ⊗ R') S R) ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ((braid ((R' ⊗ S') ⊗ S) R) ≫ ((assocInv R (R' ⊗ S') S) ≫ (assoc R (R' ⊗ S') S))) ≪≫ whiskerLeftIso ((assocInv (S' ⊗ R') S R) ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) (whiskerLeftIso (braid ((R' ⊗ S') ⊗ S) R) (assocCounit R (R' ⊗ S') S))) ≪⊗≫
    whiskerLeftIso ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) (whiskerRightIso ((assocUnit (S' ⊗ R') S R).symm) (((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (braid ((R' ⊗ S') ⊗ S) R))) ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis R' S') S) R) (braid ((R' ⊗ S') ⊗ S) R) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftThetaFN1TLd` (lower module Region6fT20k). -/
def cyclicShiftMirrorThetaFN1TLd (R R' S S' : B) :
    ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) ≅
      (braid ((R' ⊗ S') ⊗ S) R) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R)) (whiskerRightIso (tensorIdRight (braid S' R') R S) ((assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S))) ≪⊗≫
    whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R)) (whiskerRightIso ((braidInterchange S' S R' R).symm) ((assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S))) ≪⊗≫
    whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (braid S' R' ⊗ₘ 𝟙 (S ⊗ R))) (whiskerRightIso (hexS (R' ⊗ S') S R).symm (assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R)) (whiskerLeftIso ((braid S' R' ⊗ₘ 𝟙 (S ⊗ R)) ≫ (assocInv (R' ⊗ S') S R)) (whiskerLeftIso (braid ((R' ⊗ S') ⊗ S) R) (assocCounit R (R' ⊗ S') S)) ≪≫ whiskerRightIso (Iso.refl _ ≪⊗≫ whiskerRightIso (tensorIdRight (braid S' R') S R).symm (assocInv (R' ⊗ S') S R) ≪⊗≫ assocInvNat (braid S' R') (𝟙 S) (𝟙 R) ≪⊗≫ Iso.refl _ : (braid S' R' ⊗ₘ 𝟙 (S ⊗ R)) ≫ (assocInv (R' ⊗ S') S R) ≅ (assocInv (S' ⊗ R') S R) ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ((braid ((R' ⊗ S') ⊗ S) R) ≫ 𝟙 _)) ≪⊗≫
    whiskerLeftIso ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) (whiskerRightIso ((assocUnit (S' ⊗ R') S R).symm) (((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (braid ((R' ⊗ S') ⊗ S) R))) ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis R' S') S) R) (braid ((R' ⊗ S') ⊗ S) R) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftThetaFN1G₄T` (lower module Region6fT20k). -/
def cyclicShiftMirrorThetaFN1G₄T (R R' S S' : B) :
    ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) ≅
      (braid ((R' ⊗ S') ⊗ S) R) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R)) (whiskerRightIso (tensorIdRight (braid S' R') R S) ((assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S))) ≪⊗≫
    whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R)) (whiskerRightIso ((braidInterchange S' S R' R).symm) ((assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S))) ≪⊗≫
    whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (braid S' R' ⊗ₘ 𝟙 (S ⊗ R))) (whiskerRightIso (hexS (R' ⊗ S') S R).symm (assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (braid S' R' ⊗ₘ 𝟙 (S ⊗ R)) ≫ (assocInv (R' ⊗ S') S R) ≫ (braid ((R' ⊗ S') ⊗ S) R)) (assocCounit R (R' ⊗ S') S) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaFN1LamL R R' S S') (braid ((R' ⊗ S') ⊗ S) R) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftThetaFN1TRa` (lower module Region6fT20k). -/
def cyclicShiftMirrorThetaFN1TRa (R R' S S' : B) :
    ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) ≅
      (braid ((R' ⊗ S') ⊗ S) R) :=
  Iso.refl _ ≪⊗≫ (whiskerRightIso (assocNat (braid R' S') (𝟙 S) (𝟙 R) ≪≫ whiskerLeftIso (assoc (R' ⊗ S') S R) (tensorIdRight (braid R' S') S R)) ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S)) ≪≫ whiskerLeftIso ((assoc (R' ⊗ S') S R) ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R))) (Iso.refl _ ≪⊗≫ whiskerLeftIso (𝟙 (S' ⊗ R') ⊗ₘ braid S R) (whiskerRightIso (tensorIdRight (braid S' R') R S) ((assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S))) ≪⊗≫ whiskerRightIso ((braidInterchange S' S R' R).symm) ((assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S)) ≪⊗≫ Iso.refl _ : (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) ≅ (braid S' R' ⊗ₘ 𝟙 (S ⊗ R)) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S))) ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S') S R) (whiskerRightIso (whiskerRightEquivCounit (syllepsis R' S') (S ⊗ R)) ((𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S))) ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S') S R) (whiskerRightIso (hexS (R' ⊗ S') S R).symm (assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso ((assoc (R' ⊗ S') S R) ≫ (assocInv (R' ⊗ S') S R) ≫ (braid ((R' ⊗ S') ⊗ S) R)) (assocCounit R (R' ⊗ S') S) ≪⊗≫
    whiskerRightIso ((assocUnit (R' ⊗ S') S R).symm) (braid ((R' ⊗ S') ⊗ S) R) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftThetaFN1TRb` (lower module Region6fT20k). -/
def cyclicShiftMirrorThetaFN1TRb (R R' S S' : B) :
    ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) ≅
      (braid ((R' ⊗ S') ⊗ S) R) :=
  Iso.refl _ ≪⊗≫ (whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R)) (Iso.refl _ ≪⊗≫ whiskerLeftIso (𝟙 (S' ⊗ R') ⊗ₘ braid S R) (whiskerRightIso (tensorIdRight (braid S' R') R S) ((assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S))) ≪⊗≫ whiskerRightIso ((braidInterchange S' S R' R).symm) ((assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S)) ≪⊗≫ Iso.refl _ : (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) ≅ (braid S' R' ⊗ₘ 𝟙 (S ⊗ R)) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S)) ≪≫ whiskerRightIso (assocNat (braid R' S') (𝟙 S) (𝟙 R) ≪≫ whiskerLeftIso (assoc (R' ⊗ S') S R) (tensorIdRight (braid R' S') S R)) ((braid S' R' ⊗ₘ 𝟙 (S ⊗ R)) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S))) ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S') S R) (whiskerRightIso (whiskerRightEquivCounit (syllepsis R' S') (S ⊗ R)) ((𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S))) ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S') S R) (whiskerRightIso (hexS (R' ⊗ S') S R).symm (assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso ((assoc (R' ⊗ S') S R) ≫ (assocInv (R' ⊗ S') S R) ≫ (braid ((R' ⊗ S') ⊗ S) R)) (assocCounit R (R' ⊗ S') S) ≪⊗≫
    whiskerRightIso ((assocUnit (R' ⊗ S') S R).symm) (braid ((R' ⊗ S') ⊗ S) R) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftThetaFN1TRc` (lower module Region6fT20k). -/
def cyclicShiftMirrorThetaFN1TRc (R R' S S' : B) :
    ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) ≅
      (braid ((R' ⊗ S') ⊗ S) R) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R)) (Iso.refl _ ≪⊗≫
    whiskerLeftIso (𝟙 (S' ⊗ R') ⊗ₘ braid S R) (whiskerRightIso (tensorIdRight (braid S' R') R S) ((assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S))) ≪⊗≫
    whiskerRightIso ((braidInterchange S' S R' R).symm) ((assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S)) ≪⊗≫
    Iso.refl _ : (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) ≅
    (braid S' R' ⊗ₘ 𝟙 (S ⊗ R)) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S)) ≪⊗≫
    (whiskerRightIso (Iso.refl _ ≪⊗≫ whiskerRightIso (assocNat (braid R' S') (𝟙 S) (𝟙 R) ≪≫ whiskerLeftIso (assoc (R' ⊗ S') S R) (tensorIdRight (braid R' S') S R)) (braid S' R' ⊗ₘ 𝟙 (S ⊗ R)) ≪⊗≫ whiskerLeftIso (assoc (R' ⊗ S') S R) (whiskerRightEquivCounit (syllepsis R' S') (S ⊗ R)) ≪⊗≫ Iso.refl _ : ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (braid S' R' ⊗ₘ 𝟙 (S ⊗ R)) ≅ (assoc (R' ⊗ S') S R)) ((𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S)) ≪≫ whiskerLeftIso (assoc (R' ⊗ S') S R) (Iso.refl _ ≪⊗≫ whiskerRightIso (hexS (R' ⊗ S') S R).symm (assoc R (R' ⊗ S') S) ≪⊗≫ whiskerLeftIso ((assocInv (R' ⊗ S') S R) ≫ (braid ((R' ⊗ S') ⊗ S) R)) (assocCounit R (R' ⊗ S') S) ≪⊗≫ Iso.refl _ : (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) ≅ (assocInv (R' ⊗ S') S R) ≫ (braid ((R' ⊗ S') ⊗ S) R))) ≪⊗≫
    whiskerRightIso ((assocUnit (R' ⊗ S') S R).symm) (braid ((R' ⊗ S') ⊗ S) R) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftThetaFN1TRd` (lower module Region6fT20k). -/
def cyclicShiftMirrorThetaFN1TRd (R R' S S' : B) :
    ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) ≅
      (braid ((R' ⊗ S') ⊗ S) R) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R)) (Iso.refl _ ≪⊗≫
    whiskerLeftIso (𝟙 (S' ⊗ R') ⊗ₘ braid S R) (whiskerRightIso (tensorIdRight (braid S' R') R S) ((assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S))) ≪⊗≫
    whiskerRightIso ((braidInterchange S' S R' R).symm) ((assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S)) ≪⊗≫
    Iso.refl _ : (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) ≅
    (braid S' R' ⊗ₘ 𝟙 (S ⊗ R)) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S)) ≪⊗≫
    (whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (braid S' R' ⊗ₘ 𝟙 (S ⊗ R))) (Iso.refl _ ≪⊗≫ whiskerRightIso (hexS (R' ⊗ S') S R).symm (assoc R (R' ⊗ S') S) ≪⊗≫ whiskerLeftIso ((assocInv (R' ⊗ S') S R) ≫ (braid ((R' ⊗ S') ⊗ S) R)) (assocCounit R (R' ⊗ S') S) ≪⊗≫ Iso.refl _ : (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) ≅ (assocInv (R' ⊗ S') S R) ≫ (braid ((R' ⊗ S') ⊗ S) R)) ≪≫ whiskerRightIso (Iso.refl _ ≪⊗≫ whiskerRightIso (assocNat (braid R' S') (𝟙 S) (𝟙 R) ≪≫ whiskerLeftIso (assoc (R' ⊗ S') S R) (tensorIdRight (braid R' S') S R)) (braid S' R' ⊗ₘ 𝟙 (S ⊗ R)) ≪⊗≫ whiskerLeftIso (assoc (R' ⊗ S') S R) (whiskerRightEquivCounit (syllepsis R' S') (S ⊗ R)) ≪⊗≫ Iso.refl _ : ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (braid S' R' ⊗ₘ 𝟙 (S ⊗ R)) ≅ (assoc (R' ⊗ S') S R)) ((assocInv (R' ⊗ S') S R) ≫ (braid ((R' ⊗ S') ⊗ S) R))) ≪⊗≫
    whiskerRightIso ((assocUnit (R' ⊗ S') S R).symm) (braid ((R' ⊗ S') ⊗ S) R) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftThetaFN1G₅T` (lower module Region6fT20k). -/
def cyclicShiftMirrorThetaFN1G₅T (R R' S S' : B) :
    ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) ≅
      (braid ((R' ⊗ S') ⊗ S) R) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R)) (whiskerRightIso (tensorIdRight (braid S' R') R S) ((assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S))) ≪⊗≫
    whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R)) (whiskerRightIso ((braidInterchange S' S R' R).symm) ((assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S))) ≪⊗≫
    whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (braid S' R' ⊗ₘ 𝟙 (S ⊗ R))) (whiskerRightIso (hexS (R' ⊗ S') S R).symm (assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (braid S' R' ⊗ₘ 𝟙 (S ⊗ R)) ≫ (assocInv (R' ⊗ S') S R) ≫ (braid ((R' ⊗ S') ⊗ S) R)) (assocCounit R (R' ⊗ S') S) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaFN1LamR R R' S S') (braid ((R' ⊗ S') ⊗ S) R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 2000000 in
/-- The letterwise mirror of `thetaFN1TL_eq_TLa` (lower module Region6fT20k). -/
theorem thetaFN1TLMirror_eq_TLa (R R' S S' : B) :
    cyclicShiftMirrorThetaFN1TL R R' S S' = cyclicShiftMirrorThetaFN1TLa R R' S S' := by
  unfold cyclicShiftMirrorThetaFN1TL cyclicShiftMirrorThetaFN1TLa
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The letterwise mirror of `thetaFN1TLa_eq_TLb` (lower module Region6fT20k). -/
theorem thetaFN1TLaMirror_eq_TLb (R R' S S' : B) :
    cyclicShiftMirrorThetaFN1TLa R R' S S' = cyclicShiftMirrorThetaFN1TLb R R' S S' := by
  unfold cyclicShiftMirrorThetaFN1TLa cyclicShiftMirrorThetaFN1TLb
  rw [← whiskerIso_exchange_left_right]

set_option maxHeartbeats 2000000 in
/-- The letterwise mirror of `thetaFN1TLb_eq_TLc` (lower module Region6fT20k). -/
theorem thetaFN1TLbMirror_eq_TLc (R R' S S' : B) :
    cyclicShiftMirrorThetaFN1TLb R R' S S' = cyclicShiftMirrorThetaFN1TLc R R' S S' := by
  unfold cyclicShiftMirrorThetaFN1TLb cyclicShiftMirrorThetaFN1TLc
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The letterwise mirror of `thetaFN1TLc_eq_TLd` (lower module Region6fT20k). -/
theorem thetaFN1TLcMirror_eq_TLd (R R' S S' : B) :
    cyclicShiftMirrorThetaFN1TLc R R' S S' = cyclicShiftMirrorThetaFN1TLd R R' S S' := by
  unfold cyclicShiftMirrorThetaFN1TLc cyclicShiftMirrorThetaFN1TLd
  rw [← whiskerIso_exchange_left_right]

set_option maxHeartbeats 2000000 in
/-- The letterwise mirror of `thetaFN1TLd_eq_G₄T` (lower module Region6fT20k). -/
theorem thetaFN1TLdMirror_eq_G₄T (R R' S S' : B) :
    cyclicShiftMirrorThetaFN1TLd R R' S S' = cyclicShiftMirrorThetaFN1G₄T R R' S S' := by
  unfold cyclicShiftMirrorThetaFN1TLd cyclicShiftMirrorThetaFN1G₄T cyclicShiftMirrorThetaFN1LamL
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

set_option maxHeartbeats 2000000 in
/-- The letterwise mirror of `thetaFN1TR'_eq_TRa` (lower module Region6fT20k). -/
theorem thetaFN1TR'Mirror_eq_TRa (R R' S S' : B) :
    cyclicShiftMirrorThetaFN1TR' R R' S S' = cyclicShiftMirrorThetaFN1TRa R R' S S' := by
  unfold cyclicShiftMirrorThetaFN1TR' cyclicShiftMirrorThetaFN1TRa
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The letterwise mirror of `thetaFN1TRa_eq_TRb` (lower module Region6fT20k). -/
theorem thetaFN1TRaMirror_eq_TRb (R R' S S' : B) :
    cyclicShiftMirrorThetaFN1TRa R R' S S' = cyclicShiftMirrorThetaFN1TRb R R' S S' := by
  unfold cyclicShiftMirrorThetaFN1TRa cyclicShiftMirrorThetaFN1TRb
  rw [← whiskerIso_exchange_left_right]

set_option maxHeartbeats 2000000 in
/-- The letterwise mirror of `thetaFN1TRb_eq_TRc` (lower module Region6fT20k). -/
theorem thetaFN1TRbMirror_eq_TRc (R R' S S' : B) :
    cyclicShiftMirrorThetaFN1TRb R R' S S' = cyclicShiftMirrorThetaFN1TRc R R' S S' := by
  unfold cyclicShiftMirrorThetaFN1TRb cyclicShiftMirrorThetaFN1TRc
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The letterwise mirror of `thetaFN1TRc_eq_TRd` (lower module Region6fT20k). -/
theorem thetaFN1TRcMirror_eq_TRd (R R' S S' : B) :
    cyclicShiftMirrorThetaFN1TRc R R' S S' = cyclicShiftMirrorThetaFN1TRd R R' S S' := by
  unfold cyclicShiftMirrorThetaFN1TRc cyclicShiftMirrorThetaFN1TRd
  rw [← whiskerIso_exchange_left_right]

set_option maxHeartbeats 2000000 in
/-- The letterwise mirror of `thetaFN1TRd_eq_G₅T` (lower module Region6fT20k). -/
theorem thetaFN1TRdMirror_eq_G₅T (R R' S S' : B) :
    cyclicShiftMirrorThetaFN1TRd R R' S S' = cyclicShiftMirrorThetaFN1G₅T R R' S S' := by
  unfold cyclicShiftMirrorThetaFN1TRd cyclicShiftMirrorThetaFN1G₅T cyclicShiftMirrorThetaFN1LamR
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The letterwise mirror of `cyclicShiftThetaFN1Lam₁` (lower module Region6fT20k). -/
def cyclicShiftMirrorThetaFN1Lam₁ (R R' S S' : B) :
    ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (braid S' R' ⊗ₘ 𝟙 (S ⊗ R)) ≫ (assocInv (R' ⊗ S') S R) ≅
      𝟙 (((R' ⊗ S') ⊗ S) ⊗ R) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R)) (whiskerRightIso (tensorIdRight (braid S' R') S R).symm (assocInv (R' ⊗ S') S R)) ≪⊗≫
    whiskerLeftIso ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) (assocInvNatUnitCell R S (braid S' R')) ≪⊗≫
    (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis R' S') S) R) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftThetaFN1Lam₂` (lower module Region6fT20k). -/
def cyclicShiftMirrorThetaFN1Lam₂ (R R' S S' : B) :
    ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (braid S' R' ⊗ₘ 𝟙 (S ⊗ R)) ≫ (assocInv (R' ⊗ S') S R) ≅
      𝟙 (((R' ⊗ S') ⊗ S) ⊗ R) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R)) (whiskerRightIso (tensorIdRight (braid S' R') S R).symm (assocInv (R' ⊗ S') S R)) ≪⊗≫
    whiskerLeftIso ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) (whiskerRightIso (assocNat (braid S' R') (𝟙 S) (𝟙 R)).symm (assocInv (R' ⊗ S') S R) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ((assocUnit (R' ⊗ S') S R).symm) ≪≫ ρ_ _) ≪⊗≫
    (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis R' S') S) R) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftThetaFN1Lam₃` (lower module Region6fT20k). -/
def cyclicShiftMirrorThetaFN1Lam₃ (R R' S S' : B) :
    ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (braid S' R' ⊗ₘ 𝟙 (S ⊗ R)) ≫ (assocInv (R' ⊗ S') S R) ≅
      𝟙 (((R' ⊗ S') ⊗ S) ⊗ R) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R)) (whiskerRightIso (tensorIdRight (braid S' R') S R).symm (assocInv (R' ⊗ S') S R)) ≪⊗≫
    whiskerLeftIso ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) (whiskerRightIso (assocNat (braid S' R') (𝟙 S) (𝟙 R)).symm (assocInv (R' ⊗ S') S R)) ≪⊗≫
    (whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ((assocUnit (R' ⊗ S') S R).symm) ≪≫ whiskerRightIso (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis R' S') S) R) (𝟙 _)) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftThetaFN1Lam₄` (lower module Region6fT20k). -/
def cyclicShiftMirrorThetaFN1Lam₄ (R R' S S' : B) :
    ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (braid S' R' ⊗ₘ 𝟙 (S ⊗ R)) ≫ (assocInv (R' ⊗ S') S R) ≅
      𝟙 (((R' ⊗ S') ⊗ S) ⊗ R) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R)) (whiskerRightIso (tensorIdRight (braid S' R') S R).symm (assocInv (R' ⊗ S') S R)) ≪⊗≫
    whiskerLeftIso ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) (whiskerRightIso (assocNat (braid S' R') (𝟙 S) (𝟙 R)).symm (assocInv (R' ⊗ S') S R)) ≪⊗≫
    (whiskerRightIso (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis R' S') S) R) ((assoc (R' ⊗ S') S R) ≫ (assocInv (R' ⊗ S') S R)) ≪≫ whiskerLeftIso (𝟙 _) ((assocUnit (R' ⊗ S') S R).symm)) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftThetaFN1Lam₅` (lower module Region6fT20k). -/
def cyclicShiftMirrorThetaFN1Lam₅ (R R' S S' : B) :
    ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (braid S' R' ⊗ₘ 𝟙 (S ⊗ R)) ≫ (assocInv (R' ⊗ S') S R) ≅
      𝟙 (((R' ⊗ S') ⊗ S) ⊗ R) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R)) (whiskerRightIso (tensorIdRight (braid S' R') S R).symm (assocInv (R' ⊗ S') S R)) ≪⊗≫
    whiskerLeftIso ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) (whiskerRightIso (assocNat (braid S' R') (𝟙 S) (𝟙 R)).symm (assocInv (R' ⊗ S') S R)) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis R' S') S) R) (assoc (R' ⊗ S') S R) ≪≫ λ_ (assoc (R' ⊗ S') S R)) (assocInv (R' ⊗ S') S R) ≪⊗≫
    (assocUnit (R' ⊗ S') S R).symm ≪⊗≫ Iso.refl _

/-- The letterwise mirror of `cyclicShiftThetaFN1Lam₆` (lower module Region6fT20k). -/
def cyclicShiftMirrorThetaFN1Lam₆ (R R' S S' : B) :
    ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (braid S' R' ⊗ₘ 𝟙 (S ⊗ R)) ≫ (assocInv (R' ⊗ S') S R) ≅
      𝟙 (((R' ⊗ S') ⊗ S) ⊗ R) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R)) (whiskerRightIso (tensorIdRight (braid S' R') S R).symm (assocInv (R' ⊗ S') S R)) ≪⊗≫
    whiskerLeftIso ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) (whiskerRightIso (assocNat (braid S' R') (𝟙 S) (𝟙 R)).symm (assocInv (R' ⊗ S') S R)) ≪⊗≫
    whiskerRightIso (Iso.refl _ ≪⊗≫ whiskerLeftIso ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) (assocNat (braid S' R') (𝟙 S) (𝟙 R)) ≪⊗≫
    whiskerRightIso (assocNat (braid R' S') (𝟙 S) (𝟙 R)) (braid S' R' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S') S R) (whiskerRightIso (tensorIdRight (braid R' S') S R) (braid S' R' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R)) ≪≫ whiskerLeftIso (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) (tensorIdRight (braid S' R') S R)) ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S') S R) (whiskerRightEquivCounit (syllepsis R' S') (S ⊗ R)) ≪⊗≫
    Iso.refl _ : (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ≫ (assoc (R' ⊗ S') S R) ≅
    (assoc (R' ⊗ S') S R)) (assocInv (R' ⊗ S') S R) ≪⊗≫
    (assocUnit (R' ⊗ S') S R).symm ≪⊗≫ Iso.refl _

/-- The letterwise mirror of `cyclicShiftThetaFN1Lam₇` (lower module Region6fT20k). -/
def cyclicShiftMirrorThetaFN1Lam₇ (R R' S S' : B) :
    ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (braid S' R' ⊗ₘ 𝟙 (S ⊗ R)) ≫ (assocInv (R' ⊗ S') S R) ≅
      𝟙 (((R' ⊗ S') ⊗ S) ⊗ R) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R)) (whiskerRightIso (tensorIdRight (braid S' R') S R).symm (assocInv (R' ⊗ S') S R)) ≪⊗≫
    whiskerRightIso ((whiskerLeftIso ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) (assocNat (braid S' R') (𝟙 S) (𝟙 R))).symm ≪≫ whiskerLeftIso ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) (assocNat (braid S' R') (𝟙 S) (𝟙 R))) (assocInv (R' ⊗ S') S R) ≪⊗≫
    whiskerRightIso (assocNat (braid R' S') (𝟙 S) (𝟙 R)) ((braid S' R' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R)) ≫ (assocInv (R' ⊗ S') S R)) ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S') S R) (whiskerRightIso (tensorIdRight (braid R' S') S R) ((braid S' R' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R)) ≫ (assocInv (R' ⊗ S') S R))) ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S') S R) (whiskerLeftIso (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) (whiskerRightIso (tensorIdRight (braid S' R') S R) (assocInv (R' ⊗ S') S R))) ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S') S R) (whiskerRightIso (whiskerRightEquivCounit (syllepsis R' S') (S ⊗ R)) (assocInv (R' ⊗ S') S R)) ≪⊗≫
    (assocUnit (R' ⊗ S') S R).symm ≪⊗≫ Iso.refl _

/-- The letterwise mirror of `cyclicShiftThetaFN1Lam₈` (lower module Region6fT20k). -/
def cyclicShiftMirrorThetaFN1Lam₈ (R R' S S' : B) :
    ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (braid S' R' ⊗ₘ 𝟙 (S ⊗ R)) ≫ (assocInv (R' ⊗ S') S R) ≅
      𝟙 (((R' ⊗ S') ⊗ S) ⊗ R) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R)) (whiskerRightIso (tensorIdRight (braid S' R') S R).symm (assocInv (R' ⊗ S') S R)) ≪⊗≫
    whiskerRightIso (assocNat (braid R' S') (𝟙 S) (𝟙 R)) ((braid S' R' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R)) ≫ (assocInv (R' ⊗ S') S R)) ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S') S R) (whiskerRightIso (tensorIdRight (braid R' S') S R) ((braid S' R' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R)) ≫ (assocInv (R' ⊗ S') S R))) ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S') S R) (whiskerLeftIso (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) (whiskerRightIso (tensorIdRight (braid S' R') S R) (assocInv (R' ⊗ S') S R))) ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S') S R) (whiskerRightIso (whiskerRightEquivCounit (syllepsis R' S') (S ⊗ R)) (assocInv (R' ⊗ S') S R)) ≪⊗≫
    (assocUnit (R' ⊗ S') S R).symm ≪⊗≫ Iso.refl _

/-- The letterwise mirror of `cyclicShiftThetaFN1Lam₉` (lower module Region6fT20k). -/
def cyclicShiftMirrorThetaFN1Lam₉ (R R' S S' : B) :
    ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (braid S' R' ⊗ₘ 𝟙 (S ⊗ R)) ≫ (assocInv (R' ⊗ S') S R) ≅
      𝟙 (((R' ⊗ S') ⊗ S) ⊗ R) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R)) (whiskerRightIso (tensorIdRight (braid S' R') S R).symm (assocInv (R' ⊗ S') S R)) ≪⊗≫
    whiskerRightIso (assocNat (braid R' S') (𝟙 S) (𝟙 R)) ((braid S' R' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R)) ≫ (assocInv (R' ⊗ S') S R)) ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S') S R) (whiskerRightIso (tensorIdRight (braid R' S') S R) ((braid S' R' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R)) ≫ (assocInv (R' ⊗ S') S R)) ≪≫ whiskerLeftIso (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) (whiskerRightIso (tensorIdRight (braid S' R') S R) (assocInv (R' ⊗ S') S R))) ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S') S R) (whiskerRightIso (whiskerRightEquivCounit (syllepsis R' S') (S ⊗ R)) (assocInv (R' ⊗ S') S R)) ≪⊗≫
    (assocUnit (R' ⊗ S') S R).symm ≪⊗≫ Iso.refl _

/-- The letterwise mirror of `cyclicShiftThetaFN1Lam₁₀` (lower module Region6fT20k). -/
def cyclicShiftMirrorThetaFN1Lam₁₀ (R R' S S' : B) :
    ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (braid S' R' ⊗ₘ 𝟙 (S ⊗ R)) ≫ (assocInv (R' ⊗ S') S R) ≅
      𝟙 (((R' ⊗ S') ⊗ S) ⊗ R) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R)) (whiskerRightIso (tensorIdRight (braid S' R') S R).symm (assocInv (R' ⊗ S') S R)) ≪⊗≫
    whiskerRightIso (assocNat (braid R' S') (𝟙 S) (𝟙 R)) ((braid S' R' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R)) ≫ (assocInv (R' ⊗ S') S R)) ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S') S R) (whiskerLeftIso (braid R' S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R)) (whiskerRightIso (tensorIdRight (braid S' R') S R) (assocInv (R' ⊗ S') S R)) ≪≫ whiskerRightIso (tensorIdRight (braid R' S') S R) ((braid S' R' ⊗ₘ 𝟙 (S ⊗ R)) ≫ (assocInv (R' ⊗ S') S R))) ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S') S R) (whiskerRightIso (whiskerRightEquivCounit (syllepsis R' S') (S ⊗ R)) (assocInv (R' ⊗ S') S R)) ≪⊗≫
    (assocUnit (R' ⊗ S') S R).symm ≪⊗≫ Iso.refl _

/-- The letterwise mirror of `cyclicShiftThetaFN1Lam₁₁` (lower module Region6fT20k). -/
def cyclicShiftMirrorThetaFN1Lam₁₁ (R R' S S' : B) :
    ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (braid S' R' ⊗ₘ 𝟙 (S ⊗ R)) ≫ (assocInv (R' ⊗ S') S R) ≅
      𝟙 (((R' ⊗ S') ⊗ S) ⊗ R) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R)) (whiskerRightIso (tensorIdRight (braid S' R') S R).symm (assocInv (R' ⊗ S') S R)) ≪⊗≫
    (whiskerRightIso (assocNat (braid R' S') (𝟙 S) (𝟙 R)) ((braid S' R' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R)) ≫ (assocInv (R' ⊗ S') S R)) ≪≫ whiskerLeftIso ((assoc (R' ⊗ S') S R) ≫ (braid R' S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R))) (whiskerRightIso (tensorIdRight (braid S' R') S R) (assocInv (R' ⊗ S') S R))) ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S') S R) (whiskerRightIso (tensorIdRight (braid R' S') S R) ((braid S' R' ⊗ₘ 𝟙 (S ⊗ R)) ≫ (assocInv (R' ⊗ S') S R))) ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S') S R) (whiskerRightIso (whiskerRightEquivCounit (syllepsis R' S') (S ⊗ R)) (assocInv (R' ⊗ S') S R)) ≪⊗≫
    (assocUnit (R' ⊗ S') S R).symm ≪⊗≫ Iso.refl _

/-- The letterwise mirror of `cyclicShiftThetaFN1Lam₁₂` (lower module Region6fT20k). -/
def cyclicShiftMirrorThetaFN1Lam₁₂ (R R' S S' : B) :
    ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (braid S' R' ⊗ₘ 𝟙 (S ⊗ R)) ≫ (assocInv (R' ⊗ S') S R) ≅
      𝟙 (((R' ⊗ S') ⊗ S) ⊗ R) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R)) (whiskerRightIso (tensorIdRight (braid S' R') S R).symm (assocInv (R' ⊗ S') S R)) ≪⊗≫
    (whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R)) (whiskerRightIso (tensorIdRight (braid S' R') S R) (assocInv (R' ⊗ S') S R)) ≪≫ whiskerRightIso (assocNat (braid R' S') (𝟙 S) (𝟙 R)) ((braid S' R' ⊗ₘ 𝟙 (S ⊗ R)) ≫ (assocInv (R' ⊗ S') S R))) ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S') S R) (whiskerRightIso (tensorIdRight (braid R' S') S R) ((braid S' R' ⊗ₘ 𝟙 (S ⊗ R)) ≫ (assocInv (R' ⊗ S') S R))) ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S') S R) (whiskerRightIso (whiskerRightEquivCounit (syllepsis R' S') (S ⊗ R)) (assocInv (R' ⊗ S') S R)) ≪⊗≫
    (assocUnit (R' ⊗ S') S R).symm ≪⊗≫ Iso.refl _

/-- The letterwise mirror of `cyclicShiftThetaFN1Lam₁₃` (lower module Region6fT20k). -/
def cyclicShiftMirrorThetaFN1Lam₁₃ (R R' S S' : B) :
    ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R) ≫ (braid S' R' ⊗ₘ 𝟙 (S ⊗ R)) ≫ (assocInv (R' ⊗ S') S R) ≅
      𝟙 (((R' ⊗ S') ⊗ S) ⊗ R) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ R') S R)) (whiskerRightIso (tensorIdRight (braid S' R') S R).symm (assocInv (R' ⊗ S') S R) ≪≫ whiskerRightIso (tensorIdRight (braid S' R') S R) (assocInv (R' ⊗ S') S R)) ≪⊗≫
    whiskerRightIso (assocNat (braid R' S') (𝟙 S) (𝟙 R)) ((braid S' R' ⊗ₘ 𝟙 (S ⊗ R)) ≫ (assocInv (R' ⊗ S') S R)) ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S') S R) (whiskerRightIso (tensorIdRight (braid R' S') S R) ((braid S' R' ⊗ₘ 𝟙 (S ⊗ R)) ≫ (assocInv (R' ⊗ S') S R))) ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S') S R) (whiskerRightIso (whiskerRightEquivCounit (syllepsis R' S') (S ⊗ R)) (assocInv (R' ⊗ S') S R)) ≪⊗≫
    (assocUnit (R' ⊗ S') S R).symm ≪⊗≫ Iso.refl _

set_option maxHeartbeats 2000000 in
/-- The letterwise mirror of `lam_eq₁` (lower module Region6fT20k). -/
theorem lamMirror_eq₁ (R R' S S' : B) :
    cyclicShiftMirrorThetaFN1LamL R R' S S' = cyclicShiftMirrorThetaFN1Lam₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaFN1LamL cyclicShiftMirrorThetaFN1Lam₁ assocInvNatUnitCell
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The letterwise mirror of `lam_eq₂` (lower module Region6fT20k). -/
theorem lamMirror_eq₂ (R R' S S' : B) :
    cyclicShiftMirrorThetaFN1Lam₁ R R' S S' = cyclicShiftMirrorThetaFN1Lam₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaFN1Lam₁ cyclicShiftMirrorThetaFN1Lam₂
  rw [← assocNat_symm_unit_eq]

set_option maxHeartbeats 2000000 in
/-- The letterwise mirror of `lam_eq₃` (lower module Region6fT20k). -/
theorem lamMirror_eq₃ (R R' S S' : B) :
    cyclicShiftMirrorThetaFN1Lam₂ R R' S S' = cyclicShiftMirrorThetaFN1Lam₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaFN1Lam₂ cyclicShiftMirrorThetaFN1Lam₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The letterwise mirror of `lam_eq₄` (lower module Region6fT20k). -/
theorem lamMirror_eq₄ (R R' S S' : B) :
    cyclicShiftMirrorThetaFN1Lam₃ R R' S S' = cyclicShiftMirrorThetaFN1Lam₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaFN1Lam₃ cyclicShiftMirrorThetaFN1Lam₄
  rw [whiskerIso_exchange_left_right]

set_option maxHeartbeats 2000000 in
/-- The letterwise mirror of `lam_eq₅` (lower module Region6fT20k). -/
theorem lamMirror_eq₅ (R R' S S' : B) :
    cyclicShiftMirrorThetaFN1Lam₄ R R' S S' = cyclicShiftMirrorThetaFN1Lam₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaFN1Lam₄ cyclicShiftMirrorThetaFN1Lam₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The letterwise mirror of `lam_eq₆` (lower module Region6fT20k). -/
theorem lamMirror_eq₆ (R R' S S' : B) :
    cyclicShiftMirrorThetaFN1Lam₅ R R' S S' = cyclicShiftMirrorThetaFN1Lam₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaFN1Lam₅ cyclicShiftMirrorThetaFN1Lam₆
  rw [whiskerRightEquivCounit_nested_eq]

set_option maxHeartbeats 2000000 in
/-- The letterwise mirror of `lam_eq₇` (lower module Region6fT20k). -/
theorem lamMirror_eq₇ (R R' S S' : B) :
    cyclicShiftMirrorThetaFN1Lam₆ R R' S S' = cyclicShiftMirrorThetaFN1Lam₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaFN1Lam₆ cyclicShiftMirrorThetaFN1Lam₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv]
  bicategory

/-- The letterwise mirror of `lam_eq₈` (lower module Region6fT20k). -/
theorem lamMirror_eq₈ (R R' S S' : B) :
    cyclicShiftMirrorThetaFN1Lam₇ R R' S S' = cyclicShiftMirrorThetaFN1Lam₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaFN1Lam₇ cyclicShiftMirrorThetaFN1Lam₈
  apply Iso.ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerLeft_inv_hom, id_whiskerRight]
  bicategory

set_option maxHeartbeats 2000000 in
/-- The letterwise mirror of `lam_eq₉` (lower module Region6fT20k). -/
theorem lamMirror_eq₉ (R R' S S' : B) :
    cyclicShiftMirrorThetaFN1Lam₈ R R' S S' = cyclicShiftMirrorThetaFN1Lam₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaFN1Lam₈ cyclicShiftMirrorThetaFN1Lam₉
  apply Iso.ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The letterwise mirror of `lam_eq₁₀` (lower module Region6fT20k). -/
theorem lamMirror_eq₁₀ (R R' S S' : B) :
    cyclicShiftMirrorThetaFN1Lam₉ R R' S S' = cyclicShiftMirrorThetaFN1Lam₁₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaFN1Lam₉ cyclicShiftMirrorThetaFN1Lam₁₀
  rw [whiskerIso_exchange_left_right]

set_option maxHeartbeats 2000000 in
/-- The letterwise mirror of `lam_eq₁₁` (lower module Region6fT20k). -/
theorem lamMirror_eq₁₁ (R R' S S' : B) :
    cyclicShiftMirrorThetaFN1Lam₁₀ R R' S S' = cyclicShiftMirrorThetaFN1Lam₁₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaFN1Lam₁₀ cyclicShiftMirrorThetaFN1Lam₁₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The letterwise mirror of `lam_eq₁₂` (lower module Region6fT20k). -/
theorem lamMirror_eq₁₂ (R R' S S' : B) :
    cyclicShiftMirrorThetaFN1Lam₁₁ R R' S S' = cyclicShiftMirrorThetaFN1Lam₁₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaFN1Lam₁₁ cyclicShiftMirrorThetaFN1Lam₁₂
  rw [← whiskerIso_exchange_left_right]

set_option maxHeartbeats 2000000 in
/-- The letterwise mirror of `lam_eq₁₃` (lower module Region6fT20k). -/
theorem lamMirror_eq₁₃ (R R' S S' : B) :
    cyclicShiftMirrorThetaFN1Lam₁₂ R R' S S' = cyclicShiftMirrorThetaFN1Lam₁₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaFN1Lam₁₂ cyclicShiftMirrorThetaFN1Lam₁₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The letterwise mirror of `lam_eq₁₄` (lower module Region6fT20k). -/
theorem lamMirror_eq₁₄ (R R' S S' : B) :
    cyclicShiftMirrorThetaFN1Lam₁₃ R R' S S' = cyclicShiftMirrorThetaFN1LamR R R' S S' := by
  unfold cyclicShiftMirrorThetaFN1Lam₁₃ cyclicShiftMirrorThetaFN1LamR
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, inv_hom_whiskerRight, whiskerLeft_id, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The letterwise mirror of `thetaFN1_lamL_eq_lamR` (lower module Region6fT20k). -/
theorem thetaFN1Mirror_lamL_eq_lamR (R R' S S' : B) :
    cyclicShiftMirrorThetaFN1LamL R R' S S' = cyclicShiftMirrorThetaFN1LamR R R' S S' := by
  rw [lamMirror_eq₁, lamMirror_eq₂, lamMirror_eq₃, lamMirror_eq₄, lamMirror_eq₅, lamMirror_eq₆, lamMirror_eq₇, lamMirror_eq₈, lamMirror_eq₉, lamMirror_eq₁₀, lamMirror_eq₁₁, lamMirror_eq₁₂, lamMirror_eq₁₃, lamMirror_eq₁₄]

/-- The letterwise mirror of `thetaFN1TL_eq_TR'` (lower module Region6fT20k). -/
theorem thetaFN1TLMirror_eq_TR' (R R' S S' : B) :
    cyclicShiftMirrorThetaFN1TL R R' S S' = cyclicShiftMirrorThetaFN1TR' R R' S S' := by
  rw [thetaFN1TLMirror_eq_TLa, thetaFN1TLaMirror_eq_TLb, thetaFN1TLbMirror_eq_TLc, thetaFN1TLcMirror_eq_TLd, thetaFN1TLdMirror_eq_G₄T, thetaFN1TR'Mirror_eq_TRa, thetaFN1TRaMirror_eq_TRb, thetaFN1TRbMirror_eq_TRc, thetaFN1TRcMirror_eq_TRd, thetaFN1TRdMirror_eq_G₅T]
  unfold cyclicShiftMirrorThetaFN1G₄T cyclicShiftMirrorThetaFN1G₅T
  rw [thetaFN1Mirror_lamL_eq_lamR]

/-- The letterwise mirror of `thetaFN1_eq` (lower module Region6fT20k). -/
theorem thetaFN1Mirror_eq (R R' S S' : B) :
    cyclicShiftMirrorThetaFN1L R R' S S' = cyclicShiftMirrorThetaFN1R R R' S S' := by
  rw [thetaFN1LMirror_eq_pre_TL, thetaFN1TLMirror_eq_TR']
  unfold cyclicShiftMirrorThetaFN1R
  rw [thetaFN1TRMirror_eq_TR']

end BraidedMonoidalBicategory
end Cattrace

