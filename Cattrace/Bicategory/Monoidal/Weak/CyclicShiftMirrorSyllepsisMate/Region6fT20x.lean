import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT20w

/-!
# Region 6f (mirror), Θ-half, Stage 3, part 20x — H3eᵐ (ii): the opening unfolded, its unit-cell insertion moved to the pentagonator, the two demates

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02): the mirror of CR's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20x` (md5 1f0dbef7). The pairs `cyclicShiftMirrorThetaHEPair1/2`, the frames `cyclicShiftMirrorThetaHEThetaL/R` with their demates `…PhiL/PhiR`, the forms
`cyclicShiftMirrorThetaHE₂`–`₄`.
ASYMMETRY (as in Region6fTFBaᵐ): the mirror word `Front' ⊙ WordR ⊙ Back'` is not the letterwise image of CR's `Front ⊙ WordL ⊙ Back` — `blockBraidWordL` carries the two outer associators, `blockBraidWordR` does not. So where CR's unfolded words read
`blockBraidFront R S' S R' ≫ assoc R (S' ⊗ S) R'` and `assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R'`, the mirror reads `blockBraidFront R' S S' R` and
`blockBraidBack R' S S' R` alone, and FPartFrameᵐ's two frame cells are SU2's `cyclicShiftFrontFrame R' R S' S` (for CR's
`cyclicShiftThetaFrontFrame R R' S S'`) and CR's B1 mate `blockBraidHalfRBackTail R' R S' S` (for `blockBraidHalfLBackTail R R' S S'`). Everything else is the letterwise image;
the proofs (exchanges, coherence, demates) do not look into those two cells.
A letterwise transcription (generator `BB/cs/s3/gen_region.py` on the generic mirror `gm.py`: objects reversed, `assoc ↔ assocInv`, `hexR ↔ hexS`, `hexRTgt ↔ hexSTgt`, `assocNat ↔ assocInvNat`, `whiskerNatLeft ↔ whiskerNatRight`, `tensorLeftComp S f g ↦ tensorRightComp fᵐ gᵐ S`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `braidNatSndViaBreen X Y Z ↦ braidNatFstViaBreenR Z Y X`, `cyclicShiftX ↦ cyclicShiftMirrorX` at the same `R R' S S'`; the generic slide forms keep the lower argument lists).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letterwise mirror of `cyclicShiftThetaHEPair1X` (lower module Region6fT20x). -/
def cyclicShiftMirrorThetaHEPair1X (R R' S S' : B) :
    (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫ cyclicShiftMirrorThetaH3dPhiS R R' S S' ≪⊗≫
    whiskerRightIso (whiskerRightEquivUnit ((assocCounit R S' R').symm) S) (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftThetaHEPair1` (lower module Region6fT20x). -/
def cyclicShiftMirrorThetaHEPair1 (R R' S S' : B) :=
  whiskerLeftIso _ (whiskerLeftIso ((braid (S' ⊗ R') R ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaHEPair1X R R' S S')) ≪≫ whiskerRightIso ((whiskerRightEquivCounit ((assocUnit S' R' R).symm) S).symm) _

/-- The letterwise mirror of `cyclicShiftThetaHEPair1x` (lower module Region6fT20x). -/
def cyclicShiftMirrorThetaHEPair1x (R R' S S' : B) :=
  whiskerRightIso ((whiskerRightEquivCounit ((assocUnit S' R' R).symm) S).symm) _ ≪≫ whiskerLeftIso _ (whiskerLeftIso ((braid (S' ⊗ R') R ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaHEPair1X R R' S S'))

/-- The letterwise mirror of `thetaHEPair1_eq` (lower module Region6fT20x). -/
theorem thetaHEPair1Mirror_eq (R R' S S' : B) :
    cyclicShiftMirrorThetaHEPair1 R R' S S' = cyclicShiftMirrorThetaHEPair1x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The letterwise mirror of `cyclicShiftThetaHE₂g` (lower module Region6fT20x). -/
def cyclicShiftMirrorThetaHE₂g (R R' S S' : B) :
    (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S)) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S)) (whiskerRightIso (assocInvNat (𝟙 S') (braid R' R) (𝟙 S)) ((assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S) (whiskerRightIso ((tensorRightIso₃₃ (hexS S' R' R) S).symm) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R))) (whiskerRightIso (pentRev S' R' R S) ((braid (S' ⊗ R') R ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (assocInvNat (𝟙 S') (𝟙 R') (braid S R)) (assocInv (S' ⊗ R') R S ≫ (braid (S' ⊗ R') R ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ assocInv S' R' (S ⊗ R)) (whiskerRightIso (tensorIdLeft S' R' (braid S R)) (assocInv (S' ⊗ R') R S ≫ (braid (S' ⊗ R') R ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaH3dPhiE R R' S S') ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (braid (S' ⊗ R') R ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S) (cyclicShiftMirrorThetaHEPair1 R R' S S') ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) (whiskerRightIso (tensorRightIso₃₃ (hexS S' R' R) S) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S) (whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirrorR S' R' R) S) (assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ ((braid S' R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc R' S' R ⊗ₘ 𝟙 S)) (whiskerRightIso ((tensorRightIso₃₃ (hexS R' S' R) S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ ((braid S' R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightEquivCounit ((assocUnit R' S' R).symm) S) ((braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ ((braid S' R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S)) (whiskerRightIso ((whiskerRightEquivUnit ((assocCounit R R' S').symm) S).symm) (assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R)) (whiskerRightIso ((assocInvNat (braid S' R') (𝟙 R) (𝟙 S)).symm) ((braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `thetaHE₁_eq_HE₂g` (lower module Region6fT20x). -/
theorem thetaHEMirror₁_eq_HE₂g (R R' S S' : B) :
    cyclicShiftMirrorThetaHE₁ R R' S S' = cyclicShiftMirrorThetaHE₂g R R' S S' := by
  unfold cyclicShiftMirrorThetaHE₁ cyclicShiftMirrorThetaHE₂g cyclicShiftMirrorThetaHEPair1 cyclicShiftMirrorThetaHEPair1X hexSVar₁TensorRight varSrcLast varSrcFirst
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The letterwise mirror of `cyclicShiftThetaHE₂` (lower module Region6fT20x). -/
def cyclicShiftMirrorThetaHE₂ (R R' S S' : B) :
    (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S)) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S)) (whiskerRightIso (assocInvNat (𝟙 S') (braid R' R) (𝟙 S)) ((assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S) (whiskerRightIso ((tensorRightIso₃₃ (hexS S' R' R) S).symm) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R))) (whiskerRightIso (pentRev S' R' R S) ((braid (S' ⊗ R') R ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (assocInvNat (𝟙 S') (𝟙 R') (braid S R)) (assocInv (S' ⊗ R') R S ≫ (braid (S' ⊗ R') R ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ assocInv S' R' (S ⊗ R)) (whiskerRightIso (tensorIdLeft S' R' (braid S R)) (assocInv (S' ⊗ R') R S ≫ (braid (S' ⊗ R') R ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaH3dPhiE R R' S S') ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (braid (S' ⊗ R') R ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S) (cyclicShiftMirrorThetaHEPair1x R R' S S') ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) (whiskerRightIso (tensorRightIso₃₃ (hexS S' R' R) S) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S) (whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirrorR S' R' R) S) (assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ ((braid S' R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc R' S' R ⊗ₘ 𝟙 S)) (whiskerRightIso ((tensorRightIso₃₃ (hexS R' S' R) S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ ((braid S' R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightEquivCounit ((assocUnit R' S' R).symm) S) ((braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ ((braid S' R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S)) (whiskerRightIso ((whiskerRightEquivUnit ((assocCounit R R' S').symm) S).symm) (assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R)) (whiskerRightIso ((assocInvNat (braid S' R') (𝟙 R) (𝟙 S)).symm) ((braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `thetaHE₂g_eq_HE₂` (lower module Region6fT20x). -/
theorem thetaHEMirror₂g_eq_HE₂ (R R' S S' : B) :
    cyclicShiftMirrorThetaHE₂g R R' S S' = cyclicShiftMirrorThetaHE₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHE₂g cyclicShiftMirrorThetaHE₂
  rw [thetaHEPair1Mirror_eq]

/-- The letterwise mirror of `cyclicShiftThetaHEPair2X` (lower module Region6fT20x). -/
def cyclicShiftMirrorThetaHEPair2X (R R' S S' : B) :
    (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ assocInv S' R' (R ⊗ S) ≅
      assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (assocInvNat (𝟙 S') (𝟙 R') (braid S R)) ≪⊗≫
    whiskerLeftIso ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ assocInv S' R' (S ⊗ R)) (tensorIdLeft S' R' (braid S R)) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaH3dPhiE R R' S S') ((𝟙 (S' ⊗ R') ⊗ₘ braid S R)) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftThetaHEPair2` (lower module Region6fT20x). -/
def cyclicShiftMirrorThetaHEPair2 (R R' S S' : B) :=
  whiskerRightIso (cyclicShiftMirrorThetaHEPair2X R R' S S') _ ≪≫ whiskerLeftIso _ (whiskerLeftIso (assocInv (S' ⊗ R') R S) ((whiskerRightEquivCounit ((assocUnit S' R' R).symm) S).symm))

/-- The letterwise mirror of `cyclicShiftThetaHEPair2x` (lower module Region6fT20x). -/
def cyclicShiftMirrorThetaHEPair2x (R R' S S' : B) :=
  whiskerLeftIso _ (whiskerLeftIso (assocInv (S' ⊗ R') R S) ((whiskerRightEquivCounit ((assocUnit S' R' R).symm) S).symm)) ≪≫ whiskerRightIso (cyclicShiftMirrorThetaHEPair2X R R' S S') _

/-- The letterwise mirror of `thetaHEPair2_eq` (lower module Region6fT20x). -/
theorem thetaHEPair2Mirror_eq (R R' S S' : B) :
    cyclicShiftMirrorThetaHEPair2 R R' S S' = cyclicShiftMirrorThetaHEPair2x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The letterwise mirror of `cyclicShiftThetaHE₃g` (lower module Region6fT20x). -/
def cyclicShiftMirrorThetaHE₃g (R R' S S' : B) :
    (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S)) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S)) (whiskerRightIso (assocInvNat (𝟙 S') (braid R' R) (𝟙 S)) ((assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S) (whiskerRightIso ((tensorRightIso₃₃ (hexS S' R' R) S).symm) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R))) (whiskerRightIso (pentRev S' R' R S) ((braid (S' ⊗ R') R ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHEPair2 R R' S S') ((braid (S' ⊗ R') R ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ (braid (S' ⊗ R') R ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaH3dPhiS R R' S S') ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ (braid (S' ⊗ R') R ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightEquivUnit ((assocCounit R S' R').symm) S) (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) (whiskerRightIso (tensorRightIso₃₃ (hexS S' R' R) S) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S) (whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirrorR S' R' R) S) (assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ ((braid S' R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc R' S' R ⊗ₘ 𝟙 S)) (whiskerRightIso ((tensorRightIso₃₃ (hexS R' S' R) S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ ((braid S' R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightEquivCounit ((assocUnit R' S' R).symm) S) ((braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ ((braid S' R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S)) (whiskerRightIso ((whiskerRightEquivUnit ((assocCounit R R' S').symm) S).symm) (assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R)) (whiskerRightIso ((assocInvNat (braid S' R') (𝟙 R) (𝟙 S)).symm) ((braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `thetaHE₂_eq_HE₃g` (lower module Region6fT20x). -/
theorem thetaHEMirror₂_eq_HE₃g (R R' S S' : B) :
    cyclicShiftMirrorThetaHE₂ R R' S S' = cyclicShiftMirrorThetaHE₃g R R' S S' := by
  unfold cyclicShiftMirrorThetaHE₂ cyclicShiftMirrorThetaHE₃g cyclicShiftMirrorThetaHEPair2 cyclicShiftMirrorThetaHEPair2X cyclicShiftMirrorThetaHEPair1x cyclicShiftMirrorThetaHEPair1X
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The letterwise mirror of `cyclicShiftThetaHE₃` (lower module Region6fT20x). -/
def cyclicShiftMirrorThetaHE₃ (R R' S S' : B) :
    (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S)) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S)) (whiskerRightIso (assocInvNat (𝟙 S') (braid R' R) (𝟙 S)) ((assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S) (whiskerRightIso ((tensorRightIso₃₃ (hexS S' R' R) S).symm) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R))) (whiskerRightIso (pentRev S' R' R S) ((braid (S' ⊗ R') R ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHEPair2x R R' S S') ((braid (S' ⊗ R') R ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ (braid (S' ⊗ R') R ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaH3dPhiS R R' S S') ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ (braid (S' ⊗ R') R ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightEquivUnit ((assocCounit R S' R').symm) S) (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) (whiskerRightIso (tensorRightIso₃₃ (hexS S' R' R) S) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S) (whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirrorR S' R' R) S) (assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ ((braid S' R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc R' S' R ⊗ₘ 𝟙 S)) (whiskerRightIso ((tensorRightIso₃₃ (hexS R' S' R) S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ ((braid S' R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightEquivCounit ((assocUnit R' S' R).symm) S) ((braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ ((braid S' R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S)) (whiskerRightIso ((whiskerRightEquivUnit ((assocCounit R R' S').symm) S).symm) (assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R)) (whiskerRightIso ((assocInvNat (braid S' R') (𝟙 R) (𝟙 S)).symm) ((braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `thetaHE₃g_eq_HE₃` (lower module Region6fT20x). -/
theorem thetaHEMirror₃g_eq_HE₃ (R R' S S' : B) :
    cyclicShiftMirrorThetaHE₃g R R' S S' = cyclicShiftMirrorThetaHE₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHE₃g cyclicShiftMirrorThetaHE₃
  rw [thetaHEPair2Mirror_eq]

/-- The letterwise mirror of `cyclicShiftThetaHEThetaR` (lower module Region6fT20x). -/
def cyclicShiftMirrorThetaHEThetaR (R R' S S' : B) :
    (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫ cyclicShiftMirrorThetaH3dPhiS R R' S S' ≪⊗≫
    whiskerRightIso (whiskerRightEquivUnit ((assocCounit R S' R').symm) S) (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftThetaHEPhiR` (lower module Region6fT20x). -/
def cyclicShiftMirrorThetaHEPhiR (R R' S S' : B) :
    (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  demateLeft (whiskerRightEquivCounit ((assocUnit R S' R').symm) S) (cyclicShiftMirrorThetaHEThetaR R R' S S')

/-- The letterwise mirror of `thetaHEThetaR_eq` (lower module Region6fT20x). -/
theorem thetaHEThetaRMirror_eq (R R' S S' : B) :
    cyclicShiftMirrorThetaHEThetaR R R' S S' = whiskerLeftIso ((assocInv R S' R' ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaHEPhiR R R' S S') :=
  (whiskerLeftIso_demateLeft (whiskerRightEquivUnit ((assocCounit R S' R').symm) S) (whiskerRightEquivCounit ((assocUnit R S' R').symm) S) (whiskerLeftEquiv_assocUnit_assocCounit_left_mirror S R' S' R) _).symm

/-- The letterwise mirror of `cyclicShiftThetaHEThetaL` (lower module Region6fT20x). -/
def cyclicShiftMirrorThetaHEThetaL (R R' S S' : B) :
    ((𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S) ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≅
      (assocInv S' R' (R ⊗ S) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫ pentRev S' R' R S ≪⊗≫ whiskerLeftIso (assocInv S' R' (R ⊗ S) ≫ assocInv (S' ⊗ R') R S) ((whiskerRightEquivCounit ((assocUnit S' R' R).symm) S).symm) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftThetaHEPhiL` (lower module Region6fT20x). -/
def cyclicShiftMirrorThetaHEPhiL (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≅
      assocInv S' R' (R ⊗ S) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) :=
  demateRight (whiskerRightEquivUnit ((assocCounit S' R' R).symm) S) (cyclicShiftMirrorThetaHEThetaL R R' S S')

/-- The letterwise mirror of `thetaHEThetaL_eq` (lower module Region6fT20x). -/
theorem thetaHEThetaLMirror_eq (R R' S S' : B) :
    cyclicShiftMirrorThetaHEThetaL R R' S S' = whiskerRightIso (cyclicShiftMirrorThetaHEPhiL R R' S S') ((assocInv S' R' R ⊗ₘ 𝟙 S)) :=
  (whiskerRightIso_demateRight (whiskerRightEquivUnit ((assocCounit S' R' R).symm) S) (whiskerRightEquivCounit ((assocUnit S' R' R).symm) S) (whiskerLeftEquiv_assocUnit_assocCounit_left_mirror S R R' S') _).symm

/-- The letterwise mirror of `cyclicShiftThetaHE₄g` (lower module Region6fT20x). -/
def cyclicShiftMirrorThetaHE₄g (R R' S S' : B) :
    (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S)) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S)) (whiskerRightIso (assocInvNat (𝟙 S') (braid R' R) (𝟙 S)) ((assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S) (whiskerRightIso ((tensorRightIso₃₃ (hexS S' R' R) S).symm) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R))) (whiskerRightIso (cyclicShiftMirrorThetaHEThetaL R R' S S') ((braid (S' ⊗ R') R ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (assocInvNat (𝟙 S') (𝟙 R') (braid S R)) (assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ (braid (S' ⊗ R') R ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ assocInv S' R' (S ⊗ R)) (whiskerRightIso (tensorIdLeft S' R' (braid S R)) (assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ (braid (S' ⊗ R') R ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaH3dPhiE R R' S S') ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ (braid (S' ⊗ R') R ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ (braid (S' ⊗ R') R ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaHEThetaR R R' S S') ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) (whiskerRightIso (tensorRightIso₃₃ (hexS S' R' R) S) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S) (whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirrorR S' R' R) S) (assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ ((braid S' R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc R' S' R ⊗ₘ 𝟙 S)) (whiskerRightIso ((tensorRightIso₃₃ (hexS R' S' R) S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ ((braid S' R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightEquivCounit ((assocUnit R' S' R).symm) S) ((braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ ((braid S' R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S)) (whiskerRightIso ((whiskerRightEquivUnit ((assocCounit R R' S').symm) S).symm) (assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R)) (whiskerRightIso ((assocInvNat (braid S' R') (𝟙 R) (𝟙 S)).symm) ((braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `thetaHE₃_eq_HE₄g` (lower module Region6fT20x). -/
theorem thetaHEMirror₃_eq_HE₄g (R R' S S' : B) :
    cyclicShiftMirrorThetaHE₃ R R' S S' = cyclicShiftMirrorThetaHE₄g R R' S S' := by
  unfold cyclicShiftMirrorThetaHE₃ cyclicShiftMirrorThetaHE₄g cyclicShiftMirrorThetaHEThetaL cyclicShiftMirrorThetaHEPair2x cyclicShiftMirrorThetaHEPair2X cyclicShiftMirrorThetaHEThetaR
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The letterwise mirror of `cyclicShiftThetaHE₄` (lower module Region6fT20x). -/
def cyclicShiftMirrorThetaHE₄ (R R' S S' : B) :
    (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S)) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S)) (whiskerRightIso (assocInvNat (𝟙 S') (braid R' R) (𝟙 S)) ((assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S) (whiskerRightIso ((tensorRightIso₃₃ (hexS S' R' R) S).symm) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R))) (whiskerRightIso (whiskerRightIso (cyclicShiftMirrorThetaHEPhiL R R' S S') ((assocInv S' R' R ⊗ₘ 𝟙 S))) ((braid (S' ⊗ R') R ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (assocInvNat (𝟙 S') (𝟙 R') (braid S R)) (assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ (braid (S' ⊗ R') R ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ assocInv S' R' (S ⊗ R)) (whiskerRightIso (tensorIdLeft S' R' (braid S R)) (assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ (braid (S' ⊗ R') R ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaH3dPhiE R R' S S') ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ (braid (S' ⊗ R') R ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ (braid (S' ⊗ R') R ⊗ₘ 𝟙 S)) (whiskerLeftIso ((assocInv R S' R' ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaHEPhiR R R' S S')) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) (whiskerRightIso (tensorRightIso₃₃ (hexS S' R' R) S) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S) (whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirrorR S' R' R) S) (assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ ((braid S' R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc R' S' R ⊗ₘ 𝟙 S)) (whiskerRightIso ((tensorRightIso₃₃ (hexS R' S' R) S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ ((braid S' R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightEquivCounit ((assocUnit R' S' R).symm) S) ((braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ ((braid S' R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S)) (whiskerRightIso ((whiskerRightEquivUnit ((assocCounit R R' S').symm) S).symm) (assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R)) (whiskerRightIso ((assocInvNat (braid S' R') (𝟙 R) (𝟙 S)).symm) ((braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `thetaHE₄g_eq_HE₄` (lower module Region6fT20x). -/
theorem thetaHEMirror₄g_eq_HE₄ (R R' S S' : B) :
    cyclicShiftMirrorThetaHE₄g R R' S S' = cyclicShiftMirrorThetaHE₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHE₄g cyclicShiftMirrorThetaHE₄
  rw [thetaHEThetaRMirror_eq, thetaHEThetaLMirror_eq]

end BraidedMonoidalBicategory
end Cattrace

