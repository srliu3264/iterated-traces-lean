import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT20u

/-!
# Region 6f (mirror), Θ-half, Stage 3, part 20v — H3dᵐ (iii): the split exchanged back to the merge; the block hexagon cancelled

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02): the mirror of CR's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20v` (md5 404480b7). The pairs `cyclicShiftMirrorThetaH3dPair3/4/C`; result `thetaHeadPcMirror_eq_d : cyclicShiftMirrorThetaHeadPc = cyclicShiftMirrorThetaHeadPd` and
`thetaHeadA'Mirror_eq_d`.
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

/-- The letterwise mirror of `cyclicShiftThetaH3dPair3` (lower module Region6fT20v). -/
def cyclicShiftMirrorThetaH3dPair3 (R R' S S' : B) :=
  whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R) (whiskerLeftIso (assocInv (S' ⊗ R') S R ≫ braid ((S' ⊗ R') ⊗ S) R ≫ assocInv R (S' ⊗ R') S) (cyclicShiftMirrorThetaH3dPhiS R R' S S') ≪≫ whiskerRightIso (hexS (S' ⊗ R') S R) (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S)))

/-- The letterwise mirror of `cyclicShiftThetaH3dPair3x` (lower module Region6fT20v). -/
def cyclicShiftMirrorThetaH3dPair3x (R R' S S' : B) :=
  whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R) (whiskerRightIso (hexS (S' ⊗ R') S R) ((assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪≫ whiskerLeftIso ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (braid (S' ⊗ R') R ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaH3dPhiS R R' S S'))

/-- The letterwise mirror of `thetaH3dPair3_eq` (lower module Region6fT20v). -/
theorem thetaH3dPair3Mirror_eq (R R' S S' : B) :
    cyclicShiftMirrorThetaH3dPair3 R R' S S' = cyclicShiftMirrorThetaH3dPair3x R R' S S' := by
  unfold cyclicShiftMirrorThetaH3dPair3 cyclicShiftMirrorThetaH3dPair3x
  exact congrArg (whiskerLeftIso _) (whiskerIso_exchange_left_right _ _)

/-- The letterwise mirror of `cyclicShiftThetaHeadQ₄a` (lower module Region6fT20v). -/
def cyclicShiftMirrorThetaHeadQ₄a (R R' S S' : B) :
    (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S ≫ (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc (R' ⊗ S') S R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (whiskerLeftIso ((blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S) (strandBlockHexToHalfLeft S' R R' S).symm) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) (whiskerRightIso (assocCounit (S' ⊗ R) R' S) ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) (whiskerRightIso (assocUnit S' R (R' ⊗ S)) ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (blockBraidFront R' S S' R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaMidFrameDemate R R' S S') ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S)) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerRightIso (cyclicShiftFrontFrame R' R S' S) (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S)) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S))) (whiskerRightIso (cyclicShiftMirrorThetaH3PhiM R R' S S') ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (slideRAssocInvHexSTailD R S R' S') ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S))) ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (whiskerLeftIso (assocInv S' R' (S ⊗ R)) (whiskerRightIso (hexS (S' ⊗ R') S R).symm (assocInv R S' R' ⊗ₘ 𝟙 S))) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S))) ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerRightIso (cyclicShiftMirrorThetaH3dPhiE R R' S S') (assocInv (S' ⊗ R') S R)) (braid ((S' ⊗ R') ⊗ S) R ≫ assocInv R (S' ⊗ R') S ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    cyclicShiftMirrorThetaH3dPair3 R R' S S' ≪⊗≫ whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaFN1Pre₅₆ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaFN1TRfar R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 4000000 in
/-- The letterwise mirror of `thetaHeadQ₄_eqQ₄a` (lower module Region6fT20v). -/
theorem thetaHeadQMirror₄_eqQ₄a (R R' S S' : B) :
    cyclicShiftMirrorThetaHeadQ₄ R R' S S' = cyclicShiftMirrorThetaHeadQ₄a R R' S S' := by
  unfold cyclicShiftMirrorThetaHeadQ₄ cyclicShiftMirrorThetaHeadQ₄a cyclicShiftMirrorThetaH3dPair3
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The letterwise mirror of `cyclicShiftThetaHeadQ₄b` (lower module Region6fT20v). -/
def cyclicShiftMirrorThetaHeadQ₄b (R R' S S' : B) :
    (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S ≫ (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc (R' ⊗ S') S R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (whiskerLeftIso ((blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S) (strandBlockHexToHalfLeft S' R R' S).symm) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) (whiskerRightIso (assocCounit (S' ⊗ R) R' S) ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) (whiskerRightIso (assocUnit S' R (R' ⊗ S)) ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (blockBraidFront R' S S' R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaMidFrameDemate R R' S S') ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S)) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerRightIso (cyclicShiftFrontFrame R' R S' S) (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S)) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S))) (whiskerRightIso (cyclicShiftMirrorThetaH3PhiM R R' S S') ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (slideRAssocInvHexSTailD R S R' S') ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S))) ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (whiskerLeftIso (assocInv S' R' (S ⊗ R)) (whiskerRightIso (hexS (S' ⊗ R') S R).symm (assocInv R S' R' ⊗ₘ 𝟙 S))) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S))) ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerRightIso (cyclicShiftMirrorThetaH3dPhiE R R' S S') (assocInv (S' ⊗ R') S R)) (braid ((S' ⊗ R') ⊗ S) R ≫ assocInv R (S' ⊗ R') S ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    cyclicShiftMirrorThetaH3dPair3x R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaFN1Pre₅₆ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaFN1TRfar R R' S S') ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `thetaHeadQ₄a_eqQ₄b` (lower module Region6fT20v). -/
theorem thetaHeadQMirror₄a_eqQ₄b (R R' S S' : B) :
    cyclicShiftMirrorThetaHeadQ₄a R R' S S' = cyclicShiftMirrorThetaHeadQ₄b R R' S S' := by
  unfold cyclicShiftMirrorThetaHeadQ₄a cyclicShiftMirrorThetaHeadQ₄b
  rw [thetaH3dPair3Mirror_eq]

/-- The letterwise mirror of `cyclicShiftThetaHeadQ₅` (lower module Region6fT20v). -/
def cyclicShiftMirrorThetaHeadQ₅ (R R' S S' : B) :
    (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S ≫ (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc (R' ⊗ S') S R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (whiskerLeftIso ((blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S) (strandBlockHexToHalfLeft S' R R' S).symm) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) (whiskerRightIso (assocCounit (S' ⊗ R) R' S) ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) (whiskerRightIso (assocUnit S' R (R' ⊗ S)) ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (blockBraidFront R' S S' R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaMidFrameDemate R R' S S') ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S)) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerRightIso (cyclicShiftFrontFrame R' R S' S) (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S)) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S))) (whiskerRightIso (cyclicShiftMirrorThetaH3PhiM R R' S S') ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (slideRAssocInvHexSTailD R S R' S') ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S))) ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (whiskerLeftIso (assocInv S' R' (S ⊗ R)) (whiskerRightIso (hexS (S' ⊗ R') S R).symm (assocInv R S' R' ⊗ₘ 𝟙 S))) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S))) ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerRightIso (cyclicShiftMirrorThetaH3dPhiE R R' S S') (assocInv (S' ⊗ R') S R)) (braid ((S' ⊗ R') ⊗ S) R ≫ assocInv R (S' ⊗ R') S ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R) (whiskerRightIso (hexS (S' ⊗ R') S R) ((assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (braid (S' ⊗ R') R ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaH3dPhiS R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaFN1Pre₅₆ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaFN1TRfar R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 4000000 in
/-- The letterwise mirror of `thetaHeadQ₄b_eq_Q₅` (lower module Region6fT20v). -/
theorem thetaHeadQMirror₄b_eq_Q₅ (R R' S S' : B) :
    cyclicShiftMirrorThetaHeadQ₄b R R' S S' = cyclicShiftMirrorThetaHeadQ₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHeadQ₄b cyclicShiftMirrorThetaHeadQ₅ cyclicShiftMirrorThetaH3dPair3x
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The letterwise mirror of `cyclicShiftThetaH3dPair4` (lower module Region6fT20v). -/
def cyclicShiftMirrorThetaH3dPair4 (R R' S S' : B) :=
  whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaH3dPhiE R R' S S') ((assocInv (S' ⊗ R') S R ≫ braid ((S' ⊗ R') ⊗ S) R ≫ assocInv R (S' ⊗ R') S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪≫ whiskerLeftIso (assoc (S' ⊗ R') S R) (whiskerRightIso (hexS (S' ⊗ R') S R) ((assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))))

/-- The letterwise mirror of `cyclicShiftThetaH3dPair4x` (lower module Region6fT20v). -/
def cyclicShiftMirrorThetaH3dPair4x (R R' S S' : B) :=
  whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) (whiskerLeftIso ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ assocInv S' R' (S ⊗ R)) (whiskerRightIso (hexS (S' ⊗ R') S R) ((assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪≫ whiskerRightIso (cyclicShiftMirrorThetaH3dPhiE R R' S S') (((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (braid (S' ⊗ R') R ⊗ₘ 𝟙 S)) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))))

/-- The letterwise mirror of `thetaH3dPair4_eq` (lower module Region6fT20v). -/
theorem thetaH3dPair4Mirror_eq (R R' S S' : B) :
    cyclicShiftMirrorThetaH3dPair4 R R' S S' = cyclicShiftMirrorThetaH3dPair4x R R' S S' := by
  unfold cyclicShiftMirrorThetaH3dPair4 cyclicShiftMirrorThetaH3dPair4x
  exact congrArg (whiskerLeftIso _) (whiskerIso_exchange_left_right _ _).symm

/-- The letterwise mirror of `cyclicShiftThetaHeadQ₅a` (lower module Region6fT20v). -/
def cyclicShiftMirrorThetaHeadQ₅a (R R' S S' : B) :
    (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S ≫ (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc (R' ⊗ S') S R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (whiskerLeftIso ((blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S) (strandBlockHexToHalfLeft S' R R' S).symm) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) (whiskerRightIso (assocCounit (S' ⊗ R) R' S) ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) (whiskerRightIso (assocUnit S' R (R' ⊗ S)) ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (blockBraidFront R' S S' R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaMidFrameDemate R R' S S') ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S)) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerRightIso (cyclicShiftFrontFrame R' R S' S) (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S)) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S))) (whiskerRightIso (cyclicShiftMirrorThetaH3PhiM R R' S S') ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (slideRAssocInvHexSTailD R S R' S') ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S))) ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (whiskerLeftIso (assocInv S' R' (S ⊗ R)) (whiskerRightIso (hexS (S' ⊗ R') S R).symm (assocInv R S' R' ⊗ₘ 𝟙 S))) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S))) ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    cyclicShiftMirrorThetaH3dPair4 R R' S S' ≪⊗≫ whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (braid (S' ⊗ R') R ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaH3dPhiS R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaFN1Pre₅₆ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaFN1TRfar R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 4000000 in
/-- The letterwise mirror of `thetaHeadQ₅_eqQ₅a` (lower module Region6fT20v). -/
theorem thetaHeadQMirror₅_eqQ₅a (R R' S S' : B) :
    cyclicShiftMirrorThetaHeadQ₅ R R' S S' = cyclicShiftMirrorThetaHeadQ₅a R R' S S' := by
  unfold cyclicShiftMirrorThetaHeadQ₅ cyclicShiftMirrorThetaHeadQ₅a cyclicShiftMirrorThetaH3dPair4
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The letterwise mirror of `cyclicShiftThetaHeadQ₅b` (lower module Region6fT20v). -/
def cyclicShiftMirrorThetaHeadQ₅b (R R' S S' : B) :
    (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S ≫ (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc (R' ⊗ S') S R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (whiskerLeftIso ((blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S) (strandBlockHexToHalfLeft S' R R' S).symm) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) (whiskerRightIso (assocCounit (S' ⊗ R) R' S) ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) (whiskerRightIso (assocUnit S' R (R' ⊗ S)) ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (blockBraidFront R' S S' R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaMidFrameDemate R R' S S') ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S)) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerRightIso (cyclicShiftFrontFrame R' R S' S) (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S)) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S))) (whiskerRightIso (cyclicShiftMirrorThetaH3PhiM R R' S S') ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (slideRAssocInvHexSTailD R S R' S') ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S))) ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (whiskerLeftIso (assocInv S' R' (S ⊗ R)) (whiskerRightIso (hexS (S' ⊗ R') S R).symm (assocInv R S' R' ⊗ₘ 𝟙 S))) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S))) ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    cyclicShiftMirrorThetaH3dPair4x R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (braid (S' ⊗ R') R ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaH3dPhiS R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaFN1Pre₅₆ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaFN1TRfar R R' S S') ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `thetaHeadQ₅a_eqQ₅b` (lower module Region6fT20v). -/
theorem thetaHeadQMirror₅a_eqQ₅b (R R' S S' : B) :
    cyclicShiftMirrorThetaHeadQ₅a R R' S S' = cyclicShiftMirrorThetaHeadQ₅b R R' S S' := by
  unfold cyclicShiftMirrorThetaHeadQ₅a cyclicShiftMirrorThetaHeadQ₅b
  rw [thetaH3dPair4Mirror_eq]

/-- The letterwise mirror of `cyclicShiftThetaHeadQ₆` (lower module Region6fT20v). -/
def cyclicShiftMirrorThetaHeadQ₆ (R R' S S' : B) :
    (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S ≫ (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc (R' ⊗ S') S R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (whiskerLeftIso ((blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S) (strandBlockHexToHalfLeft S' R R' S).symm) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) (whiskerRightIso (assocCounit (S' ⊗ R) R' S) ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) (whiskerRightIso (assocUnit S' R (R' ⊗ S)) ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (blockBraidFront R' S S' R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaMidFrameDemate R R' S S') ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S)) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerRightIso (cyclicShiftFrontFrame R' R S' S) (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S)) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S))) (whiskerRightIso (cyclicShiftMirrorThetaH3PhiM R R' S S') ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (slideRAssocInvHexSTailD R S R' S') ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S))) ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (whiskerLeftIso (assocInv S' R' (S ⊗ R)) (whiskerRightIso (hexS (S' ⊗ R') S R).symm (assocInv R S' R' ⊗ₘ 𝟙 S))) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S))) ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ assocInv S' R' (S ⊗ R)) (whiskerRightIso (hexS (S' ⊗ R') S R) ((assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaH3dPhiE R R' S S') ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (braid (S' ⊗ R') R ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (braid (S' ⊗ R') R ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaH3dPhiS R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaFN1Pre₅₆ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaFN1TRfar R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 4000000 in
/-- The letterwise mirror of `thetaHeadQ₅b_eq_Q₆` (lower module Region6fT20v). -/
theorem thetaHeadQMirror₅b_eq_Q₆ (R R' S S' : B) :
    cyclicShiftMirrorThetaHeadQ₅b R R' S S' = cyclicShiftMirrorThetaHeadQ₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHeadQ₅b cyclicShiftMirrorThetaHeadQ₆ cyclicShiftMirrorThetaH3dPair4x
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The letterwise mirror of `cyclicShiftThetaH3dPairC` (lower module Region6fT20v). -/
def cyclicShiftMirrorThetaH3dPairC (R R' S S' : B) :=
  whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ assocInv S' R' (S ⊗ R)) (whiskerRightIso ((hexS (S' ⊗ R') S R).symm ≪≫ hexS (S' ⊗ R') S R) ((assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))))

/-- The letterwise mirror of `cyclicShiftThetaH3dPairCx` (lower module Region6fT20v). -/
def cyclicShiftMirrorThetaH3dPairCx (R R' S S' : B) :=
  whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ assocInv S' R' (S ⊗ R)) (whiskerRightIso (Iso.refl ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (braid (S' ⊗ R') R ⊗ₘ 𝟙 S))) ((assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))))

/-- The letterwise mirror of `thetaH3dPairC_eq` (lower module Region6fT20v). -/
theorem thetaH3dPairCMirror_eq (R R' S S' : B) :
    cyclicShiftMirrorThetaH3dPairC R R' S S' = cyclicShiftMirrorThetaH3dPairCx R R' S S' := by
  unfold cyclicShiftMirrorThetaH3dPairC cyclicShiftMirrorThetaH3dPairCx
  rw [Iso.symm_self_id]

/-- The letterwise mirror of `cyclicShiftThetaHeadQ₆c` (lower module Region6fT20v). -/
def cyclicShiftMirrorThetaHeadQ₆c (R R' S S' : B) :
    (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S ≫ (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc (R' ⊗ S') S R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (whiskerLeftIso ((blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S) (strandBlockHexToHalfLeft S' R R' S).symm) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) (whiskerRightIso (assocCounit (S' ⊗ R) R' S) ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) (whiskerRightIso (assocUnit S' R (R' ⊗ S)) ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (blockBraidFront R' S S' R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaMidFrameDemate R R' S S') ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S)) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerRightIso (cyclicShiftFrontFrame R' R S' S) (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S)) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S))) (whiskerRightIso (cyclicShiftMirrorThetaH3PhiM R R' S S') ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (slideRAssocInvHexSTailD R S R' S') ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S))) ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    cyclicShiftMirrorThetaH3dPairC R R' S S' ≪⊗≫ whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaH3dPhiE R R' S S') ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (braid (S' ⊗ R') R ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (braid (S' ⊗ R') R ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaH3dPhiS R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaFN1Pre₅₆ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaFN1TRfar R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 4000000 in
/-- The letterwise mirror of `thetaHeadQ₆_eq₆c` (lower module Region6fT20v). -/
theorem thetaHeadQMirror₆_eq₆c (R R' S S' : B) :
    cyclicShiftMirrorThetaHeadQ₆ R R' S S' = cyclicShiftMirrorThetaHeadQ₆c R R' S S' := by
  unfold cyclicShiftMirrorThetaHeadQ₆ cyclicShiftMirrorThetaHeadQ₆c cyclicShiftMirrorThetaH3dPairC
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The letterwise mirror of `cyclicShiftThetaHeadQ₆d` (lower module Region6fT20v). -/
def cyclicShiftMirrorThetaHeadQ₆d (R R' S S' : B) :
    (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S ≫ (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc (R' ⊗ S') S R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (whiskerLeftIso ((blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S) (strandBlockHexToHalfLeft S' R R' S).symm) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) (whiskerRightIso (assocCounit (S' ⊗ R) R' S) ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) (whiskerRightIso (assocUnit S' R (R' ⊗ S)) ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (blockBraidFront R' S S' R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaMidFrameDemate R R' S S') ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S)) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerRightIso (cyclicShiftFrontFrame R' R S' S) (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S)) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S))) (whiskerRightIso (cyclicShiftMirrorThetaH3PhiM R R' S S') ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (slideRAssocInvHexSTailD R S R' S') ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S))) ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    cyclicShiftMirrorThetaH3dPairCx R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaH3dPhiE R R' S S') ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (braid (S' ⊗ R') R ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (braid (S' ⊗ R') R ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaH3dPhiS R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaFN1Pre₅₆ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaFN1TRfar R R' S S') ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `thetaHeadQ₆c_eq₆d` (lower module Region6fT20v). -/
theorem thetaHeadQMirror₆c_eq₆d (R R' S S' : B) :
    cyclicShiftMirrorThetaHeadQ₆c R R' S S' = cyclicShiftMirrorThetaHeadQ₆d R R' S S' := by
  unfold cyclicShiftMirrorThetaHeadQ₆c cyclicShiftMirrorThetaHeadQ₆d
  rw [thetaH3dPairCMirror_eq]

/-- The letterwise mirror of `cyclicShiftThetaHeadPd` (lower module Region6fT20v). -/
def cyclicShiftMirrorThetaHeadPd (R R' S S' : B) :
    (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S ≫ (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc (R' ⊗ S') S R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (whiskerLeftIso ((blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S) (strandBlockHexToHalfLeft S' R R' S).symm) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) (whiskerRightIso (assocCounit (S' ⊗ R) R' S) ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) (whiskerRightIso (assocUnit S' R (R' ⊗ S)) ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (blockBraidFront R' S S' R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaMidFrameDemate R R' S S') ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S)) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerRightIso (cyclicShiftFrontFrame R' R S' S) (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S)) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S))) (whiskerRightIso (cyclicShiftMirrorThetaH3PhiM R R' S S') ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (slideRAssocInvHexSTailD R S R' S') ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S))) ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaH3dPhiE R R' S S') ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (braid (S' ⊗ R') R ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (braid (S' ⊗ R') R ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaH3dPhiS R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaFN1Pre₅₆ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaFN1TRfar R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 4000000 in
/-- The letterwise mirror of `thetaHeadQ₆d_eq_d` (lower module Region6fT20v). -/
theorem thetaHeadQMirror₆d_eq_d (R R' S S' : B) :
    cyclicShiftMirrorThetaHeadQ₆d R R' S S' = cyclicShiftMirrorThetaHeadPd R R' S S' := by
  unfold cyclicShiftMirrorThetaHeadQ₆d cyclicShiftMirrorThetaHeadPd cyclicShiftMirrorThetaH3dPairCx
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The letterwise mirror of `thetaHeadPc_eq_d` (lower module Region6fT20v). -/
theorem thetaHeadPcMirror_eq_d (R R' S S' : B) :
    cyclicShiftMirrorThetaHeadPc R R' S S' = cyclicShiftMirrorThetaHeadPd R R' S S' := by
  rw [thetaHeadPcMirror_eq_Qc, thetaHeadQcMirror_eq₀, thetaHeadQMirror₀_eqQ₀a, thetaHeadQMirror₀a_eqQ₀b, thetaHeadQMirror₀b_eq_Q₂, thetaHeadQMirror₂_eq₃g, thetaHeadQMirror₃g_eq₃, thetaHeadQMirror₃_eq₄g, thetaHeadQMirror₄g_eq₄, thetaHeadQMirror₄_eqQ₄a, thetaHeadQMirror₄a_eqQ₄b, thetaHeadQMirror₄b_eq_Q₅, thetaHeadQMirror₅_eqQ₅a, thetaHeadQMirror₅a_eqQ₅b, thetaHeadQMirror₅b_eq_Q₆, thetaHeadQMirror₆_eq₆c, thetaHeadQMirror₆c_eq₆d, thetaHeadQMirror₆d_eq_d]

/-- The letterwise mirror of `thetaHeadA'_eq_d` (lower module Region6fT20v). -/
theorem thetaHeadA'Mirror_eq_d (R R' S S' : B) :
    cyclicShiftMirrorThetaHeadA' R R' S S' = (Iso.refl _ ≪⊗≫
      whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) (whiskerLeftIso (assocInv (S' ⊗ R) R' S) (whiskerRightIso (whiskerLeftIso (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) (cyclicShiftMirrorPBrickPFrame S S' R R').symm) (assocInv R R' (S ⊗ S')))) ≪⊗≫
      whiskerRightIso (cyclicShiftMirrorThetaHeadPd R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
      Iso.refl _ : cyclicShiftMirrorOpenWord₀Θ R R' S S' ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc (R' ⊗ S') S R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) := by
  rw [thetaHeadA'Mirror_eq_c, thetaHeadPcMirror_eq_d]


end BraidedMonoidalBicategory
end Cattrace

