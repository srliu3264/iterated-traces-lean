import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT20p

/-!
# Region 6f (mirror), Θ-half, Stage 3, part 20q — H3cᵐ (ii): H3bᵐ substituted, BRK-Aᵐ's tail cut at the split

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02): the mirror of CR's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20q` (md5 157ba86c). The head forms `cyclicShiftMirrorThetaHeadP₂–P₅` with `thetaHeadPMirror₁_eq₂ … ₄_eq₅`.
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

/-- The letterwise mirror of `cyclicShiftThetaHeadP₂` (lower module Region6fT20q). -/
def cyclicShiftMirrorThetaHeadP₂ (R R' S S' : B) :
    (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S ≫ (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc (R' ⊗ S') S R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (whiskerLeftIso ((blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S) (strandBlockHexToHalfLeft S' R R' S).symm) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) (whiskerRightIso (assocCounit (S' ⊗ R) R' S) ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) (whiskerRightIso (assocUnit S' R (R' ⊗ S)) ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ assoc S' R' (S ⊗ R)) (whiskerRightIso (tensorLeftIso₃₃ S' (hexS R' S R)).symm (blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S)))) (assocInv S' R (R' ⊗ S) ≫ ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaMidFrame R R' S S') ((𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S)))) (assocInv S' R (R' ⊗ S) ≫ ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerRightIso (cyclicShiftFrontFrame R' R S' S) (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S))) (assocInv S' R (R' ⊗ S) ≫ ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R)) (blockBraidHalfRBackTail R' R S' S)) (assocInv S' R (R' ⊗ S) ≫ ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerRightIso (cyclicShiftMirrorThetaLCoreL3 R R' S S') ((𝟙 R ⊗ₘ assocInv S' R' S)) ≪≫ slideRAssocInvFree R S R' S') ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerRightEquivCounit ((assocUnit S' R' S).symm) R) (braid ((S' ⊗ R') ⊗ S) R ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaFN1Pre R R' S S' ≪≫ cyclicShiftMirrorThetaFN1TRfar R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 4000000 in
/-- The letterwise mirror of `thetaHeadP₁_eq₂` (lower module Region6fT20q). -/
theorem thetaHeadPMirror₁_eq₂ (R R' S S' : B) :
    cyclicShiftMirrorThetaHeadP₁ R R' S S' = cyclicShiftMirrorThetaHeadP₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHeadP₁ cyclicShiftMirrorThetaHeadP₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The letterwise mirror of `cyclicShiftThetaHeadP₃` (lower module Region6fT20q). -/
def cyclicShiftMirrorThetaHeadP₃ (R R' S S' : B) :
    (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S ≫ (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc (R' ⊗ S') S R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (whiskerLeftIso ((blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S) (strandBlockHexToHalfLeft S' R R' S).symm) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) (whiskerRightIso (assocCounit (S' ⊗ R) R' S) ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) (whiskerRightIso (assocUnit S' R (R' ⊗ S)) ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ assoc S' R' (S ⊗ R)) (whiskerRightIso (tensorLeftIso₃₃ S' (hexS R' S R)).symm (blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S)))) (assocInv S' R (R' ⊗ S) ≫ ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaMidFrame R R' S S') ((𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S)))) (assocInv S' R (R' ⊗ S) ≫ ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerRightIso (cyclicShiftFrontFrame R' R S' S) (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S))) (assocInv S' R (R' ⊗ S) ≫ ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R)) (blockBraidHalfRBackTail R' R S' S)) (assocInv S' R (R' ⊗ S) ≫ ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaL3Slide R R' S S') ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerRightEquivCounit ((assocUnit S' R' S).symm) R) (braid ((S' ⊗ R') ⊗ S) R ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaFN1Pre R R' S S' ≪≫ cyclicShiftMirrorThetaFN1TRfar R R' S S') ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `thetaHeadP₂_eq₃` (lower module Region6fT20q). -/
theorem thetaHeadPMirror₂_eq₃ (R R' S S' : B) :
    cyclicShiftMirrorThetaHeadP₂ R R' S S' = cyclicShiftMirrorThetaHeadP₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHeadP₂ cyclicShiftMirrorThetaHeadP₃
  rw [thetaL3SlideMirror_eq]

/-- The letterwise mirror of `cyclicShiftThetaHeadP₄` (lower module Region6fT20q). -/
def cyclicShiftMirrorThetaHeadP₄ (R R' S S' : B) :
    (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S ≫ (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc (R' ⊗ S') S R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (whiskerLeftIso ((blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S) (strandBlockHexToHalfLeft S' R R' S).symm) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) (whiskerRightIso (assocCounit (S' ⊗ R) R' S) ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) (whiskerRightIso (assocUnit S' R (R' ⊗ S)) ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ assoc S' R' (S ⊗ R)) (whiskerRightIso (tensorLeftIso₃₃ S' (hexS R' S R)).symm (blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S)))) (assocInv S' R (R' ⊗ S) ≫ ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaMidFrame R R' S S') ((𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S)))) (assocInv S' R (R' ⊗ S) ≫ ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerRightIso (cyclicShiftFrontFrame R' R S' S) (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S))) (assocInv S' R (R' ⊗ S) ≫ ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R)) (blockBraidHalfRBackTail R' R S' S)) (assocInv S' R (R' ⊗ S) ≫ ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerLeftIso (assoc S' (R' ⊗ S) R) (whiskerRightIso ((whiskerLeftEquivCounit S' ((assocUnit R' S R).symm)).symm) ((𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S)))) ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (cyclicShiftMirrorThetaH3PentFrame R R' S S')) ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (slideRAssocInvHexSTail R S R' S') ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S))) ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) (whiskerRightIso (slideRAssocInvFreePost R S R' S') ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerRightEquivCounit ((assocUnit S' R' S).symm) R) (braid ((S' ⊗ R') ⊗ S) R ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaFN1Pre R R' S S' ≪≫ cyclicShiftMirrorThetaFN1TRfar R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 4000000 in
/-- The letterwise mirror of `thetaHeadP₃_eq₄` (lower module Region6fT20q). -/
theorem thetaHeadPMirror₃_eq₄ (R R' S S' : B) :
    cyclicShiftMirrorThetaHeadP₃ R R' S S' = cyclicShiftMirrorThetaHeadP₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHeadP₃ cyclicShiftMirrorThetaHeadP₄ cyclicShiftMirrorThetaL3Slide
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The letterwise mirror of `cyclicShiftThetaHeadP₅` (lower module Region6fT20q). -/
def cyclicShiftMirrorThetaHeadP₅ (R R' S S' : B) :
    (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S ≫ (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc (R' ⊗ S') S R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (whiskerLeftIso ((blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S) (strandBlockHexToHalfLeft S' R R' S).symm) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) (whiskerRightIso (assocCounit (S' ⊗ R) R' S) ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) (whiskerRightIso (assocUnit S' R (R' ⊗ S)) ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ assoc S' R' (S ⊗ R)) (whiskerRightIso (tensorLeftIso₃₃ S' (hexS R' S R)).symm (blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S)))) (assocInv S' R (R' ⊗ S) ≫ ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaMidFrame R R' S S') ((𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S)))) (assocInv S' R (R' ⊗ S) ≫ ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerRightIso (cyclicShiftFrontFrame R' R S' S) (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S))) (assocInv S' R (R' ⊗ S) ≫ ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R)) (blockBraidHalfRBackTail R' R S' S)) (assocInv S' R (R' ⊗ S) ≫ ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerLeftIso (assoc S' (R' ⊗ S) R) (whiskerRightIso ((whiskerLeftEquivCounit S' ((assocUnit R' S R).symm)).symm) ((𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S)))) ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (cyclicShiftMirrorThetaH3PentFrame R R' S S')) ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (slideRAssocInvHexSTailA R S R' S') ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S))) ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (whiskerRightIso (tensorLeftIso₃₃ S' (hexS R' S R)) (assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S))) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S))) ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerLeftIso (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (slideRAssocInvHexSTailC R S R' S') ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S))) ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) (whiskerRightIso (slideRAssocInvFreePost R S R' S') ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerRightEquivCounit ((assocUnit S' R' S).symm) R) (braid ((S' ⊗ R') ⊗ S) R ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaFN1Pre R R' S S' ≪≫ cyclicShiftMirrorThetaFN1TRfar R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 4000000 in
/-- The letterwise mirror of `thetaHeadP₄_eq₅` (lower module Region6fT20q). -/
theorem thetaHeadPMirror₄_eq₅ (R R' S S' : B) :
    cyclicShiftMirrorThetaHeadP₄ R R' S S' = cyclicShiftMirrorThetaHeadP₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHeadP₄ cyclicShiftMirrorThetaHeadP₅
  rw [slideRAssocInvHexSTail_split3]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory


end BraidedMonoidalBicategory
end Cattrace

