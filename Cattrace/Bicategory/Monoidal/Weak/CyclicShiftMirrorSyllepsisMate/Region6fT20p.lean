import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT20m
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT20n
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.DemateTransparency

/-!
# Region 6f (mirror), Θ-half, Stage 3, part 20p — H3cᵐ (i): the head up to the far move as a chain on the prefix

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02): the mirror of CR's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20p` (md5 39fbc19b). BRK-Aᵐ's tail cut in three (`slideRAssocInvHexSTailA/C`, `slideRAssocInvHexSTail_split3`), and the head forms `cyclicShiftMirrorThetaHeadP₀`, `P₀'`, `P₁`
with their three equalities.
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

/-- The letterwise mirror of `slideAssocHexRTailA` (lower module Region6fT20p). -/
def slideRAssocInvHexSTailA (X Y Z W : B) :
    (𝟙 W ⊗ₘ assocInv Z Y X) ≫ (𝟙 W ⊗ₘ braid (Z ⊗ Y) X) ≫ assocInv W X (Z ⊗ Y) ≫ (braid W X ⊗ₘ 𝟙 (Z ⊗ Y)) ≫ assocInv (X ⊗ W) Z Y ≅
      (𝟙 W ⊗ₘ assocInv Z Y X) ≫ (𝟙 W ⊗ₘ braid (Z ⊗ Y) X) ≫ (𝟙 W ⊗ₘ assocInv X Z Y) ≫ assocInv W (X ⊗ Z) Y ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ (𝟙 W ⊗ₘ braid (Z ⊗ Y) X) ≫ assocInv W X (Z ⊗ Y)) (whiskerRightIso (tensorIdRight (braid W X) Z Y).symm (assocInv (X ⊗ W) Z Y) ≪≫ assocInvNat (braid W X) (𝟙 Z) (𝟙 Y)) ≪⊗≫
    whiskerLeftIso ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ (𝟙 W ⊗ₘ braid (Z ⊗ Y) X)) (whiskerRightIso (pentRev W X Z Y).symm ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y)) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `slideAssocHexRTailC` (lower module Region6fT20p). -/
def slideRAssocInvHexSTailC (X Y Z W : B) :
    (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ≫ (𝟙 W ⊗ₘ assocInv Z X Y) ≫ (𝟙 W ⊗ₘ (braid Z X ⊗ₘ 𝟙 Y)) ≫ assocInv W (X ⊗ Z) Y ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≅
      (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ≫ (𝟙 W ⊗ₘ assocInv Z X Y)) (whiskerRightIso (assocInvNat (𝟙 W) (braid Z X) (𝟙 Y)) ((assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y))) ≪⊗≫
    whiskerLeftIso ((𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ≫ (𝟙 W ⊗ₘ assocInv Z X Y) ≫ assocInv W (Z ⊗ X) Y) (tensorRightIso₃₃ (hexS W Z X) Y).symm ≪⊗≫
    whiskerLeftIso (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) (whiskerRightIso (pentRev W Z X Y) ((braid (W ⊗ Z) X ⊗ₘ 𝟙 Y) ≫ (assocInv X W Z ⊗ₘ 𝟙 Y))) ≪⊗≫
    whiskerRightIso (assocInvNat (𝟙 W) (𝟙 Z) (braid Y X) ≪≫ whiskerLeftIso (assocInv W Z (Y ⊗ X)) (tensorIdLeft W Z (braid Y X))) (assocInv (W ⊗ Z) X Y ≫ (braid (W ⊗ Z) X ⊗ₘ 𝟙 Y) ≫ (assocInv X W Z ⊗ₘ 𝟙 Y)) ≪⊗≫
    whiskerLeftIso (assocInv W Z (Y ⊗ X)) (whiskerRightIso (hexS (W ⊗ Z) Y X).symm (assocInv X W Z ⊗ₘ 𝟙 Y)) ≪⊗≫
    whiskerRightIso (pentRev W Z Y X).symm (braid ((W ⊗ Z) ⊗ Y) X ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `slideAssocHexRTail_split3` (lower module Region6fT20p). -/
theorem slideRAssocInvHexSTail_split3 (X Y Z W : B) :
    slideRAssocInvHexSTail X Y Z W = slideRAssocInvHexSTailA X Y Z W ≪⊗≫
      whiskerRightIso (tensorLeftIso₃₃ W (hexS Z Y X)) (assocInv W (X ⊗ Z) Y ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y)) ≪⊗≫
      slideRAssocInvHexSTailC X Y Z W := by
  unfold slideRAssocInvHexSTail slideRAssocInvHexSTailA slideRAssocInvHexSTailC
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The letterwise mirror of `cyclicShiftThetaHeadP₀` (lower module Region6fT20p). -/
def cyclicShiftMirrorThetaHeadP₀ (R R' S S' : B) :
    (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S ≫ (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc (R' ⊗ S') S R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (cyclicShiftMirrorThetaPSideLeftF R R' S S') ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) (whiskerRightIso (slideRAssocInvFree R S R' S') ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerRightEquivCounit ((assocUnit S' R' S).symm) R) (braid ((S' ⊗ R') ⊗ S) R ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaFN1Pre R R' S S' ≪≫ cyclicShiftMirrorThetaFN1TRfar R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 4000000 in
/-- The letterwise mirror of `thetaHeadA'_eq_P₀` (lower module Region6fT20p). -/
theorem thetaHeadA'Mirror_eq_P₀ (R R' S S' : B) :
    cyclicShiftMirrorThetaHeadA' R R' S S' = (Iso.refl _ ≪⊗≫
      whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) (whiskerLeftIso (assocInv (S' ⊗ R) R' S) (whiskerRightIso (whiskerLeftIso (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) (cyclicShiftMirrorPBrickPFrame S S' R R').symm) (assocInv R R' (S ⊗ S')))) ≪⊗≫
      whiskerRightIso (cyclicShiftMirrorThetaHeadP₀ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
      Iso.refl _ : cyclicShiftMirrorOpenWord₀Θ R R' S S' ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc (R' ⊗ S') S R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) := by
  unfold cyclicShiftMirrorThetaHeadA' cyclicShiftMirrorThetaLRestA' cyclicShiftMirrorThetaHeadP₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The letterwise mirror of `cyclicShiftThetaHeadP₀'` (lower module Region6fT20p). -/
def cyclicShiftMirrorThetaHeadP₀' (R R' S S' : B) :
    (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S ≫ (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc (R' ⊗ S') S R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (whiskerLeftIso ((blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S) (strandBlockHexToHalfLeft S' R R' S).symm) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) (whiskerRightIso (assocCounit (S' ⊗ R) R' S) ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) (whiskerRightIso (assocUnit S' R (R' ⊗ S)) ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerRightIso (cyclicShiftMirrorThetaFPartFrame R R' S S') (assocInv S' R (R' ⊗ S) ≫ ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ≫ (assoc S' R' S ⊗ₘ 𝟙 R))) (cyclicShiftMirrorThetaLCoreL3 R R' S S')) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) (whiskerRightIso (slideRAssocInvFree R S R' S') ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerRightEquivCounit ((assocUnit S' R' S).symm) R) (braid ((S' ⊗ R') ⊗ S) R ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaFN1Pre R R' S S' ≪≫ cyclicShiftMirrorThetaFN1TRfar R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 4000000 in
/-- The letterwise mirror of `thetaHeadP₀_eq₀'` (lower module Region6fT20p). -/
theorem thetaHeadPMirror₀_eq₀' (R R' S S' : B) :
    cyclicShiftMirrorThetaHeadP₀ R R' S S' = cyclicShiftMirrorThetaHeadP₀' R R' S S' := by
  unfold cyclicShiftMirrorThetaHeadP₀ cyclicShiftMirrorThetaHeadP₀' cyclicShiftMirrorThetaPSideLeftF
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The letterwise mirror of `cyclicShiftThetaHeadP₁` (lower module Region6fT20p). -/
def cyclicShiftMirrorThetaHeadP₁ (R R' S S' : B) :
    (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S ≫ (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc (R' ⊗ S') S R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (assocInv (R' ⊗ S') R S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assoc R (R' ⊗ S') S) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (whiskerLeftIso ((blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S) (strandBlockHexToHalfLeft S' R R' S).symm) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) (whiskerRightIso (assocCounit (S' ⊗ R) R' S) ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) (whiskerRightIso (assocUnit S' R (R' ⊗ S)) ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ assoc S' R' (S ⊗ R)) (whiskerRightIso (tensorLeftIso₃₃ S' (hexS R' S R)).symm (blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S)))) (assocInv S' R (R' ⊗ S) ≫ ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaMidFrame R R' S S') ((𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S)))) (assocInv S' R (R' ⊗ S) ≫ ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerRightIso (cyclicShiftFrontFrame R' R S' S) (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S))) (assocInv S' R (R' ⊗ S) ≫ ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R)) (blockBraidHalfRBackTail R' R S' S)) (assocInv S' R (R' ⊗ S) ≫ ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S)))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ≫ (assoc S' R' S ⊗ₘ 𝟙 R))) (cyclicShiftMirrorThetaLCoreL3 R R' S S')) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) (whiskerRightIso (slideRAssocInvFree R S R' S') ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerRightEquivCounit ((assocUnit S' R' S).symm) R) (braid ((S' ⊗ R') ⊗ S) R ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaFN1Pre R R' S S' ≪≫ cyclicShiftMirrorThetaFN1TRfar R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 4000000 in
/-- The letterwise mirror of `thetaHeadP₀'_eq₁` (lower module Region6fT20p). -/
theorem thetaHeadPMirror₀'_eq₁ (R R' S S' : B) :
    cyclicShiftMirrorThetaHeadP₀' R R' S S' = cyclicShiftMirrorThetaHeadP₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHeadP₀' cyclicShiftMirrorThetaHeadP₁ cyclicShiftMirrorThetaFPartFrame
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory


end BraidedMonoidalBicategory
end Cattrace

