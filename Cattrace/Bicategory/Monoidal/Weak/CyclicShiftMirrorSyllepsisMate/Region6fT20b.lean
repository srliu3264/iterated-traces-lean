import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT20a
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f3d1
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT14
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.BrickBreenBridge

/-!
# Region 6f (mirror), Θ-half, Stage 3, part 20b — the letter slides of slide_Zᵐ and slide_Vᵐ elementarised

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02): the mirror of CR's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20b` (md5 f43a19fd). The right-strand whisker slides of Region6fT20aᵐ with a braiding
as the letter: the bare slide `braidNat (braid Y₂ Y₁) (𝟙 S)` inside is the mirror chain's Yang–Baxter cell by the Breen bridge
`braidNat_fst_eq_viaBreenR` (BrickBreenBridge: `braidNatFstViaBreenR Y₂ Y₁ S = hexSVar₁ ; (breenFramedIsoMirrorR Y₂ Y₁ S)⁻¹ ; hexSVar₁⁻¹`):
`slideRWhiskerRightHexSBreen`, `slideRWhiskerRightFreeBreen`, `slideRWhiskerLeftHexSBreen`, `slideRWhiskerLeftFreeBreen`, with the four equalities
(generic, at CR's argument lists). Then the two slide cells of the mirror chains with their two letter slides in this form:
`cyclicShiftMirrorSlideZMidE` (= `cyclicShiftMirrorSlideZMid`, Region6f3d1ᵐ) and `cyclicShiftMirrorSlideVMidE` (= `cyclicShiftMirrorSlideVMid`,
Region6fT14ᵐ), with `slideZMidMirror_eq_E`, `slideVMidMirror_eq_E` (unfold and four rewrites, as CR's).
A letterwise transcription (generator `BB/cs/s3/gen_region.py` on the generic mirror `gm.py`: objects reversed, `assoc ↔ assocInv`, `hexR ↔ hexS`, `hexRTgt ↔ hexSTgt`, `assocNat ↔ assocInvNat`, `whiskerNatLeft ↔ whiskerNatRight`, `tensorLeftComp S f g ↦ tensorRightComp fᵐ gᵐ S`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `braidNatSndViaBreen X Y Z ↦ braidNatFstViaBreenR Z Y X`, `cyclicShiftX ↦ cyclicShiftMirrorX` at the same `R R' S S'`; the generic slide forms keep the lower argument lists).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letterwise mirror of `slideWhiskerLeftHexRBreen` (lower module Region6fT20b). -/
def slideRWhiskerRightHexSBreen (S X Y₁ Y₂ : B) :
    assocInv (Y₂ ⊗ Y₁) X S ≫ ((braid Y₂ Y₁ ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 S) ≫ braid ((Y₁ ⊗ Y₂) ⊗ X) S ≫ assocInv S (Y₁ ⊗ Y₂) X ≅
      assocInv (Y₂ ⊗ Y₁) X S ≫ braid ((Y₂ ⊗ Y₁) ⊗ X) S ≫ (𝟙 S ⊗ₘ (braid Y₂ Y₁ ⊗ₘ 𝟙 X)) ≫ assocInv S (Y₁ ⊗ Y₂) X :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (assocInvNat (braid Y₂ Y₁) (𝟙 X) (𝟙 S)).symm (braid ((Y₁ ⊗ Y₂) ⊗ X) S ≫ assocInv S (Y₁ ⊗ Y₂) X) ≪⊗≫
    whiskerLeftIso (braid Y₂ Y₁ ⊗ₘ (𝟙 X ⊗ₘ 𝟙 S)) (hexS (Y₁ ⊗ Y₂) X S) ≪⊗≫
    whiskerRightIso (whiskerNatLeft (braid Y₂ Y₁) (braidNat (𝟙 X) (𝟙 S))) (assocInv (Y₁ ⊗ Y₂) S X ≫ (braid (Y₁ ⊗ Y₂) S ⊗ₘ 𝟙 X)) ≪⊗≫
    whiskerLeftIso (𝟙 (Y₂ ⊗ Y₁) ⊗ₘ braid X S) (whiskerRightIso (assocInvNat (braid Y₂ Y₁) (𝟙 S) (𝟙 X)) (braid (Y₁ ⊗ Y₂) S ⊗ₘ 𝟙 X)) ≪⊗≫
    whiskerLeftIso ((𝟙 (Y₂ ⊗ Y₁) ⊗ₘ braid X S) ≫ assocInv (Y₂ ⊗ Y₁) S X) (whiskerNatRight (braidNatFstViaBreenR Y₂ Y₁ S) (𝟙 X)) ≪⊗≫
    whiskerRightIso (hexS (Y₂ ⊗ Y₁) X S).symm ((𝟙 S ⊗ₘ braid Y₂ Y₁) ⊗ₘ 𝟙 X) ≪⊗≫
    whiskerLeftIso (assocInv (Y₂ ⊗ Y₁) X S ≫ braid ((Y₂ ⊗ Y₁) ⊗ X) S) (assocInvNat (𝟙 S) (braid Y₂ Y₁) (𝟙 X)).symm ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `slideWhiskerLeftHexR_breen` (lower module Region6fT20b). -/
theorem slideRWhiskerRightHexS_breen (S X Y₁ Y₂ : B) :
    slideRWhiskerRightHexS S X (braid Y₂ Y₁) = slideRWhiskerRightHexSBreen S X Y₁ Y₂ := by
  unfold slideRWhiskerRightHexS slideRWhiskerRightHexSBreen
  rw [braidNat_fst_eq_viaBreenR]

/-- The letterwise mirror of `slideWhiskerLeftFreeBreen` (lower module Region6fT20b). -/
def slideRWhiskerRightFreeBreen (S X Y₁ Y₂ : B) :
    ((braid Y₂ Y₁ ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 S) ≫ braid ((Y₁ ⊗ Y₂) ⊗ X) S ≅
      braid ((Y₂ ⊗ Y₁) ⊗ X) S ≫ (𝟙 S ⊗ₘ (braid Y₂ Y₁ ⊗ₘ 𝟙 X)) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (assocUnit (Y₂ ⊗ Y₁) X S) (((braid Y₂ Y₁ ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 S) ≫ braid ((Y₁ ⊗ Y₂) ⊗ X) S) ≪⊗≫
    whiskerLeftIso (assoc (Y₂ ⊗ Y₁) X S ≫ assocInv (Y₂ ⊗ Y₁) X S ≫ ((braid Y₂ Y₁ ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 S) ≫ braid ((Y₁ ⊗ Y₂) ⊗ X) S) ((assocCounit S (Y₁ ⊗ Y₂) X).symm) ≪⊗≫
    whiskerLeftIso (assoc (Y₂ ⊗ Y₁) X S) (whiskerRightIso (slideRWhiskerRightHexSBreen S X Y₁ Y₂) (assoc S (Y₁ ⊗ Y₂) X)) ≪⊗≫
    whiskerLeftIso (assoc (Y₂ ⊗ Y₁) X S ≫ assocInv (Y₂ ⊗ Y₁) X S ≫ braid ((Y₂ ⊗ Y₁) ⊗ X) S ≫ (𝟙 S ⊗ₘ (braid Y₂ Y₁ ⊗ₘ 𝟙 X))) (assocCounit S (Y₁ ⊗ Y₂) X) ≪⊗≫
    whiskerRightIso ((assocUnit (Y₂ ⊗ Y₁) X S).symm) (braid ((Y₂ ⊗ Y₁) ⊗ X) S ≫ (𝟙 S ⊗ₘ (braid Y₂ Y₁ ⊗ₘ 𝟙 X))) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `slideWhiskerLeftFree_breen` (lower module Region6fT20b). -/
theorem slideRWhiskerRightFree_breen (S X Y₁ Y₂ : B) :
    slideRWhiskerRightFree S X (braid Y₂ Y₁) = slideRWhiskerRightFreeBreen S X Y₁ Y₂ := by
  unfold slideRWhiskerRightFree slideRWhiskerRightFreeBreen
  rw [slideRWhiskerRightHexS_breen]

/-- The letterwise mirror of `slideWhiskerRightHexRBreen` (lower module Region6fT20b). -/
def slideRWhiskerLeftHexSBreen (S X₁ X₂ Z : B) :
    assocInv Z (X₂ ⊗ X₁) S ≫ ((𝟙 Z ⊗ₘ braid X₂ X₁) ⊗ₘ 𝟙 S) ≫ braid (Z ⊗ (X₁ ⊗ X₂)) S ≫ assocInv S Z (X₁ ⊗ X₂) ≅
      assocInv Z (X₂ ⊗ X₁) S ≫ braid (Z ⊗ (X₂ ⊗ X₁)) S ≫ (𝟙 S ⊗ₘ (𝟙 Z ⊗ₘ braid X₂ X₁)) ≫ assocInv S Z (X₁ ⊗ X₂) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (assocInvNat (𝟙 Z) (braid X₂ X₁) (𝟙 S)).symm (braid (Z ⊗ (X₁ ⊗ X₂)) S ≫ assocInv S Z (X₁ ⊗ X₂)) ≪⊗≫
    whiskerLeftIso (𝟙 Z ⊗ₘ (braid X₂ X₁ ⊗ₘ 𝟙 S)) (hexS Z (X₁ ⊗ X₂) S) ≪⊗≫
    whiskerRightIso (whiskerNatLeft (𝟙 Z) (braidNatFstViaBreenR X₂ X₁ S)) (assocInv Z S (X₁ ⊗ X₂) ≫ (braid Z S ⊗ₘ 𝟙 (X₁ ⊗ X₂))) ≪⊗≫
    whiskerLeftIso (𝟙 Z ⊗ₘ braid (X₂ ⊗ X₁) S) (whiskerRightIso (assocInvNat (𝟙 Z) (𝟙 S) (braid X₂ X₁)) (braid Z S ⊗ₘ 𝟙 (X₁ ⊗ X₂))) ≪⊗≫
    whiskerLeftIso ((𝟙 Z ⊗ₘ braid (X₂ ⊗ X₁) S) ≫ assocInv Z S (X₂ ⊗ X₁)) (whiskerNatRight (braidNat (𝟙 Z) (𝟙 S)) (braid X₂ X₁)) ≪⊗≫
    whiskerRightIso (hexS Z (X₂ ⊗ X₁) S).symm ((𝟙 S ⊗ₘ 𝟙 Z) ⊗ₘ braid X₂ X₁) ≪⊗≫
    whiskerLeftIso (assocInv Z (X₂ ⊗ X₁) S ≫ braid (Z ⊗ (X₂ ⊗ X₁)) S) (assocInvNat (𝟙 S) (𝟙 Z) (braid X₂ X₁)).symm ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `slideWhiskerRightHexR_breen` (lower module Region6fT20b). -/
theorem slideRWhiskerLeftHexS_breen (S X₁ X₂ Z : B) :
    slideRWhiskerLeftHexS S (braid X₂ X₁) Z = slideRWhiskerLeftHexSBreen S X₁ X₂ Z := by
  unfold slideRWhiskerLeftHexS slideRWhiskerLeftHexSBreen
  rw [braidNat_fst_eq_viaBreenR]

/-- The letterwise mirror of `slideWhiskerRightFreeBreen` (lower module Region6fT20b). -/
def slideRWhiskerLeftFreeBreen (S X₁ X₂ Z : B) :
    ((𝟙 Z ⊗ₘ braid X₂ X₁) ⊗ₘ 𝟙 S) ≫ braid (Z ⊗ (X₁ ⊗ X₂)) S ≅
      braid (Z ⊗ (X₂ ⊗ X₁)) S ≫ (𝟙 S ⊗ₘ (𝟙 Z ⊗ₘ braid X₂ X₁)) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (assocUnit Z (X₂ ⊗ X₁) S) (((𝟙 Z ⊗ₘ braid X₂ X₁) ⊗ₘ 𝟙 S) ≫ braid (Z ⊗ (X₁ ⊗ X₂)) S) ≪⊗≫
    whiskerLeftIso (assoc Z (X₂ ⊗ X₁) S ≫ assocInv Z (X₂ ⊗ X₁) S ≫ ((𝟙 Z ⊗ₘ braid X₂ X₁) ⊗ₘ 𝟙 S) ≫ braid (Z ⊗ (X₁ ⊗ X₂)) S) ((assocCounit S Z (X₁ ⊗ X₂)).symm) ≪⊗≫
    whiskerLeftIso (assoc Z (X₂ ⊗ X₁) S) (whiskerRightIso (slideRWhiskerLeftHexSBreen S X₁ X₂ Z) (assoc S Z (X₁ ⊗ X₂))) ≪⊗≫
    whiskerLeftIso (assoc Z (X₂ ⊗ X₁) S ≫ assocInv Z (X₂ ⊗ X₁) S ≫ braid (Z ⊗ (X₂ ⊗ X₁)) S ≫ (𝟙 S ⊗ₘ (𝟙 Z ⊗ₘ braid X₂ X₁))) (assocCounit S Z (X₁ ⊗ X₂)) ≪⊗≫
    whiskerRightIso ((assocUnit Z (X₂ ⊗ X₁) S).symm) (braid (Z ⊗ (X₂ ⊗ X₁)) S ≫ (𝟙 S ⊗ₘ (𝟙 Z ⊗ₘ braid X₂ X₁))) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `slideWhiskerRightFree_breen` (lower module Region6fT20b). -/
theorem slideRWhiskerLeftFree_breen (S X₁ X₂ Z : B) :
    slideRWhiskerLeftFree S (braid X₂ X₁) Z = slideRWhiskerLeftFreeBreen S X₁ X₂ Z := by
  unfold slideRWhiskerLeftFree slideRWhiskerLeftFreeBreen
  rw [slideRWhiskerLeftHexS_breen]

/-- The letterwise mirror of `cyclicShiftSlideZMidE` (lower module Region6fT20b). -/
def cyclicShiftMirrorSlideZMidE (R R' S S' : B) :
    ((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ (hexRTgt R' S' R ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S)) ≫ braid ((S' ⊗ R) ⊗ R') S ≅
      braid (R' ⊗ (S' ⊗ R)) S ≫ ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) ≫ (𝟙 S ⊗ₘ assocInv S' R R')) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv R' S' R ⊗ₘ 𝟙 S) (whiskerLeftIso (hexRTgt R' S' R ⊗ₘ 𝟙 S) (braidNat (assocInv S' R R') (𝟙 S))) ≪⊗≫
    whiskerLeftIso (assocInv R' S' R ⊗ₘ 𝟙 S) (whiskerRightIso (whiskerRightIso (tensorRightComp (braid R' S' ⊗ₘ 𝟙 R) (assoc S' R' R ≫ (𝟙 S' ⊗ₘ braid R' R)) S).symm (braid (S' ⊗ (R ⊗ R')) S)) (𝟙 S ⊗ₘ assocInv S' R R')) ≪⊗≫
    whiskerLeftIso (assocInv R' S' R ⊗ₘ 𝟙 S) (whiskerRightIso (whiskerLeftIso ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) (whiskerRightIso (tensorRightComp (assoc S' R' R) (𝟙 S' ⊗ₘ braid R' R) S).symm (braid (S' ⊗ (R ⊗ R')) S))) (𝟙 S ⊗ₘ assocInv S' R R')) ≪⊗≫
    whiskerLeftIso (assocInv R' S' R ⊗ₘ 𝟙 S) (whiskerRightIso (whiskerLeftIso ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) (whiskerLeftIso (assoc S' R' R ⊗ₘ 𝟙 S) (slideRWhiskerLeftFreeBreen S R R' S'))) (𝟙 S ⊗ₘ assocInv S' R R')) ≪⊗≫
    whiskerLeftIso (assocInv R' S' R ⊗ₘ 𝟙 S) (whiskerRightIso (whiskerLeftIso ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) (whiskerRightIso (braidNat (assoc S' R' R) (𝟙 S)) (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))) (𝟙 S ⊗ₘ assocInv S' R R')) ≪⊗≫
    whiskerLeftIso (assocInv R' S' R ⊗ₘ 𝟙 S) (whiskerRightIso (whiskerRightIso (slideRWhiskerRightFreeBreen S R S' R') ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))) (𝟙 S ⊗ₘ assocInv S' R R')) ≪⊗≫
    whiskerRightIso (braidNat (assocInv R' S' R) (𝟙 S)) (((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) ≫ (𝟙 S ⊗ₘ assocInv S' R R')) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `slideZMid_eq_E` (lower module Region6fT20b). -/
theorem slideZMidMirror_eq_E (R R' S S' : B) :
    cyclicShiftMirrorSlideZMid R R' S S' = cyclicShiftMirrorSlideZMidE R R' S S' := by
  unfold cyclicShiftMirrorSlideZMid cyclicShiftMirrorSlideZMidE
  rw [braidNatR_whiskerRight_eq_free, braidNatR_whiskerLeft_eq_free, slideRWhiskerRightFree_breen, slideRWhiskerLeftFree_breen]

/-- The letterwise mirror of `cyclicShiftSlideVMidE` (lower module Region6fT20b). -/
def cyclicShiftMirrorSlideVMidE (R R' S S' : B) :
    ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ (hexSTgt S S' R' ⊗ₘ 𝟙 R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) ≫ braid (R' ⊗ (S ⊗ S')) R ≅
      braid ((S ⊗ S') ⊗ R') R ≫ ((𝟙 R ⊗ₘ assoc S S' R') ≫ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S')) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assoc S S' R' ⊗ₘ 𝟙 R) (whiskerLeftIso (hexSTgt S S' R' ⊗ₘ 𝟙 R) (braidNat (assoc R' S S') (𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc S S' R' ⊗ₘ 𝟙 R) (whiskerRightIso (whiskerRightIso (tensorRightComp (𝟙 S ⊗ₘ braid S' R') (assocInv S R' S' ≫ (braid S R' ⊗ₘ 𝟙 S')) R).symm (braid ((R' ⊗ S) ⊗ S') R)) (𝟙 R ⊗ₘ assoc R' S S')) ≪⊗≫
    whiskerLeftIso (assoc S S' R' ⊗ₘ 𝟙 R) (whiskerRightIso (whiskerLeftIso ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) (whiskerRightIso (tensorRightComp (assocInv S R' S') (braid S R' ⊗ₘ 𝟙 S') R).symm (braid ((R' ⊗ S) ⊗ S') R))) (𝟙 R ⊗ₘ assoc R' S S')) ≪⊗≫
    whiskerLeftIso (assoc S S' R' ⊗ₘ 𝟙 R) (whiskerRightIso (whiskerLeftIso ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) (whiskerLeftIso (assocInv S R' S' ⊗ₘ 𝟙 R) (slideRWhiskerRightFreeBreen R S' R' S))) (𝟙 R ⊗ₘ assoc R' S S')) ≪⊗≫
    whiskerLeftIso (assoc S S' R' ⊗ₘ 𝟙 R) (whiskerRightIso (whiskerLeftIso ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) (whiskerRightIso (braidNat (assocInv S R' S') (𝟙 R)) (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')))) (𝟙 R ⊗ₘ assoc R' S S')) ≪⊗≫
    whiskerLeftIso (assoc S S' R' ⊗ₘ 𝟙 R) (whiskerRightIso (whiskerRightIso (slideRWhiskerLeftFreeBreen R R' S' S) ((𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')))) (𝟙 R ⊗ₘ assoc R' S S')) ≪⊗≫
    whiskerRightIso (braidNat (assoc S S' R') (𝟙 R)) (((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S')) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `slideVMid_eq_E` (lower module Region6fT20b). -/
theorem slideVMidMirror_eq_E (R R' S S' : B) :
    cyclicShiftMirrorSlideVMid R R' S S' = cyclicShiftMirrorSlideVMidE R R' S S' := by
  unfold cyclicShiftMirrorSlideVMid cyclicShiftMirrorSlideVMidE
  rw [braidNatR_whiskerRight_eq_free, braidNatR_whiskerLeft_eq_free, slideRWhiskerRightFree_breen, slideRWhiskerLeftFree_breen]

end BraidedMonoidalBicategory
end Cattrace

