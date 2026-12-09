import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20c
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT20d

/-!
# Region 6f (mirror), Θ-half, Stage 3, part 20e — the far moves of the right-strand letter slides as `braidInterchange`: `Xᵐ_Θ¹⁶`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02): the mirror of CR's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20e` (md5 4f79eee7). The far-move cells of the right-strand whisker slides
(`whiskerNatLeft (braid Y₂ Y₁) (braidNat (𝟙 X) (𝟙 S))`, `whiskerNatRight (braidNat (𝟙 Z) (𝟙 S)) (braid X₂ X₁)`) are `braidInterchange` between the unit
constraints by CR's generic `farMoveLeft_eq`, `farMoveRight_eq` (lower Region6fT20c, cited: the two lemmas exchange under the mirror). The I-forms
`slideRWhiskerRightHexSBreenI`, `slideRWhiskerRightFreeBreenI`, `slideRWhiskerLeftHexSBreenI`, `slideRWhiskerLeftFreeBreenI` (generic, at CR's argument
lists) with the four equalities; `cyclicShiftMirrorSlideZMidI`, `cyclicShiftMirrorSlideVMidI`; then `cyclicShiftMirrorThetaLRest₈`,
`cyclicShiftMirrorMiddleHeadΘ₁₂`, `cyclicShiftMirrorMiddleTailΘ₁₂`, `cyclicShiftMirrorMiddleΘ₁₆` and `middleThetaMirror_eq_stage3b`.
ASYMMETRY (as in Region6fT18ᵐ): the mirror's tail `cyclicShiftMirrorMiddleTailΘ₁₀` is not the letterwise image of CR's `cyclicShiftMiddleTailΘ₁₀` (it carries brick PB'Θᵐ's frame where CR's has `TailLeft₂F`), so the new tail is DERIVED from the landed mirror text by the one substitution the lower proof makes; every other declaration is the letterwise transcription.
A letterwise transcription (generator `BB/cs/s3/gen_region.py` on the generic mirror `gm.py`: objects reversed, `assoc ↔ assocInv`, `hexR ↔ hexS`, `hexRTgt ↔ hexSTgt`, `assocNat ↔ assocInvNat`, `whiskerNatLeft ↔ whiskerNatRight`, `tensorLeftComp S f g ↦ tensorRightComp fᵐ gᵐ S`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `braidNatSndViaBreen X Y Z ↦ braidNatFstViaBreenR Z Y X`, `cyclicShiftX ↦ cyclicShiftMirrorX` at the same `R R' S S'`; the generic slide forms keep the lower argument lists).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letterwise mirror of `slideWhiskerLeftHexRBreenI` (lower module Region6fT20e). -/
def slideRWhiskerRightHexSBreenI (S X Y₁ Y₂ : B) :
    assocInv (Y₂ ⊗ Y₁) X S ≫ ((braid Y₂ Y₁ ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 S) ≫ braid ((Y₁ ⊗ Y₂) ⊗ X) S ≫ assocInv S (Y₁ ⊗ Y₂) X ≅
      assocInv (Y₂ ⊗ Y₁) X S ≫ braid ((Y₂ ⊗ Y₁) ⊗ X) S ≫ (𝟙 S ⊗ₘ (braid Y₂ Y₁ ⊗ₘ 𝟙 X)) ≫ assocInv S (Y₁ ⊗ Y₂) X :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (assocInvNat (braid Y₂ Y₁) (𝟙 X) (𝟙 S)).symm (braid ((Y₁ ⊗ Y₂) ⊗ X) S ≫ assocInv S (Y₁ ⊗ Y₂) X) ≪⊗≫
    whiskerLeftIso (braid Y₂ Y₁ ⊗ₘ (𝟙 X ⊗ₘ 𝟙 S)) (hexS (Y₁ ⊗ Y₂) X S) ≪⊗≫
    whiskerRightIso (whiskerRightIso (tensorIdRight (braid Y₂ Y₁) X S) (𝟙 (Y₁ ⊗ Y₂) ⊗ₘ braid X S) ≪≫ (braidInterchange Y₂ X Y₁ S) ≪≫ whiskerLeftIso (𝟙 (Y₂ ⊗ Y₁) ⊗ₘ braid X S) (tensorIdRight (braid Y₂ Y₁) S X).symm) (assocInv (Y₁ ⊗ Y₂) S X ≫ (braid (Y₁ ⊗ Y₂) S ⊗ₘ 𝟙 X)) ≪⊗≫
    whiskerLeftIso (𝟙 (Y₂ ⊗ Y₁) ⊗ₘ braid X S) (whiskerRightIso (assocInvNat (braid Y₂ Y₁) (𝟙 S) (𝟙 X)) (braid (Y₁ ⊗ Y₂) S ⊗ₘ 𝟙 X)) ≪⊗≫
    whiskerLeftIso ((𝟙 (Y₂ ⊗ Y₁) ⊗ₘ braid X S) ≫ assocInv (Y₂ ⊗ Y₁) S X) (whiskerNatRight (braidNatFstViaBreenR Y₂ Y₁ S) (𝟙 X)) ≪⊗≫
    whiskerRightIso (hexS (Y₂ ⊗ Y₁) X S).symm ((𝟙 S ⊗ₘ braid Y₂ Y₁) ⊗ₘ 𝟙 X) ≪⊗≫
    whiskerLeftIso (assocInv (Y₂ ⊗ Y₁) X S ≫ braid ((Y₂ ⊗ Y₁) ⊗ X) S) (assocInvNat (𝟙 S) (braid Y₂ Y₁) (𝟙 X)).symm ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `slideWhiskerLeftHexRBreen_eq_I` (lower module Region6fT20e). -/
theorem slideRWhiskerRightHexSBreen_eq_I (S X Y₁ Y₂ : B) :
    slideRWhiskerRightHexSBreen S X Y₁ Y₂ = slideRWhiskerRightHexSBreenI S X Y₁ Y₂ := by
  unfold slideRWhiskerRightHexSBreen slideRWhiskerRightHexSBreenI
  rw [farMoveLeft_eq]

/-- The letterwise mirror of `slideWhiskerLeftFreeBreenI` (lower module Region6fT20e). -/
def slideRWhiskerRightFreeBreenI (S X Y₁ Y₂ : B) :
    ((braid Y₂ Y₁ ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 S) ≫ braid ((Y₁ ⊗ Y₂) ⊗ X) S ≅
      braid ((Y₂ ⊗ Y₁) ⊗ X) S ≫ (𝟙 S ⊗ₘ (braid Y₂ Y₁ ⊗ₘ 𝟙 X)) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (assocUnit (Y₂ ⊗ Y₁) X S) (((braid Y₂ Y₁ ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 S) ≫ braid ((Y₁ ⊗ Y₂) ⊗ X) S) ≪⊗≫
    whiskerLeftIso (assoc (Y₂ ⊗ Y₁) X S ≫ assocInv (Y₂ ⊗ Y₁) X S ≫ ((braid Y₂ Y₁ ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 S) ≫ braid ((Y₁ ⊗ Y₂) ⊗ X) S) ((assocCounit S (Y₁ ⊗ Y₂) X).symm) ≪⊗≫
    whiskerLeftIso (assoc (Y₂ ⊗ Y₁) X S) (whiskerRightIso (slideRWhiskerRightHexSBreenI S X Y₁ Y₂) (assoc S (Y₁ ⊗ Y₂) X)) ≪⊗≫
    whiskerLeftIso (assoc (Y₂ ⊗ Y₁) X S ≫ assocInv (Y₂ ⊗ Y₁) X S ≫ braid ((Y₂ ⊗ Y₁) ⊗ X) S ≫ (𝟙 S ⊗ₘ (braid Y₂ Y₁ ⊗ₘ 𝟙 X))) (assocCounit S (Y₁ ⊗ Y₂) X) ≪⊗≫
    whiskerRightIso ((assocUnit (Y₂ ⊗ Y₁) X S).symm) (braid ((Y₂ ⊗ Y₁) ⊗ X) S ≫ (𝟙 S ⊗ₘ (braid Y₂ Y₁ ⊗ₘ 𝟙 X))) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `slideWhiskerLeftFreeBreen_eq_I` (lower module Region6fT20e). -/
theorem slideRWhiskerRightFreeBreen_eq_I (S X Y₁ Y₂ : B) :
    slideRWhiskerRightFreeBreen S X Y₁ Y₂ = slideRWhiskerRightFreeBreenI S X Y₁ Y₂ := by
  unfold slideRWhiskerRightFreeBreen slideRWhiskerRightFreeBreenI
  rw [slideRWhiskerRightHexSBreen_eq_I]

/-- The letterwise mirror of `slideWhiskerRightHexRBreenI` (lower module Region6fT20e). -/
def slideRWhiskerLeftHexSBreenI (S X₁ X₂ Z : B) :
    assocInv Z (X₂ ⊗ X₁) S ≫ ((𝟙 Z ⊗ₘ braid X₂ X₁) ⊗ₘ 𝟙 S) ≫ braid (Z ⊗ (X₁ ⊗ X₂)) S ≫ assocInv S Z (X₁ ⊗ X₂) ≅
      assocInv Z (X₂ ⊗ X₁) S ≫ braid (Z ⊗ (X₂ ⊗ X₁)) S ≫ (𝟙 S ⊗ₘ (𝟙 Z ⊗ₘ braid X₂ X₁)) ≫ assocInv S Z (X₁ ⊗ X₂) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (assocInvNat (𝟙 Z) (braid X₂ X₁) (𝟙 S)).symm (braid (Z ⊗ (X₁ ⊗ X₂)) S ≫ assocInv S Z (X₁ ⊗ X₂)) ≪⊗≫
    whiskerLeftIso (𝟙 Z ⊗ₘ (braid X₂ X₁ ⊗ₘ 𝟙 S)) (hexS Z (X₁ ⊗ X₂) S) ≪⊗≫
    whiskerRightIso (whiskerNatLeft (𝟙 Z) (braidNatFstViaBreenR X₂ X₁ S)) (assocInv Z S (X₁ ⊗ X₂) ≫ (braid Z S ⊗ₘ 𝟙 (X₁ ⊗ X₂))) ≪⊗≫
    whiskerLeftIso (𝟙 Z ⊗ₘ braid (X₂ ⊗ X₁) S) (whiskerRightIso (assocInvNat (𝟙 Z) (𝟙 S) (braid X₂ X₁)) (braid Z S ⊗ₘ 𝟙 (X₁ ⊗ X₂))) ≪⊗≫
    whiskerLeftIso ((𝟙 Z ⊗ₘ braid (X₂ ⊗ X₁) S) ≫ assocInv Z S (X₂ ⊗ X₁)) (whiskerRightIso (tensorIdLeft Z S (braid X₂ X₁)) (braid Z S ⊗ₘ 𝟙 (X₁ ⊗ X₂)) ≪≫ (braidInterchange Z X₂ S X₁).symm ≪≫ whiskerLeftIso (braid Z S ⊗ₘ 𝟙 (X₂ ⊗ X₁)) (tensorIdLeft S Z (braid X₂ X₁)).symm) ≪⊗≫
    whiskerRightIso (hexS Z (X₂ ⊗ X₁) S).symm ((𝟙 S ⊗ₘ 𝟙 Z) ⊗ₘ braid X₂ X₁) ≪⊗≫
    whiskerLeftIso (assocInv Z (X₂ ⊗ X₁) S ≫ braid (Z ⊗ (X₂ ⊗ X₁)) S) (assocInvNat (𝟙 S) (𝟙 Z) (braid X₂ X₁)).symm ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `slideWhiskerRightHexRBreen_eq_I` (lower module Region6fT20e). -/
theorem slideRWhiskerLeftHexSBreen_eq_I (S X₁ X₂ Z : B) :
    slideRWhiskerLeftHexSBreen S X₁ X₂ Z = slideRWhiskerLeftHexSBreenI S X₁ X₂ Z := by
  unfold slideRWhiskerLeftHexSBreen slideRWhiskerLeftHexSBreenI
  rw [farMoveRight_eq]

/-- The letterwise mirror of `slideWhiskerRightFreeBreenI` (lower module Region6fT20e). -/
def slideRWhiskerLeftFreeBreenI (S X₁ X₂ Z : B) :
    ((𝟙 Z ⊗ₘ braid X₂ X₁) ⊗ₘ 𝟙 S) ≫ braid (Z ⊗ (X₁ ⊗ X₂)) S ≅
      braid (Z ⊗ (X₂ ⊗ X₁)) S ≫ (𝟙 S ⊗ₘ (𝟙 Z ⊗ₘ braid X₂ X₁)) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (assocUnit Z (X₂ ⊗ X₁) S) (((𝟙 Z ⊗ₘ braid X₂ X₁) ⊗ₘ 𝟙 S) ≫ braid (Z ⊗ (X₁ ⊗ X₂)) S) ≪⊗≫
    whiskerLeftIso (assoc Z (X₂ ⊗ X₁) S ≫ assocInv Z (X₂ ⊗ X₁) S ≫ ((𝟙 Z ⊗ₘ braid X₂ X₁) ⊗ₘ 𝟙 S) ≫ braid (Z ⊗ (X₁ ⊗ X₂)) S) ((assocCounit S Z (X₁ ⊗ X₂)).symm) ≪⊗≫
    whiskerLeftIso (assoc Z (X₂ ⊗ X₁) S) (whiskerRightIso (slideRWhiskerLeftHexSBreenI S X₁ X₂ Z) (assoc S Z (X₁ ⊗ X₂))) ≪⊗≫
    whiskerLeftIso (assoc Z (X₂ ⊗ X₁) S ≫ assocInv Z (X₂ ⊗ X₁) S ≫ braid (Z ⊗ (X₂ ⊗ X₁)) S ≫ (𝟙 S ⊗ₘ (𝟙 Z ⊗ₘ braid X₂ X₁))) (assocCounit S Z (X₁ ⊗ X₂)) ≪⊗≫
    whiskerRightIso ((assocUnit Z (X₂ ⊗ X₁) S).symm) (braid (Z ⊗ (X₂ ⊗ X₁)) S ≫ (𝟙 S ⊗ₘ (𝟙 Z ⊗ₘ braid X₂ X₁))) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `slideWhiskerRightFreeBreen_eq_I` (lower module Region6fT20e). -/
theorem slideRWhiskerLeftFreeBreen_eq_I (S X₁ X₂ Z : B) :
    slideRWhiskerLeftFreeBreen S X₁ X₂ Z = slideRWhiskerLeftFreeBreenI S X₁ X₂ Z := by
  unfold slideRWhiskerLeftFreeBreen slideRWhiskerLeftFreeBreenI
  rw [slideRWhiskerLeftHexSBreen_eq_I]

/-- The letterwise mirror of `cyclicShiftSlideZMidI` (lower module Region6fT20e). -/
def cyclicShiftMirrorSlideZMidI (R R' S S' : B) :
    ((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ (hexRTgt R' S' R ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S)) ≫ braid ((S' ⊗ R) ⊗ R') S ≅
      braid (R' ⊗ (S' ⊗ R)) S ≫ ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) ≫ (𝟙 S ⊗ₘ assocInv S' R R')) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv R' S' R ⊗ₘ 𝟙 S) (whiskerLeftIso (hexRTgt R' S' R ⊗ₘ 𝟙 S) (braidNat (assocInv S' R R') (𝟙 S))) ≪⊗≫
    whiskerLeftIso (assocInv R' S' R ⊗ₘ 𝟙 S) (whiskerRightIso (whiskerRightIso (tensorRightComp (braid R' S' ⊗ₘ 𝟙 R) (assoc S' R' R ≫ (𝟙 S' ⊗ₘ braid R' R)) S).symm (braid (S' ⊗ (R ⊗ R')) S)) (𝟙 S ⊗ₘ assocInv S' R R')) ≪⊗≫
    whiskerLeftIso (assocInv R' S' R ⊗ₘ 𝟙 S) (whiskerRightIso (whiskerLeftIso ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) (whiskerRightIso (tensorRightComp (assoc S' R' R) (𝟙 S' ⊗ₘ braid R' R) S).symm (braid (S' ⊗ (R ⊗ R')) S))) (𝟙 S ⊗ₘ assocInv S' R R')) ≪⊗≫
    whiskerLeftIso (assocInv R' S' R ⊗ₘ 𝟙 S) (whiskerRightIso (whiskerLeftIso ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) (whiskerLeftIso (assoc S' R' R ⊗ₘ 𝟙 S) (slideRWhiskerLeftFreeBreenI S R R' S'))) (𝟙 S ⊗ₘ assocInv S' R R')) ≪⊗≫
    whiskerLeftIso (assocInv R' S' R ⊗ₘ 𝟙 S) (whiskerRightIso (whiskerLeftIso ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) (whiskerRightIso (braidNat (assoc S' R' R) (𝟙 S)) (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))) (𝟙 S ⊗ₘ assocInv S' R R')) ≪⊗≫
    whiskerLeftIso (assocInv R' S' R ⊗ₘ 𝟙 S) (whiskerRightIso (whiskerRightIso (slideRWhiskerRightFreeBreenI S R S' R') ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))) (𝟙 S ⊗ₘ assocInv S' R R')) ≪⊗≫
    whiskerRightIso (braidNat (assocInv R' S' R) (𝟙 S)) (((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) ≫ (𝟙 S ⊗ₘ assocInv S' R R')) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `slideZMidE_eq_I` (lower module Region6fT20e). -/
theorem slideZMidEMirror_eq_I (R R' S S' : B) :
    cyclicShiftMirrorSlideZMidE R R' S S' = cyclicShiftMirrorSlideZMidI R R' S S' := by
  unfold cyclicShiftMirrorSlideZMidE cyclicShiftMirrorSlideZMidI
  rw [slideRWhiskerRightFreeBreen_eq_I, slideRWhiskerLeftFreeBreen_eq_I]

/-- The letterwise mirror of `cyclicShiftSlideVMidI` (lower module Region6fT20e). -/
def cyclicShiftMirrorSlideVMidI (R R' S S' : B) :
    ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ (hexSTgt S S' R' ⊗ₘ 𝟙 R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) ≫ braid (R' ⊗ (S ⊗ S')) R ≅
      braid ((S ⊗ S') ⊗ R') R ≫ ((𝟙 R ⊗ₘ assoc S S' R') ≫ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S')) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assoc S S' R' ⊗ₘ 𝟙 R) (whiskerLeftIso (hexSTgt S S' R' ⊗ₘ 𝟙 R) (braidNat (assoc R' S S') (𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc S S' R' ⊗ₘ 𝟙 R) (whiskerRightIso (whiskerRightIso (tensorRightComp (𝟙 S ⊗ₘ braid S' R') (assocInv S R' S' ≫ (braid S R' ⊗ₘ 𝟙 S')) R).symm (braid ((R' ⊗ S) ⊗ S') R)) (𝟙 R ⊗ₘ assoc R' S S')) ≪⊗≫
    whiskerLeftIso (assoc S S' R' ⊗ₘ 𝟙 R) (whiskerRightIso (whiskerLeftIso ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) (whiskerRightIso (tensorRightComp (assocInv S R' S') (braid S R' ⊗ₘ 𝟙 S') R).symm (braid ((R' ⊗ S) ⊗ S') R))) (𝟙 R ⊗ₘ assoc R' S S')) ≪⊗≫
    whiskerLeftIso (assoc S S' R' ⊗ₘ 𝟙 R) (whiskerRightIso (whiskerLeftIso ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) (whiskerLeftIso (assocInv S R' S' ⊗ₘ 𝟙 R) (slideRWhiskerRightFreeBreenI R S' R' S))) (𝟙 R ⊗ₘ assoc R' S S')) ≪⊗≫
    whiskerLeftIso (assoc S S' R' ⊗ₘ 𝟙 R) (whiskerRightIso (whiskerLeftIso ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) (whiskerRightIso (braidNat (assocInv S R' S') (𝟙 R)) (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')))) (𝟙 R ⊗ₘ assoc R' S S')) ≪⊗≫
    whiskerLeftIso (assoc S S' R' ⊗ₘ 𝟙 R) (whiskerRightIso (whiskerRightIso (slideRWhiskerLeftFreeBreenI R R' S' S) ((𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')))) (𝟙 R ⊗ₘ assoc R' S S')) ≪⊗≫
    whiskerRightIso (braidNat (assoc S S' R') (𝟙 R)) (((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S')) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `slideVMidE_eq_I` (lower module Region6fT20e). -/
theorem slideVMidEMirror_eq_I (R R' S S' : B) :
    cyclicShiftMirrorSlideVMidE R R' S S' = cyclicShiftMirrorSlideVMidI R R' S S' := by
  unfold cyclicShiftMirrorSlideVMidE cyclicShiftMirrorSlideVMidI
  rw [slideRWhiskerRightFreeBreen_eq_I, slideRWhiskerLeftFreeBreen_eq_I]

/-- The letterwise mirror of `cyclicShiftThetaLRest₈` (lower module Region6fT20e). -/
def cyclicShiftMirrorThetaLRest₈ (R R' S S' : B) :
    (assocInv (R' ⊗ S) S' R ≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) ≫ braid (S' ⊗ (R' ⊗ S)) R ≫ ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≫ ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≅
      cyclicShiftMirrorMid S S' R R' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ≫ (assoc S' R' S ⊗ₘ 𝟙 R))) (whiskerRightIso (cyclicShiftMirrorSlideZMidI S S' R R').symm ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)))) (whiskerRightIso (cyclicShiftMirrorKSThetaLFrame R R' S S') (braid ((R' ⊗ S) ⊗ S') R ≫ ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (cyclicShiftMirrorKillThetaLRest₂ R R' S S') (braid ((R' ⊗ S) ⊗ S') R ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `thetaLRest₇_eq₈` (lower module Region6fT20e). -/
theorem thetaLRestMirror₇_eq₈ (R R' S S' : B) :
    cyclicShiftMirrorThetaLRest₇ R R' S S' = cyclicShiftMirrorThetaLRest₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaLRest₇ cyclicShiftMirrorThetaLRest₈
  rw [slideZMidEMirror_eq_I]

/-- The letterwise mirror of `cyclicShiftMiddleHeadΘ₁₂` (lower module Region6fT20e). -/
def cyclicShiftMirrorMiddleHeadΘ₁₂ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀Θ R R' S S' ≅ cyclicShiftMirrorMid S S' R R' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) (whiskerLeftIso (assocInv (S' ⊗ R) R' S) (whiskerRightIso (whiskerLeftIso (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) (cyclicShiftMirrorPBrickPFrame S S' R R').symm) (assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaPSideLeftF R R' S S') (((𝟙 R ⊗ₘ assocInv S' R' S) ≫ ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ≫ (𝟙 R ⊗ₘ assocInv R' S S')) ≫ ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaLRest₈ R R' S S' ≪⊗≫ Iso.refl _

/-- The letterwise mirror of `middleΘ_head₁₂` (lower module Region6fT20e). -/
theorem middleThetaMirror_head₁₂ (R R' S S' : B) :
    cyclicShiftMirrorMiddleHeadΘ₁₁ R R' S S' = cyclicShiftMirrorMiddleHeadΘ₁₂ R R' S S' := by
  unfold cyclicShiftMirrorMiddleHeadΘ₁₁ cyclicShiftMirrorMiddleHeadΘ₁₂
  rw [thetaLRestMirror₇_eq₈]

/-- The letterwise mirror of `cyclicShiftMiddleTailΘ₁₂` (lower module Region6fT20e). -/
def cyclicShiftMirrorMiddleTailΘ₁₂ (R R' S S' : B) : cyclicShiftMirrorMid S S' R R' ≅ cyclicShiftMirrorOpenWord₅Θ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso ((braidNat (assoc R' S S') (𝟙 R)).symm) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso ((cyclicShiftMirrorKillThetaRRest₂ R R' S S').symm) (braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorKSThetaRFrame R R' S S') (braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorSlideVMidI R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ braid ((S ⊗ S') ⊗ R') R) (whiskerRightIso ((assocCounit R (S ⊗ S') R').symm) ((𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso (assocUnit (S ⊗ S') R' R) (braid ((S ⊗ S') ⊗ R') R ≫ assocInv R (S ⊗ S') R' ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) (whiskerRightIso (hexS (S ⊗ S') R' R) (assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) (whiskerRightIso ((blockBraidFrontHalfRHead S R' R S').symm) ((braid (S ⊗ S') R ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) (whiskerRightIso (assocUnit S S' (R ⊗ R')) (blockBraidFront S S' R R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ (braid (S ⊗ S') R ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (cyclicShiftMirrorThetaPBpFrame R R' S S') (assocInv S S' (R ⊗ R') ≫ blockBraidFront S S' R R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ (braid (S ⊗ S') R ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R') ≫ blockBraidFront S S' R R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ (braid (S ⊗ S') R ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftMirrorGBThetaFrame R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R') ≫ blockBraidFront S S' R R') (whiskerRightIso (tensorRightIso₃₃ (hexS S S' R) R') (assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ blockBraidBack S S' R R' ≫ assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R') ≫ blockBraidFront S S' R R' ≫ ((𝟙 S ⊗ₘ braid S' R) ⊗ₘ 𝟙 R') ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ blockBraidBack S S' R R') ((assocUnit R R' (S ⊗ S')).symm) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `middleΘ_tail₁₂` (lower module Region6fT20e). -/
theorem middleThetaMirror_tail₁₂ (R R' S S' : B) :
    cyclicShiftMirrorMiddleTailΘ₁₁ R R' S S' = cyclicShiftMirrorMiddleTailΘ₁₂ R R' S S' := by
  unfold cyclicShiftMirrorMiddleTailΘ₁₁ cyclicShiftMirrorMiddleTailΘ₁₂
  rw [slideVMidEMirror_eq_I]

/-- The letterwise mirror of `cyclicShiftMiddleΘ₁₆` (lower module Region6fT20e). -/
def cyclicShiftMirrorMiddleΘ₁₆ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀Θ R R' S S' ≅ cyclicShiftMirrorOpenWord₅Θ R R' S S' :=
  cyclicShiftMirrorMiddleHeadΘ₁₂ R R' S S' ≪≫ cyclicShiftMirrorMiddleTailΘ₁₂ R R' S S'

/-- The letterwise mirror of `middleΘ_eq₁₆` (lower module Region6fT20e). -/
theorem middleThetaMirror_eq₁₆ (R R' S S' : B) :
    cyclicShiftMirrorMiddleΘ₁₅ R R' S S' = cyclicShiftMirrorMiddleΘ₁₆ R R' S S' := by
  unfold cyclicShiftMirrorMiddleΘ₁₅ cyclicShiftMirrorMiddleΘ₁₆
  rw [middleThetaMirror_head₁₂, middleThetaMirror_tail₁₂]

/-- The letterwise mirror of `middleΘ_eq_stage3b` (lower module Region6fT20e). -/
theorem middleThetaMirror_eq_stage3b (R R' S S' : B) :
    cyclicShiftMirrorMiddleΘ R R' S S' = cyclicShiftMirrorMiddleΘ₁₆ R R' S S' := by
  rw [middleThetaMirror_eq_stage3a, middleThetaMirror_eq₁₆]

end BraidedMonoidalBicategory
end Cattrace

