import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20c
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20d

/-!
# Region 6f, Θ-half, Stage 3, part 20e — the far moves of the Θ-chains as `braidInterchange`: `HeadΘ₁₂`, `TailΘ₁₂`, `X_Θ¹⁶`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; `CR_cs/P0_THETA_REGIONS.md` "normal form", step 2 = fit issue F2 closed).
The elementarised slides of Region6fT20b carry their far moves as `whiskerNatRight (braidNat (𝟙 S) (𝟙 X)) (braid Y₁ Y₂)` / `whiskerNatLeft (braid X₁ X₂) (braidNat (𝟙 S) (𝟙 Z))`;
Region6fT20c identifies these with `(braidInterchange S Y₁ X Y₂)⁻¹` / `braidInterchange X₁ S X₂ Z` between the unit constraints `tensorIdLeft`/`tensorIdRight`
(`farMoveRight_eq`, `farMoveLeft_eq`). The "I-forms" `slideWhiskerLeftHexRBreenI`, `slideWhiskerLeftFreeBreenI`, `slideWhiskerRightHexRBreenI`,
`slideWhiskerRightFreeBreenI`, `cyclicShiftSlideZMidI`, `cyclicShiftSlideVMidI` are the T20b forms with that replacement, with the equalities; then the chains:
`cyclicShiftThetaLRest₈`, `cyclicShiftMiddleHeadΘ₁₂`, `cyclicShiftMiddleTailΘ₁₂`, `cyclicShiftMiddleΘ₁₆`, `middleΘ_eq_stage3b : cyclicShiftMiddleΘ = cyclicShiftMiddleΘ₁₆`.
In the head the far moves are now `(braidInterchange R R' S S')⁻¹` (FN#1's, = the inverse of `D₀`'s cell) and `braidInterchange S R S' R'` (FN#2's); in the tail
`braidInterchange R' R S' S` (= `D₅`'s cell) and `(braidInterchange R S' R' S)⁻¹`-side (FN#3's) — the cells of BRK-N and of the reductions' r4/s4.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `slideWhiskerLeftHexRBreen` with the far move as `(braidInterchange S Y₁ X Y₂)⁻¹` (Region6fT20c `farMoveRight_eq`). -/
def slideWhiskerLeftHexRBreenI (S X Y₁ Y₂ : B) :
    assoc S X (Y₁ ⊗ Y₂) ≫ (𝟙 S ⊗ₘ (𝟙 X ⊗ₘ braid Y₁ Y₂)) ≫ braid S (X ⊗ (Y₂ ⊗ Y₁)) ≫ assoc X (Y₂ ⊗ Y₁) S ≅
      assoc S X (Y₁ ⊗ Y₂) ≫ braid S (X ⊗ (Y₁ ⊗ Y₂)) ≫ ((𝟙 X ⊗ₘ braid Y₁ Y₂) ⊗ₘ 𝟙 S) ≫ assoc X (Y₂ ⊗ Y₁) S :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocNat (𝟙 S) (𝟙 X) (braid Y₁ Y₂)).symm (braid S (X ⊗ (Y₂ ⊗ Y₁)) ≫ assoc X (Y₂ ⊗ Y₁) S) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ 𝟙 X) ⊗ₘ braid Y₁ Y₂) (hexR S X (Y₂ ⊗ Y₁)) ≪⊗≫
    whiskerRightIso (whiskerRightIso (tensorIdLeft S X (braid Y₁ Y₂)) (braid S X ⊗ₘ 𝟙 (Y₂ ⊗ Y₁)) ≪≫ (braidInterchange S Y₁ X Y₂).symm ≪≫
        whiskerLeftIso (braid S X ⊗ₘ 𝟙 (Y₁ ⊗ Y₂)) (tensorIdLeft X S (braid Y₁ Y₂)).symm) (assoc X S (Y₂ ⊗ Y₁) ≫ (𝟙 X ⊗ₘ braid S (Y₂ ⊗ Y₁))) ≪⊗≫
    whiskerLeftIso (braid S X ⊗ₘ 𝟙 (Y₁ ⊗ Y₂)) (whiskerRightIso (assocNat (𝟙 X) (𝟙 S) (braid Y₁ Y₂)) (𝟙 X ⊗ₘ braid S (Y₂ ⊗ Y₁))) ≪⊗≫
    whiskerLeftIso ((braid S X ⊗ₘ 𝟙 (Y₁ ⊗ Y₂)) ≫ assoc X S (Y₁ ⊗ Y₂)) (whiskerNatLeft (𝟙 X) (braidNatSndViaBreen S Y₁ Y₂)) ≪⊗≫
    whiskerRightIso (hexR S X (Y₁ ⊗ Y₂)).symm (𝟙 X ⊗ₘ (braid Y₁ Y₂ ⊗ₘ 𝟙 S)) ≪⊗≫
    whiskerLeftIso (assoc S X (Y₁ ⊗ Y₂) ≫ braid S (X ⊗ (Y₁ ⊗ Y₂))) (assocNat (𝟙 X) (braid Y₁ Y₂) (𝟙 S)).symm ≪⊗≫
    Iso.refl _

theorem slideWhiskerLeftHexRBreen_eq_I (S X Y₁ Y₂ : B) : slideWhiskerLeftHexRBreen S X Y₁ Y₂ = slideWhiskerLeftHexRBreenI S X Y₁ Y₂ := by
  unfold slideWhiskerLeftHexRBreen slideWhiskerLeftHexRBreenI
  rw [farMoveRight_eq]

/-- `slideWhiskerLeftFreeBreen` in the I-form. -/
def slideWhiskerLeftFreeBreenI (S X Y₁ Y₂ : B) :
    (𝟙 S ⊗ₘ (𝟙 X ⊗ₘ braid Y₁ Y₂)) ≫ braid S (X ⊗ (Y₂ ⊗ Y₁)) ≅ braid S (X ⊗ (Y₁ ⊗ Y₂)) ≫ ((𝟙 X ⊗ₘ braid Y₁ Y₂) ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocCounit S X (Y₁ ⊗ Y₂)).symm ((𝟙 S ⊗ₘ (𝟙 X ⊗ₘ braid Y₁ Y₂)) ≫ braid S (X ⊗ (Y₂ ⊗ Y₁))) ≪⊗≫
    whiskerLeftIso (assocInv S X (Y₁ ⊗ Y₂) ≫ assoc S X (Y₁ ⊗ Y₂) ≫ (𝟙 S ⊗ₘ (𝟙 X ⊗ₘ braid Y₁ Y₂)) ≫ braid S (X ⊗ (Y₂ ⊗ Y₁))) (assocUnit X (Y₂ ⊗ Y₁) S) ≪⊗≫
    whiskerLeftIso (assocInv S X (Y₁ ⊗ Y₂)) (whiskerRightIso (slideWhiskerLeftHexRBreenI S X Y₁ Y₂) (assocInv X (Y₂ ⊗ Y₁) S)) ≪⊗≫
    whiskerLeftIso (assocInv S X (Y₁ ⊗ Y₂) ≫ assoc S X (Y₁ ⊗ Y₂) ≫ braid S (X ⊗ (Y₁ ⊗ Y₂)) ≫ ((𝟙 X ⊗ₘ braid Y₁ Y₂) ⊗ₘ 𝟙 S)) (assocUnit X (Y₂ ⊗ Y₁) S).symm ≪⊗≫
    whiskerRightIso (assocCounit S X (Y₁ ⊗ Y₂)) (braid S (X ⊗ (Y₁ ⊗ Y₂)) ≫ ((𝟙 X ⊗ₘ braid Y₁ Y₂) ⊗ₘ 𝟙 S)) ≪⊗≫
    Iso.refl _

theorem slideWhiskerLeftFreeBreen_eq_I (S X Y₁ Y₂ : B) : slideWhiskerLeftFreeBreen S X Y₁ Y₂ = slideWhiskerLeftFreeBreenI S X Y₁ Y₂ := by
  unfold slideWhiskerLeftFreeBreen slideWhiskerLeftFreeBreenI
  rw [slideWhiskerLeftHexRBreen_eq_I]

/-- `slideWhiskerRightHexRBreen` with the far move as `braidInterchange X₁ S X₂ Z` (Region6fT20c `farMoveLeft_eq`). -/
def slideWhiskerRightHexRBreenI (S X₁ X₂ Z : B) :
    assoc S (X₁ ⊗ X₂) Z ≫ (𝟙 S ⊗ₘ (braid X₁ X₂ ⊗ₘ 𝟙 Z)) ≫ braid S ((X₂ ⊗ X₁) ⊗ Z) ≫ assoc (X₂ ⊗ X₁) Z S ≅
      assoc S (X₁ ⊗ X₂) Z ≫ braid S ((X₁ ⊗ X₂) ⊗ Z) ≫ ((braid X₁ X₂ ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 S) ≫ assoc (X₂ ⊗ X₁) Z S :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocNat (𝟙 S) (braid X₁ X₂) (𝟙 Z)).symm (braid S ((X₂ ⊗ X₁) ⊗ Z) ≫ assoc (X₂ ⊗ X₁) Z S) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ braid X₁ X₂) ⊗ₘ 𝟙 Z) (hexR S (X₂ ⊗ X₁) Z) ≪⊗≫
    whiskerRightIso (whiskerNatRight (braidNatSndViaBreen S X₁ X₂) (𝟙 Z)) (assoc (X₂ ⊗ X₁) S Z ≫ (𝟙 (X₂ ⊗ X₁) ⊗ₘ braid S Z)) ≪⊗≫
    whiskerLeftIso (braid S (X₁ ⊗ X₂) ⊗ₘ 𝟙 Z) (whiskerRightIso (assocNat (braid X₁ X₂) (𝟙 S) (𝟙 Z)) (𝟙 (X₂ ⊗ X₁) ⊗ₘ braid S Z)) ≪⊗≫
    whiskerLeftIso ((braid S (X₁ ⊗ X₂) ⊗ₘ 𝟙 Z) ≫ assoc (X₁ ⊗ X₂) S Z) (whiskerRightIso (tensorIdRight (braid X₁ X₂) S Z) (𝟙 (X₂ ⊗ X₁) ⊗ₘ braid S Z) ≪≫
        braidInterchange X₁ S X₂ Z ≪≫ whiskerLeftIso (𝟙 (X₁ ⊗ X₂) ⊗ₘ braid S Z) (tensorIdRight (braid X₁ X₂) Z S).symm) ≪⊗≫
    whiskerRightIso (hexR S (X₁ ⊗ X₂) Z).symm (braid X₁ X₂ ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 S)) ≪⊗≫
    whiskerLeftIso (assoc S (X₁ ⊗ X₂) Z ≫ braid S ((X₁ ⊗ X₂) ⊗ Z)) (assocNat (braid X₁ X₂) (𝟙 Z) (𝟙 S)).symm ≪⊗≫
    Iso.refl _

theorem slideWhiskerRightHexRBreen_eq_I (S X₁ X₂ Z : B) : slideWhiskerRightHexRBreen S X₁ X₂ Z = slideWhiskerRightHexRBreenI S X₁ X₂ Z := by
  unfold slideWhiskerRightHexRBreen slideWhiskerRightHexRBreenI
  rw [farMoveLeft_eq]

/-- `slideWhiskerRightFreeBreen` in the I-form. -/
def slideWhiskerRightFreeBreenI (S X₁ X₂ Z : B) :
    (𝟙 S ⊗ₘ (braid X₁ X₂ ⊗ₘ 𝟙 Z)) ≫ braid S ((X₂ ⊗ X₁) ⊗ Z) ≅ braid S ((X₁ ⊗ X₂) ⊗ Z) ≫ ((braid X₁ X₂ ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocCounit S (X₁ ⊗ X₂) Z).symm ((𝟙 S ⊗ₘ (braid X₁ X₂ ⊗ₘ 𝟙 Z)) ≫ braid S ((X₂ ⊗ X₁) ⊗ Z)) ≪⊗≫
    whiskerLeftIso (assocInv S (X₁ ⊗ X₂) Z ≫ assoc S (X₁ ⊗ X₂) Z ≫ (𝟙 S ⊗ₘ (braid X₁ X₂ ⊗ₘ 𝟙 Z)) ≫ braid S ((X₂ ⊗ X₁) ⊗ Z)) (assocUnit (X₂ ⊗ X₁) Z S) ≪⊗≫
    whiskerLeftIso (assocInv S (X₁ ⊗ X₂) Z) (whiskerRightIso (slideWhiskerRightHexRBreenI S X₁ X₂ Z) (assocInv (X₂ ⊗ X₁) Z S)) ≪⊗≫
    whiskerLeftIso (assocInv S (X₁ ⊗ X₂) Z ≫ assoc S (X₁ ⊗ X₂) Z ≫ braid S ((X₁ ⊗ X₂) ⊗ Z) ≫ ((braid X₁ X₂ ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 S)) (assocUnit (X₂ ⊗ X₁) Z S).symm ≪⊗≫
    whiskerRightIso (assocCounit S (X₁ ⊗ X₂) Z) (braid S ((X₁ ⊗ X₂) ⊗ Z) ≫ ((braid X₁ X₂ ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 S)) ≪⊗≫
    Iso.refl _

theorem slideWhiskerRightFreeBreen_eq_I (S X₁ X₂ Z : B) : slideWhiskerRightFreeBreen S X₁ X₂ Z = slideWhiskerRightFreeBreenI S X₁ X₂ Z := by
  unfold slideWhiskerRightFreeBreen slideWhiskerRightFreeBreenI
  rw [slideWhiskerRightHexRBreen_eq_I]

/-- `cyclicShiftSlideZMidE` in the I-form. -/
def cyclicShiftSlideZMidI (R R' S S' : B) :
    ((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ hexSTgt R S' R') ≫ (𝟙 S ⊗ₘ assoc R' R S')) ≫ braid S (R' ⊗ (R ⊗ S')) ≅ braid S ((R ⊗ S') ⊗ R') ≫ ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≫ (assoc R' R S' ⊗ₘ 𝟙 S)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (𝟙 S ⊗ₘ assoc R S' R') (whiskerLeftIso (𝟙 S ⊗ₘ hexSTgt R S' R') (braidNat (𝟙 S) (assoc R' R S'))) ≪⊗≫
    whiskerLeftIso (𝟙 S ⊗ₘ assoc R S' R') (whiskerRightIso (whiskerRightIso (tensorLeftComp S (𝟙 R ⊗ₘ braid S' R') (assocInv R R' S' ≫ (braid R R' ⊗ₘ 𝟙 S'))).symm (braid S ((R' ⊗ R) ⊗ S'))) (assoc R' R S' ⊗ₘ 𝟙 S)) ≪⊗≫
    whiskerLeftIso (𝟙 S ⊗ₘ assoc R S' R') (whiskerRightIso (whiskerLeftIso (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) (whiskerRightIso (tensorLeftComp S (assocInv R R' S') (braid R R' ⊗ₘ 𝟙 S')).symm (braid S ((R' ⊗ R) ⊗ S')))) (assoc R' R S' ⊗ₘ 𝟙 S)) ≪⊗≫
    whiskerLeftIso (𝟙 S ⊗ₘ assoc R S' R') (whiskerRightIso (whiskerLeftIso (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) (whiskerLeftIso (𝟙 S ⊗ₘ assocInv R R' S') (slideWhiskerRightFreeBreenI S R R' S'))) (assoc R' R S' ⊗ₘ 𝟙 S)) ≪⊗≫
    whiskerLeftIso (𝟙 S ⊗ₘ assoc R S' R') (whiskerRightIso (whiskerLeftIso (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) (whiskerRightIso (braidNat (𝟙 S) (assocInv R R' S')) ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))) (assoc R' R S' ⊗ₘ 𝟙 S)) ≪⊗≫
    whiskerLeftIso (𝟙 S ⊗ₘ assoc R S' R') (whiskerRightIso (whiskerRightIso (slideWhiskerLeftFreeBreenI S R S' R') ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))) (assoc R' R S' ⊗ₘ 𝟙 S)) ≪⊗≫
    whiskerRightIso (braidNat (𝟙 S) (assoc R S' R')) ((((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≫ (assoc R' R S' ⊗ₘ 𝟙 S)) ≪⊗≫
    Iso.refl _

theorem slideZMidE_eq_I (R R' S S' : B) : cyclicShiftSlideZMidE R R' S S' = cyclicShiftSlideZMidI R R' S S' := by
  unfold cyclicShiftSlideZMidE cyclicShiftSlideZMidI
  rw [slideWhiskerLeftFreeBreen_eq_I, slideWhiskerRightFreeBreen_eq_I]

/-- `cyclicShiftSlideVMidE` in the I-form. -/
def cyclicShiftSlideVMidI (R R' S S' : B) :
    ((𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ hexRTgt R' S' S) ≫ (𝟙 R ⊗ₘ assocInv S' S R')) ≫ braid R ((S' ⊗ S) ⊗ R') ≅ braid R (R' ⊗ (S' ⊗ S)) ≫ ((assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ assocInv R' S' S) (whiskerLeftIso (𝟙 R ⊗ₘ hexRTgt R' S' S) (braidNat (𝟙 R) (assocInv S' S R'))) ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ assocInv R' S' S) (whiskerRightIso (whiskerRightIso (tensorLeftComp R (braid R' S' ⊗ₘ 𝟙 S) (assoc S' R' S ≫ (𝟙 S' ⊗ₘ braid R' S))).symm (braid R (S' ⊗ (S ⊗ R')))) (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ assocInv R' S' S) (whiskerRightIso (whiskerLeftIso (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (tensorLeftComp R (assoc S' R' S) (𝟙 S' ⊗ₘ braid R' S)).symm (braid R (S' ⊗ (S ⊗ R'))))) (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ assocInv R' S' S) (whiskerRightIso (whiskerLeftIso (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) (whiskerLeftIso (𝟙 R ⊗ₘ assoc S' R' S) (slideWhiskerLeftFreeBreenI R S' R' S))) (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ assocInv R' S' S) (whiskerRightIso (whiskerLeftIso (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (braidNat (𝟙 R) (assoc S' R' S)) ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R))) (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ assocInv R' S' S) (whiskerRightIso (whiskerRightIso (slideWhiskerRightFreeBreenI R R' S' S) ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R))) (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (braidNat (𝟙 R) (assocInv R' S' S)) ((((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    Iso.refl _

theorem slideVMidE_eq_I (R R' S S' : B) : cyclicShiftSlideVMidE R R' S S' = cyclicShiftSlideVMidI R R' S S' := by
  unfold cyclicShiftSlideVMidE cyclicShiftSlideVMidI
  rw [slideWhiskerLeftFreeBreen_eq_I, slideWhiskerRightFreeBreen_eq_I]

/-- `cyclicShiftThetaLRest₇` with slide_Q in the I-form. -/
def cyclicShiftThetaLRest₈ (R R' S S' : B) :
    (assoc R S' (S ⊗ R') ≫ ((𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) ≫ braid R ((S ⊗ R') ⊗ S') ≫ ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≫ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≅ cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ ((𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) ≫ (𝟙 R ⊗ₘ assocInv S R' S'))) (whiskerRightIso (cyclicShiftSlideZMidI S S' R R').symm ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ ((𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))))) (whiskerRightIso (cyclicShiftKSThetaLFrame R R' S S') (braid R (S' ⊗ (S ⊗ R')) ≫ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftKillThetaLRest₂ R R' S S') (braid R (S' ⊗ (S ⊗ R')) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaLRest₇_eq₈ (R R' S S' : B) : cyclicShiftThetaLRest₇ R R' S S' = cyclicShiftThetaLRest₈ R R' S S' := by
  unfold cyclicShiftThetaLRest₇ cyclicShiftThetaLRest₈
  rw [slideZMidE_eq_I]

/-- `HeadΘ₁₂`: the far moves as `braidInterchange`. -/
def cyclicShiftMiddleHeadΘ₁₂ (R R' S S' : B) :
    cyclicShiftOpenWord₀Θ R R' S S' ≅ cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R')
      (whiskerLeftIso (assoc S R' (R ⊗ S')) (whiskerRightIso (whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) (cyclicShiftPBrickPFrame S S' R R').symm) (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaPSideLeftF R R' S S') (((assoc S R' S' ⊗ₘ 𝟙 R) ≫ (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) ≫ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaLRest₈ R R' S S' ≪⊗≫ Iso.refl _

theorem middleΘ_head₁₂ (R R' S S' : B) : cyclicShiftMiddleHeadΘ₁₁ R R' S S' = cyclicShiftMiddleHeadΘ₁₂ R R' S S' := by
  unfold cyclicShiftMiddleHeadΘ₁₁ cyclicShiftMiddleHeadΘ₁₂
  rw [thetaLRest₇_eq₈]

/-- `TailΘ₁₂`: the far moves as `braidInterchange`. -/
def cyclicShiftMiddleTailΘ₁₂ (R R' S S' : B) : cyclicShiftMid S S' R R' ≅ cyclicShiftOpenWord₅Θ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (braidNat (𝟙 R) (assocInv S' S R')).symm (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (cyclicShiftKillThetaRRest₂ R R' S S').symm ((braid R ((S' ⊗ S) ⊗ R')) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) (whiskerRightIso (cyclicShiftKSThetaRFrame R R' S S') ((braid R ((S' ⊗ S) ⊗ R')) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≫ (𝟙 R ⊗ₘ assoc R' S' S))) (whiskerRightIso (cyclicShiftSlideVMidI R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaTailLeft₁ R R' S S') (((assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≫ (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaTailLeft₂F R R' S S') (((assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≫ (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ blockStrandWord R S' S R' ≫ (assoc (R' ⊗ R) S' S) ≫ (blockBraidFront R' R S' S) ≫ (assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ braid R (S' ⊗ S))) (whiskerRightIso (cyclicShiftGBThetaFrame R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (((assoc R S' (S ⊗ R')) ≫ blockStrandWord R S' S R' ≫ (assoc (R' ⊗ R) S' S) ≫ (blockBraidFront R' R S' S) ≫ (assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ braid R (S' ⊗ S))) ≫ ((𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R))) (whiskerRightIso (assocUnit S' (S ⊗ R') R) ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ blockStrandWord R S' S R' ≫ (assoc (R' ⊗ R) S' S) ≫ (blockBraidFront R' R S' S) ≫ (assoc R' (R ⊗ S') S))
      (whiskerRightIso (tensorLeftIso₃₃ R' (hexR R S' S)) (assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assoc S' (S ⊗ R') R) ≫ (blockBraidBack R' R S' S))) ≪⊗≫
    Iso.refl _

theorem middleΘ_tail₁₂ (R R' S S' : B) : cyclicShiftMiddleTailΘ₁₁ R R' S S' = cyclicShiftMiddleTailΘ₁₂ R R' S S' := by
  unfold cyclicShiftMiddleTailΘ₁₁ cyclicShiftMiddleTailΘ₁₂
  rw [slideVMidE_eq_I]

/-- `X_Θ¹⁶`. -/
def cyclicShiftMiddleΘ₁₆ (R R' S S' : B) : cyclicShiftOpenWord₀Θ R R' S S' ≅ cyclicShiftOpenWord₅Θ R R' S S' :=
  cyclicShiftMiddleHeadΘ₁₂ R R' S S' ≪≫ cyclicShiftMiddleTailΘ₁₂ R R' S S'

theorem middleΘ_eq₁₆ (R R' S S' : B) : cyclicShiftMiddleΘ₁₅ R R' S S' = cyclicShiftMiddleΘ₁₆ R R' S S' := by
  unfold cyclicShiftMiddleΘ₁₅ cyclicShiftMiddleΘ₁₆
  rw [middleΘ_head₁₂, middleΘ_tail₁₂]

theorem middleΘ_eq_stage3b (R R' S S' : B) : cyclicShiftMiddleΘ R R' S S' = cyclicShiftMiddleΘ₁₆ R R' S S' := by
  rw [middleΘ_eq_stage3a, middleΘ_eq₁₆]

end BraidedMonoidalBicategory
end Cattrace
