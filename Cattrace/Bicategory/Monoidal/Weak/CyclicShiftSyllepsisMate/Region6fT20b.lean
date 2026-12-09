import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20a
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3d1
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT14
import Cattrace.Bicategory.Monoidal.Weak.SyllepsisYangBaxterMirror

/-!
# Region 6f, Θ-half, Stage 3, part 20b — the letter slides of slide_Q and slide_V elementarised

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; `CR_cs/P0_THETA_REGIONS.md` §1/§2 "normal form"). The whisker slides
of Region6fT20a with a braiding as the letter, `h = braid Y₁ Y₂`: the bare slide `braidNat (𝟙 S) (braid Y₁ Y₂)` inside is the Yang–Baxter cell by
`braidNat_snd_eq_viaBreen` (`braidNatSndViaBreen S Y₁ Y₂ = hexRVar₁ ; (breenFramedIsoMirror S Y₁ Y₂)⁻¹ ; hexRVar₁⁻¹`): `slideWhiskerLeftHexRBreen`,
`slideWhiskerLeftFreeBreen`, `slideWhiskerRightHexRBreen`, `slideWhiskerRightFreeBreen`, with the equalities. Then the two slide modules of the Θ-chains with
their two letter slides in this form: `cyclicShiftSlideZMidE` (= `cyclicShiftSlideZMid` of Region6f3d1, used by the head at `S S' R R'`: the slides of
`R ⊗ (S ⊗ b_{R',S'})` and `R ⊗ (b_{S,S'} ⊗ R')` across `R`) and `cyclicShiftSlideVMidE` (= `cyclicShiftSlideVMid` of Region6fT14, the tail: the slides of
`R ⊗ (S' ⊗ b_{R',S})` and `R ⊗ (b_{R',S'} ⊗ S)`), with `slideZMid_eq_E`, `slideVMid_eq_E`. In the elementary model these are exactly the moves
YB(R;R',S')·F, F·YB(R;S,S') of HeadΘ and F·YB⁻¹(R;R',S), YB⁻¹(R;R',S')·F of TailΘ (P0_THETA_VERTICES.md): the far moves are the
`whiskerNatRight (braidNat (𝟙 S) (𝟙 X)) h` / `whiskerNatLeft g (braidNat (𝟙 S) (𝟙 Z))` cells, the Yang–Baxters the `breenFramedIsoMirror` cells.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `slideWhiskerLeftHexR S X (braid Y₁ Y₂)` with the bare slide replaced by the Yang–Baxter cell `braidNatSndViaBreen S Y₁ Y₂`. -/
def slideWhiskerLeftHexRBreen (S X Y₁ Y₂ : B) :
    assoc S X (Y₁ ⊗ Y₂) ≫ (𝟙 S ⊗ₘ (𝟙 X ⊗ₘ braid Y₁ Y₂)) ≫ braid S (X ⊗ (Y₂ ⊗ Y₁)) ≫ assoc X (Y₂ ⊗ Y₁) S ≅
      assoc S X (Y₁ ⊗ Y₂) ≫ braid S (X ⊗ (Y₁ ⊗ Y₂)) ≫ ((𝟙 X ⊗ₘ braid Y₁ Y₂) ⊗ₘ 𝟙 S) ≫ assoc X (Y₂ ⊗ Y₁) S :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocNat (𝟙 S) (𝟙 X) (braid Y₁ Y₂)).symm (braid S (X ⊗ (Y₂ ⊗ Y₁)) ≫ assoc X (Y₂ ⊗ Y₁) S) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ 𝟙 X) ⊗ₘ braid Y₁ Y₂) (hexR S X (Y₂ ⊗ Y₁)) ≪⊗≫
    whiskerRightIso (whiskerNatRight (braidNat (𝟙 S) (𝟙 X)) (braid Y₁ Y₂)) (assoc X S (Y₂ ⊗ Y₁) ≫ (𝟙 X ⊗ₘ braid S (Y₂ ⊗ Y₁))) ≪⊗≫
    whiskerLeftIso (braid S X ⊗ₘ 𝟙 (Y₁ ⊗ Y₂)) (whiskerRightIso (assocNat (𝟙 X) (𝟙 S) (braid Y₁ Y₂)) (𝟙 X ⊗ₘ braid S (Y₂ ⊗ Y₁))) ≪⊗≫
    whiskerLeftIso ((braid S X ⊗ₘ 𝟙 (Y₁ ⊗ Y₂)) ≫ assoc X S (Y₁ ⊗ Y₂)) (whiskerNatLeft (𝟙 X) (braidNatSndViaBreen S Y₁ Y₂)) ≪⊗≫
    whiskerRightIso (hexR S X (Y₁ ⊗ Y₂)).symm (𝟙 X ⊗ₘ (braid Y₁ Y₂ ⊗ₘ 𝟙 S)) ≪⊗≫
    whiskerLeftIso (assoc S X (Y₁ ⊗ Y₂) ≫ braid S (X ⊗ (Y₁ ⊗ Y₂))) (assocNat (𝟙 X) (braid Y₁ Y₂) (𝟙 S)).symm ≪⊗≫
    Iso.refl _

theorem slideWhiskerLeftHexR_breen (S X Y₁ Y₂ : B) :
    slideWhiskerLeftHexR S X (braid Y₁ Y₂) = slideWhiskerLeftHexRBreen S X Y₁ Y₂ := by
  unfold slideWhiskerLeftHexR slideWhiskerLeftHexRBreen
  rw [braidNat_snd_eq_viaBreen]

/-- `slideWhiskerLeftFree S X (braid Y₁ Y₂)` with the Yang–Baxter cell inside. -/
def slideWhiskerLeftFreeBreen (S X Y₁ Y₂ : B) :
    (𝟙 S ⊗ₘ (𝟙 X ⊗ₘ braid Y₁ Y₂)) ≫ braid S (X ⊗ (Y₂ ⊗ Y₁)) ≅ braid S (X ⊗ (Y₁ ⊗ Y₂)) ≫ ((𝟙 X ⊗ₘ braid Y₁ Y₂) ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocCounit S X (Y₁ ⊗ Y₂)).symm ((𝟙 S ⊗ₘ (𝟙 X ⊗ₘ braid Y₁ Y₂)) ≫ braid S (X ⊗ (Y₂ ⊗ Y₁))) ≪⊗≫
    whiskerLeftIso (assocInv S X (Y₁ ⊗ Y₂) ≫ assoc S X (Y₁ ⊗ Y₂) ≫ (𝟙 S ⊗ₘ (𝟙 X ⊗ₘ braid Y₁ Y₂)) ≫ braid S (X ⊗ (Y₂ ⊗ Y₁))) (assocUnit X (Y₂ ⊗ Y₁) S) ≪⊗≫
    whiskerLeftIso (assocInv S X (Y₁ ⊗ Y₂)) (whiskerRightIso (slideWhiskerLeftHexRBreen S X Y₁ Y₂) (assocInv X (Y₂ ⊗ Y₁) S)) ≪⊗≫
    whiskerLeftIso (assocInv S X (Y₁ ⊗ Y₂) ≫ assoc S X (Y₁ ⊗ Y₂) ≫ braid S (X ⊗ (Y₁ ⊗ Y₂)) ≫ ((𝟙 X ⊗ₘ braid Y₁ Y₂) ⊗ₘ 𝟙 S)) (assocUnit X (Y₂ ⊗ Y₁) S).symm ≪⊗≫
    whiskerRightIso (assocCounit S X (Y₁ ⊗ Y₂)) (braid S (X ⊗ (Y₁ ⊗ Y₂)) ≫ ((𝟙 X ⊗ₘ braid Y₁ Y₂) ⊗ₘ 𝟙 S)) ≪⊗≫
    Iso.refl _

theorem slideWhiskerLeftFree_breen (S X Y₁ Y₂ : B) :
    slideWhiskerLeftFree S X (braid Y₁ Y₂) = slideWhiskerLeftFreeBreen S X Y₁ Y₂ := by
  unfold slideWhiskerLeftFree slideWhiskerLeftFreeBreen
  rw [slideWhiskerLeftHexR_breen]

/-- `slideWhiskerRightHexR S (braid X₁ X₂) Z` with the bare slide replaced by the Yang–Baxter cell `braidNatSndViaBreen S X₁ X₂`. -/
def slideWhiskerRightHexRBreen (S X₁ X₂ Z : B) :
    assoc S (X₁ ⊗ X₂) Z ≫ (𝟙 S ⊗ₘ (braid X₁ X₂ ⊗ₘ 𝟙 Z)) ≫ braid S ((X₂ ⊗ X₁) ⊗ Z) ≫ assoc (X₂ ⊗ X₁) Z S ≅
      assoc S (X₁ ⊗ X₂) Z ≫ braid S ((X₁ ⊗ X₂) ⊗ Z) ≫ ((braid X₁ X₂ ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 S) ≫ assoc (X₂ ⊗ X₁) Z S :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocNat (𝟙 S) (braid X₁ X₂) (𝟙 Z)).symm (braid S ((X₂ ⊗ X₁) ⊗ Z) ≫ assoc (X₂ ⊗ X₁) Z S) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ braid X₁ X₂) ⊗ₘ 𝟙 Z) (hexR S (X₂ ⊗ X₁) Z) ≪⊗≫
    whiskerRightIso (whiskerNatRight (braidNatSndViaBreen S X₁ X₂) (𝟙 Z)) (assoc (X₂ ⊗ X₁) S Z ≫ (𝟙 (X₂ ⊗ X₁) ⊗ₘ braid S Z)) ≪⊗≫
    whiskerLeftIso (braid S (X₁ ⊗ X₂) ⊗ₘ 𝟙 Z) (whiskerRightIso (assocNat (braid X₁ X₂) (𝟙 S) (𝟙 Z)) (𝟙 (X₂ ⊗ X₁) ⊗ₘ braid S Z)) ≪⊗≫
    whiskerLeftIso ((braid S (X₁ ⊗ X₂) ⊗ₘ 𝟙 Z) ≫ assoc (X₁ ⊗ X₂) S Z) (whiskerNatLeft (braid X₁ X₂) (braidNat (𝟙 S) (𝟙 Z))) ≪⊗≫
    whiskerRightIso (hexR S (X₁ ⊗ X₂) Z).symm (braid X₁ X₂ ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 S)) ≪⊗≫
    whiskerLeftIso (assoc S (X₁ ⊗ X₂) Z ≫ braid S ((X₁ ⊗ X₂) ⊗ Z)) (assocNat (braid X₁ X₂) (𝟙 Z) (𝟙 S)).symm ≪⊗≫
    Iso.refl _

theorem slideWhiskerRightHexR_breen (S X₁ X₂ Z : B) :
    slideWhiskerRightHexR S (braid X₁ X₂) Z = slideWhiskerRightHexRBreen S X₁ X₂ Z := by
  unfold slideWhiskerRightHexR slideWhiskerRightHexRBreen
  rw [braidNat_snd_eq_viaBreen]

/-- `slideWhiskerRightFree S (braid X₁ X₂) Z` with the Yang–Baxter cell inside. -/
def slideWhiskerRightFreeBreen (S X₁ X₂ Z : B) :
    (𝟙 S ⊗ₘ (braid X₁ X₂ ⊗ₘ 𝟙 Z)) ≫ braid S ((X₂ ⊗ X₁) ⊗ Z) ≅ braid S ((X₁ ⊗ X₂) ⊗ Z) ≫ ((braid X₁ X₂ ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocCounit S (X₁ ⊗ X₂) Z).symm ((𝟙 S ⊗ₘ (braid X₁ X₂ ⊗ₘ 𝟙 Z)) ≫ braid S ((X₂ ⊗ X₁) ⊗ Z)) ≪⊗≫
    whiskerLeftIso (assocInv S (X₁ ⊗ X₂) Z ≫ assoc S (X₁ ⊗ X₂) Z ≫ (𝟙 S ⊗ₘ (braid X₁ X₂ ⊗ₘ 𝟙 Z)) ≫ braid S ((X₂ ⊗ X₁) ⊗ Z)) (assocUnit (X₂ ⊗ X₁) Z S) ≪⊗≫
    whiskerLeftIso (assocInv S (X₁ ⊗ X₂) Z) (whiskerRightIso (slideWhiskerRightHexRBreen S X₁ X₂ Z) (assocInv (X₂ ⊗ X₁) Z S)) ≪⊗≫
    whiskerLeftIso (assocInv S (X₁ ⊗ X₂) Z ≫ assoc S (X₁ ⊗ X₂) Z ≫ braid S ((X₁ ⊗ X₂) ⊗ Z) ≫ ((braid X₁ X₂ ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 S)) (assocUnit (X₂ ⊗ X₁) Z S).symm ≪⊗≫
    whiskerRightIso (assocCounit S (X₁ ⊗ X₂) Z) (braid S ((X₁ ⊗ X₂) ⊗ Z) ≫ ((braid X₁ X₂ ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 S)) ≪⊗≫
    Iso.refl _

theorem slideWhiskerRightFree_breen (S X₁ X₂ Z : B) :
    slideWhiskerRightFree S (braid X₁ X₂) Z = slideWhiskerRightFreeBreen S X₁ X₂ Z := by
  unfold slideWhiskerRightFree slideWhiskerRightFreeBreen
  rw [slideWhiskerRightHexR_breen]

/-- `cyclicShiftSlideZMid` (Region6f3d1) with its two letter slides elementarised (used by the head at `S S' R R'`). -/
def cyclicShiftSlideZMidE (R R' S S' : B) :
    ((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ hexSTgt R S' R') ≫ (𝟙 S ⊗ₘ assoc R' R S')) ≫ braid S (R' ⊗ (R ⊗ S')) ≅ braid S ((R ⊗ S') ⊗ R') ≫ ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≫ (assoc R' R S' ⊗ₘ 𝟙 S)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (𝟙 S ⊗ₘ assoc R S' R') (whiskerLeftIso (𝟙 S ⊗ₘ hexSTgt R S' R') (braidNat (𝟙 S) (assoc R' R S'))) ≪⊗≫
    whiskerLeftIso (𝟙 S ⊗ₘ assoc R S' R') (whiskerRightIso (whiskerRightIso (tensorLeftComp S (𝟙 R ⊗ₘ braid S' R') (assocInv R R' S' ≫ (braid R R' ⊗ₘ 𝟙 S'))).symm (braid S ((R' ⊗ R) ⊗ S'))) (assoc R' R S' ⊗ₘ 𝟙 S)) ≪⊗≫
    whiskerLeftIso (𝟙 S ⊗ₘ assoc R S' R') (whiskerRightIso (whiskerLeftIso (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) (whiskerRightIso (tensorLeftComp S (assocInv R R' S') (braid R R' ⊗ₘ 𝟙 S')).symm (braid S ((R' ⊗ R) ⊗ S')))) (assoc R' R S' ⊗ₘ 𝟙 S)) ≪⊗≫
    whiskerLeftIso (𝟙 S ⊗ₘ assoc R S' R') (whiskerRightIso (whiskerLeftIso (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) (whiskerLeftIso (𝟙 S ⊗ₘ assocInv R R' S') (slideWhiskerRightFreeBreen S R R' S'))) (assoc R' R S' ⊗ₘ 𝟙 S)) ≪⊗≫
    whiskerLeftIso (𝟙 S ⊗ₘ assoc R S' R') (whiskerRightIso (whiskerLeftIso (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) (whiskerRightIso (braidNat (𝟙 S) (assocInv R R' S')) ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))) (assoc R' R S' ⊗ₘ 𝟙 S)) ≪⊗≫
    whiskerLeftIso (𝟙 S ⊗ₘ assoc R S' R') (whiskerRightIso (whiskerRightIso (slideWhiskerLeftFreeBreen S R S' R') ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))) (assoc R' R S' ⊗ₘ 𝟙 S)) ≪⊗≫
    whiskerRightIso (braidNat (𝟙 S) (assoc R S' R')) ((((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≫ (assoc R' R S' ⊗ₘ 𝟙 S)) ≪⊗≫
    Iso.refl _

theorem slideZMid_eq_E (R R' S S' : B) : cyclicShiftSlideZMid R R' S S' = cyclicShiftSlideZMidE R R' S S' := by
  unfold cyclicShiftSlideZMid cyclicShiftSlideZMidE
  rw [braidNat_whiskerLeft_eq_free, braidNat_whiskerRight_eq_free, slideWhiskerLeftFree_breen, slideWhiskerRightFree_breen]

/-- `cyclicShiftSlideVMid` (Region6fT14) with its two letter slides elementarised (the tail). -/
def cyclicShiftSlideVMidE (R R' S S' : B) :
    ((𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ hexRTgt R' S' S) ≫ (𝟙 R ⊗ₘ assocInv S' S R')) ≫ braid R ((S' ⊗ S) ⊗ R') ≅ braid R (R' ⊗ (S' ⊗ S)) ≫ ((assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ assocInv R' S' S) (whiskerLeftIso (𝟙 R ⊗ₘ hexRTgt R' S' S) (braidNat (𝟙 R) (assocInv S' S R'))) ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ assocInv R' S' S) (whiskerRightIso (whiskerRightIso (tensorLeftComp R (braid R' S' ⊗ₘ 𝟙 S) (assoc S' R' S ≫ (𝟙 S' ⊗ₘ braid R' S))).symm (braid R (S' ⊗ (S ⊗ R')))) (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ assocInv R' S' S) (whiskerRightIso (whiskerLeftIso (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (tensorLeftComp R (assoc S' R' S) (𝟙 S' ⊗ₘ braid R' S)).symm (braid R (S' ⊗ (S ⊗ R'))))) (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ assocInv R' S' S) (whiskerRightIso (whiskerLeftIso (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) (whiskerLeftIso (𝟙 R ⊗ₘ assoc S' R' S) (slideWhiskerLeftFreeBreen R S' R' S))) (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ assocInv R' S' S) (whiskerRightIso (whiskerLeftIso (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (braidNat (𝟙 R) (assoc S' R' S)) ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R))) (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ assocInv R' S' S) (whiskerRightIso (whiskerRightIso (slideWhiskerRightFreeBreen R R' S' S) ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R))) (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (braidNat (𝟙 R) (assocInv R' S' S)) ((((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    Iso.refl _

theorem slideVMid_eq_E (R R' S S' : B) : cyclicShiftSlideVMid R R' S S' = cyclicShiftSlideVMidE R R' S S' := by
  unfold cyclicShiftSlideVMid cyclicShiftSlideVMidE
  rw [braidNat_whiskerLeft_eq_free, braidNat_whiskerRight_eq_free, slideWhiskerLeftFree_breen, slideWhiskerRightFree_breen]

end BraidedMonoidalBicategory
end Cattrace
