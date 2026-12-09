import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f3b
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3c

/-!
# Region 6f₃c of the MIRROR mate identity: the Mᵐ-half, Stage 2, P2.2bᵐ — slide_Zᵐ's letter preparation exposed; FBᵐ's LHS `cyclicShiftMirrorFPartKZ`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3c` (md5 c7c20459; generator `gen_region6f3c_mirror.py`). Inside `cyclicShiftMirrorSlideZHex`
the first four cells — `(trWhisk μ_Zᵐ S)⁻¹`, two tensorator unfusions, `trWhisk (hexR R' S' R) S` — prepare the letter `b_{R',Zᵐ} ⊗ S` as
`(a•_{R',S',R} ⊗ S) ⊙ (hexRTgt R' S' R ⊗ S) ⊙ (a•_{S',R,R'} ⊗ S)` before any strand of `S` slides; only the slide of `a•_{S',R,R'} ⊗ S` (on the letter after)
is interleaved, and one interchange (CS's generic `squarePaste_whiskerRight_trans`, cited from the landed Region6f3c — the mirror's slide has the same
`squarePaste` shape) puts it after. The four cells are `cyclicShiftMirrorSlideZPrep`, the partner of the second-stage re-closing of `b_{R',Zᵐ} ⊗ S` in
`cyclicShiftMirrorFPart`; with `cyclicShiftMirrorKillLOpen` (Region6f3bᵐ) they form FBᵐ's LHS `cyclicShiftMirrorFPartKZ`.

* `cyclicShiftMirrorSlideZPrep`, `cyclicShiftMirrorSlideZHexRest`, `slideZHexMirror_eq_prep`;
* `cyclicShiftMirrorLambdaLCoreΦ₂`, `cyclicShiftMirrorLambdaLCore₃Pre₃`, `lambdaLMirrorCore₃Pre₂_eq₃`; `cyclicShiftMirrorMiddlePSide₃`, `middlePSideMirror₂_eq₃`;
* `cyclicShiftMirrorFPartKZ` (FBᵐ's LHS), `cyclicShiftMirrorMiddleM₉ : Word₀ᵐ ≅ Word₅ᵐ`, `middleMMirror_eq₉` — PROVED.

Dictionary of this module: CS's text letter for letter through the M-side atoms, the slide atoms of Region6e6zᵐ (`tlWhisk S e ↦ trWhisk eᵐ S`,
`tensorLeftComp S x y ↦ tensorRightComp xᵐ yᵐ S`, `braidNat (𝟙 S) x ↦ braidNat xᵐ (𝟙 S)`, `braid S w ↦ braid wᵐ S`; the letter `b_{Z,R'} ↦ b_{R',Zᵐ}`,
`hexS R S' R' ↦ hexR R' S' R`) and the F/G atoms of Regions 6f3aᵐ/6f3bᵐ. The splits, the regroupings and the cited interchange transcribe.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- slide_Zᵐ's letter preparation: `(trWhisk μ_Zᵐ S)⁻¹`, the two unfusions, `trWhisk (hexR R' S' R) S` — from `b_{R',Zᵐ} ⊗ S` to
`(a•_{R',S',R} ⊗ S) ⊙ (hexRTgt R' S' R ⊗ S) ⊙ (a•_{S',R,R'} ⊗ S)`. The partner of the re-closing of `b_{R',Zᵐ} ⊗ S` (FBᵐ); the mirror of CS's `cyclicShiftSlideZPrep`. -/
def cyclicShiftMirrorSlideZPrep (R R' S S' : B) :
    (braid R' (S' ⊗ R) ⊗ₘ 𝟙 S) ≅ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ (hexRTgt R' S' R ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) :=
  (trWhisk (cyclicShiftMirrorSlideZLetter R R' S') S).symm ≪≫
    (tensorRightComp (assocInv R' S' R) (hexRSrc R' S' R ≫ assocInv S' R R') S).symm ≪≫
    whiskerLeftIso (assocInv R' S' R ⊗ₘ 𝟙 S)
      ((tensorRightComp (hexRSrc R' S' R) (assocInv S' R R') S).symm ≪≫ whiskerRightIso (trWhisk (hexR R' S' R) S) (assocInv S' R R' ⊗ₘ 𝟙 S))

/-- `cyclicShiftMirrorSlideZHex` after the preparation: the slides of the letters of `hexRTgt R' S' R ⊗ S`, of `a•_{S',R,R'} ⊗ S` and `a•_{R',S',R} ⊗ S` across `S`,
the fusions, `(tlWhisk S (hexR R' S' R))⁻¹` and `tlWhisk S μ_Zᵐ` — the same cells as in `cyclicShiftMirrorSlideZHex`. -/
def cyclicShiftMirrorSlideZHexRest (R R' S S' : B) :
    ((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ (hexRTgt R' S' R ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S)) ≫ braid ((S' ⊗ R) ⊗ R') S ≅ braid (R' ⊗ (S' ⊗ R)) S ≫ (𝟙 S ⊗ₘ braid R' (S' ⊗ R)) :=
  squarePaste (braidNat (assocInv R' S' R) (𝟙 S))
      (squarePaste
          (              (whiskerRightIso (tensorRightComp (braid R' S' ⊗ₘ 𝟙 R) (assoc S' R' R ≫ (𝟙 S' ⊗ₘ braid R' R)) S).symm (braid (S' ⊗ (R ⊗ R')) S) ≪≫
                squarePaste (braidNat (braid R' S' ⊗ₘ 𝟙 R) (𝟙 S))
                  (whiskerRightIso (tensorRightComp (assoc S' R' R) (𝟙 S' ⊗ₘ braid R' R) S).symm (braid (S' ⊗ (R ⊗ R')) S) ≪≫
                    squarePaste (braidNat (assoc S' R' R) (𝟙 S)) (braidNat (𝟙 S' ⊗ₘ braid R' R) (𝟙 S)) ≪≫
                    whiskerLeftIso (braid ((S' ⊗ R') ⊗ R) S) (tensorLeftComp S (assoc S' R' R) (𝟙 S' ⊗ₘ braid R' R))) ≪≫
                whiskerLeftIso (braid ((R' ⊗ S') ⊗ R) S) (tensorLeftComp S (braid R' S' ⊗ₘ 𝟙 R) (assoc S' R' R ≫ (𝟙 S' ⊗ₘ braid R' R)))) ≪≫
              whiskerLeftIso (braid ((R' ⊗ S') ⊗ R) S) (tlWhisk S (hexR R' S' R)).symm)
          (braidNat (assocInv S' R R') (𝟙 S)) ≪≫
        whiskerLeftIso (braid ((R' ⊗ S') ⊗ R) S) (tensorLeftComp S (hexRSrc R' S' R) (assocInv S' R R'))) ≪≫
    whiskerLeftIso (braid (R' ⊗ (S' ⊗ R)) S) (tensorLeftComp S (assocInv R' S' R) (hexRSrc R' S' R ≫ assocInv S' R R')) ≪≫
    whiskerLeftIso (braid (R' ⊗ (S' ⊗ R)) S) (tlWhisk S (cyclicShiftMirrorSlideZLetter R R' S'))

set_option maxHeartbeats 1000000 in
/-- slide_Zᵐ's hex form is the preparation (whiskered by the braid) followed by the rest: one interchange of `trWhisk (hexR R' S' R) S` with the slide of
`a•_{S',R,R'} ⊗ S` (CS's generic `squarePaste_whiskerRight_trans`, cited), then coherence. -/
theorem slideZHexMirror_eq_prep (R R' S S' : B) :
    cyclicShiftMirrorSlideZHex R R' S S' =
      whiskerRightIso (cyclicShiftMirrorSlideZPrep R R' S S') (braid ((S' ⊗ R) ⊗ R') S) ≪≫ cyclicShiftMirrorSlideZHexRest R R' S S' := by
  unfold cyclicShiftMirrorSlideZHex
  rw [squarePaste_whiskerRight_trans]
  ext
  simp only [cyclicShiftMirrorSlideZPrep, cyclicShiftMirrorSlideZHexRest, squarePaste_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `Φᵐ` after slide_Zᵐ: `L3''⁻¹`, `L3'⁻¹`, `L3⁻¹`, `ε_{R',Zᵐ,S}`. -/
def cyclicShiftMirrorLambdaLCoreΦ₂ (R R' S S' : B) :
    assocInv R' (S' ⊗ R) S ≫ (braid (R' ⊗ (S' ⊗ R)) S ≫ (𝟙 S ⊗ₘ braid R' (S' ⊗ R))) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≅ (𝟙 R' ⊗ₘ braid (S' ⊗ R) S) ≫ assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ R) S ≫ braid (R' ⊗ (S' ⊗ R)) S) (whiskerRightIso (assocCounit S R' (S' ⊗ R)).symm ((𝟙 S ⊗ₘ braid R' (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))) ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ R) S) (whiskerRightIso (assocUnit R' (S' ⊗ R) S) (braid (R' ⊗ (S' ⊗ R)) S ≫ assocInv S R' (S' ⊗ R) ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ braid R' (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))) ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ R) S ≫ assoc R' (S' ⊗ R) S) (whiskerRightIso (hexS R' (S' ⊗ R) S) (assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ braid R' (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))) ≪⊗≫
    (whiskerRightIso (assocCounit R' (S' ⊗ R) S) ((𝟙 R' ⊗ₘ braid (S' ⊗ R) S) ≫ ((assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))))) ≪⊗≫
    Iso.refl _

/-- `Λᵐ_L`'s core₃Pre after KillLᵐ's opening block and slide_Zᵐ's preparation: the rest of slide_Zᵐ's hex form, `Φᵐ₂`, the kill's rest. -/
def cyclicShiftMirrorLambdaLCore₃Pre₃ (R R' S S' : B) :
    (assoc R' S (S' ⊗ R) ≫ ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) ≫ (𝟙 R' ⊗ₘ assocInv S' R S)) ≫ assocInv R' (S' ⊗ R) S) ≫ (((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ (hexRTgt R' S' R ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S)) ≫ braid ((S' ⊗ R) ⊗ R') S) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≅ assoc R' S (S' ⊗ R) ≫ assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) ≫ (𝟙 R' ⊗ₘ assocInv S' R S)) ≫ assocInv R' (S' ⊗ R) S) (whiskerRightIso (cyclicShiftMirrorSlideZHexRest R R' S S') ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) ≫ (𝟙 R' ⊗ₘ assocInv S' R S))) (cyclicShiftMirrorLambdaLCoreΦ₂ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerRightIso (cyclicShiftMirrorKillLRest R R' S S') (assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- `cyclicShiftMirrorLambdaLCore₃Pre₂` is slide_Zᵐ's preparation first (`slideZHexMirror_eq_prep`; regrouping). -/
theorem lambdaLMirrorCore₃Pre₂_eq₃ (R R' S S' : B) :
    cyclicShiftMirrorLambdaLCore₃Pre₂ R R' S S' = Iso.refl _ ≪⊗≫ whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) ≫ (𝟙 R' ⊗ₘ assocInv S' R S)) ≫ assocInv R' (S' ⊗ R) S) (whiskerRightIso (whiskerRightIso (cyclicShiftMirrorSlideZPrep R R' S S') (braid ((S' ⊗ R) ⊗ R') S)) ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫ cyclicShiftMirrorLambdaLCore₃Pre₃ R R' S S' := by
  unfold cyclicShiftMirrorLambdaLCore₃Pre₂ cyclicShiftMirrorLambdaLCore₃Pre₃ cyclicShiftMirrorLambdaLCoreΦ cyclicShiftMirrorLambdaLCoreΦ₂
  rw [slideZHexMirror_eq_prep]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The Pᵐ-side cells after KillLᵐ's opening block and slide_Zᵐ's preparation. -/
def cyclicShiftMirrorMiddlePSide₃ (R R' S S' : B) :
    (assoc R' S (S' ⊗ R) ≫ ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) ≫ (𝟙 R' ⊗ₘ assocInv S' R S)) ≫ assocInv R' (S' ⊗ R) S) ≫ (((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ (hexRTgt R' S' R ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S)) ≫ braid ((S' ⊗ R) ⊗ R') S) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≅ (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R')) :=
  Iso.refl _ ≪⊗≫ cyclicShiftMirrorLambdaLCore₃Pre₃ R R' S S' ≪⊗≫
    whiskerRightIso (assocUnit R' S (S' ⊗ R)).symm (hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    whiskerRightIso (assocCounit (R' ⊗ S) S' R).symm (hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (strandBlockHexToHalf R' S S' R) (assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (strandBlockHalfToWord R' S S' R) (assocInv S S' (R ⊗ R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- `cyclicShiftMirrorMiddlePSide₂` is slide_Zᵐ's preparation first (`lambdaLMirrorCore₃Pre₂_eq₃`; regrouping). -/
theorem middlePSideMirror₂_eq₃ (R R' S S' : B) :
    cyclicShiftMirrorMiddlePSide₂ R R' S S' = Iso.refl _ ≪⊗≫ whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) ≫ (𝟙 R' ⊗ₘ assocInv S' R S)) ≫ assocInv R' (S' ⊗ R) S) (whiskerRightIso (whiskerRightIso (cyclicShiftMirrorSlideZPrep R R' S S') (braid ((S' ⊗ R) ⊗ R') S)) ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫ cyclicShiftMirrorMiddlePSide₃ R R' S S' := by
  unfold cyclicShiftMirrorMiddlePSide₂ cyclicShiftMirrorMiddlePSide₃
  rw [lambdaLMirrorCore₃Pre₂_eq₃]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- FBᵐ's LHS: the f'ᵐ-cells of `Yᵐ_M` (`cyclicShiftMirrorFPart`), KillLᵐ's opening block, slide_Zᵐ's preparation — from the fully opened `f'ᵐ` with `P'ᵐ`'s frame to
`a_{R',S,Zᵐ} ⊙ ((R' ⊗ a•_{S,S',R}) ⊙ H1ᵐ ⊙ (R' ⊗ a•_{S',R,S})) ⊙ a•_{R',Zᵐ,S} ⊙ ((a•_{R',S',R} ⊗ S) ⊙ (hexRTgt R' S' R ⊗ S) ⊙ (a•_{S',R,R'} ⊗ S))`.
The mirror of CS's `cyclicShiftFPartKZ` (SU2's brick `fPartKZ_eq_frame` is about the lower one). -/
def cyclicShiftMirrorFPartKZ (R R' S S' : B) :
    (blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S ≅
      assoc R' S (S' ⊗ R) ≫ ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) ≫ (𝟙 R' ⊗ₘ assocInv S' R S)) ≫ assocInv R' (S' ⊗ R) S ≫ ((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ (hexRTgt R' S' R ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S)) :=
  cyclicShiftMirrorFPart R R' S S' ≪⊗≫ cyclicShiftMirrorKillLOpen R R' S S' ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) ≫ (𝟙 R' ⊗ₘ assocInv S' R S)) ≫ assocInv R' (S' ⊗ R) S) (cyclicShiftMirrorSlideZPrep R R' S S') ≪⊗≫ Iso.refl _

/-- `Mᵐ₉`: `Mᵐ₈` with FBᵐ's LHS `cyclicShiftMirrorFPartKZ` as one cell, the rest of the Pᵐ-side after it. -/
def cyclicShiftMirrorMiddleM₉ (R R' S S' : B) : cyclicShiftMirrorOpenWord₀ R R' S S' ≅ cyclicShiftMirrorOpenWord₅ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R)
      (whiskerLeftIso (assocInv (S' ⊗ R) R' S) (whiskerRightIso (strandBlockNestedRest S' R R' S).symm (assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso ((blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S) (cyclicShiftMirrorPPart R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorFPartKZ R R' S S') ((braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≫ (blockBraidFront S S' R R' ≫ blockBraidHalfL S S' R R' ≫ blockBraidBack S S' R R')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorMiddlePSide₃ R R' S S') (blockBraidFront S S' R R' ≫ blockBraidHalfL S S' R R' ≫ blockBraidBack S S' R R') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R')) (whiskerLeftIso (blockBraidFront S S' R R') (whiskerRightIso (blockBraidHalfLToWordL S S' R R') (blockBraidBack S S' R R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- P2.2bᵐ: `cyclicShiftMirrorMiddleM₈ = cyclicShiftMirrorMiddleM₉` (`middlePSideMirror₂_eq₃`; regrouping). -/
theorem middleMMirror_eq₉ (R R' S S' : B) : cyclicShiftMirrorMiddleM₈ R R' S S' = cyclicShiftMirrorMiddleM₉ R R' S S' := by
  unfold cyclicShiftMirrorMiddleM₈ cyclicShiftMirrorMiddleM₉ cyclicShiftMirrorFPartKZ
  rw [middlePSideMirror₂_eq₃]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
