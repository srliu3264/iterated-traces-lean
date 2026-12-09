import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f3d1
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3d2

/-!
# Region 6f₃d₂ of the MIRROR mate identity: the Mᵐ-half, Stage 2, P2.5bᵐ — slide_Zᵐ's tail moved to `strandBlockHalfToWord`; `cyclicShiftMirrorPBrickPSlide` in `Yᵐ_M`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3d2` (md5 ecdd723c; generator `gen_region6f3d2_mirror.py`). After Region6f3d₁ᵐ the Pᵐ-side of
`Yᵐ_M` is: slide_Zᵐ's letter slides, slide_Zᵐ's tail (on the letters `(S ⊗ a•_{R',S',R}) ⊙ (S ⊗ hexRTgt R' S' R) ⊙ (S ⊗ a•_{S',R,R'})` right of `b_{Zᵐ⊗R',S}`), then
`Φᵐ₂`, the kill's rest, B5ᵐ's two units and L5–L6 — all on the letters LEFT of the tail's — then `strandBlockHalfToWord`'s opening `tensorLeftIso₃₃ S (hexR R' S' R)`
on `(S ⊗ a_{R',S',R}) ⊙ (S ⊗ b_{R',Zᵐ}) ⊙ (S ⊗ a_{S',R,R'})`. One interchange moves the tail past the left cells, and the tail between the two frames followed by the
opening is `cyclicShiftMirrorPBrickPSlide` (`pBrickPSlideMirror_eq_tail`), the slide side of brick PB'ᵐ; `pBrickPMirror_core` replaces it by the frame side.

* `whiskerIso_exchange_left_right` (generic, CS's, cited); `strandBlockHexToHalfLeft`, `strandBlockHexToHalf_eq_left` (the G twins of CS's G′ pieces);
* `cyclicShiftMirrorLambdaLCoreΦ₂L`, `lambdaLMirrorCoreΦ₂_eq_left`; `cyclicShiftMirrorPSideLeft` (the left cells as one iso);
* `middlePSideMirror₃_regroup`, `cyclicShiftMirrorMiddlePSide₄`, `middlePSideMirror₃_eq₄`; `cyclicShiftMirrorMiddleM₁₀ : Word₀ᵐ ≅ Word₅ᵐ`, `middleMMirror_eq₁₀` — PROVED.

Dictionary of this module: node G′ ↦ node G with the letters reversed (`blockStrandHexToHalfLeft R S' S R' ↦ strandBlockHexToHalfLeft R' S S' R`; generically
`assocInv X Y (Z ⊗ W) ↦ assoc (X ⊗ Y) Z W`, `𝟙 (X ⊗ Y) ⊗ₘ braid Z W ↦ braid X Y ⊗ₘ 𝟙 (Z ⊗ W)`, `tensorIdLeft X Y (braid Z W) ↦ tensorIdRight (braid X Y) Z W`,
`assocInvNat (𝟙 X) (𝟙 Y) (braid Z W) ↦ assocNat (braid X Y) (𝟙 Z) (𝟙 W)`, `pentRev X Y W Z ↦ pentagonator Y X Z W`), the slide atoms of Region6e6zᵐ, the PB'ᵐ letters
and the F/G atoms; the regroupings and the cited interchange transcribe.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The frame moves L5–L6 of `strandBlockHexToHalf X Y Z W` (SU2's G node) without the two letters `(Y ⊗ b_{X,Z⊗W}) ⊙ (Y ⊗ a_{Z,W,X})` on their right, which they
do not touch: from `a_{X⊗Y,Z,W} ⊙ (b_{X,Y} ⊗ 𝟙_{Z⊗W}) ⊙ a_{Y,X,Z⊗W}` to `((b_{X,Y} ⊗ Z) ⊗ W) ⊙ (a_{Y,X,Z} ⊗ W) ⊙ a_{Y,X⊗Z,W} ⊙ (Y ⊗ a_{X,Z,W})`. The G twin of CS's
`blockStrandHexToHalfLeft`. -/
def strandBlockHexToHalfLeft (X Y Z W : B) :
    assoc (X ⊗ Y) Z W ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≅
      ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W) ≫ assoc Y (X ⊗ Z) W ≫ (𝟙 Y ⊗ₘ assoc X Z W) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso
      (whiskerLeftIso (assoc (X ⊗ Y) Z W) (tensorIdRight (braid X Y) Z W).symm ≪≫
        (assocNat (braid X Y) (𝟙 Z) (𝟙 W)).symm)
      (assoc Y X (Z ⊗ W)) ≪⊗≫
    whiskerLeftIso ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) (pentagonator Y X Z W).symm ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- `strandBlockHexToHalf` is its left part whiskered by the two letters on the right (coherence). -/
theorem strandBlockHexToHalf_eq_left (X Y Z W : B) :
    strandBlockHexToHalf X Y Z W =
      Iso.refl _ ≪⊗≫ whiskerRightIso (strandBlockHexToHalfLeft X Y Z W) ((𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ≪⊗≫ Iso.refl _ := by
  unfold strandBlockHexToHalf strandBlockHexToHalfLeft
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `Φᵐ₂` without the right factor `(S ⊗ b_{R',Zᵐ}) ⊙ Tᵐ`, which its cells do not touch: `L3''⁻¹`, `L3'⁻¹`, `L3⁻¹`, `ε_{R',Zᵐ,S}` on
`a•_{R',Zᵐ,S} ⊙ b_{Zᵐ⊗R',S}`. -/
def cyclicShiftMirrorLambdaLCoreΦ₂L (R R' S S' : B) :
    assocInv R' (S' ⊗ R) S ≫ braid (R' ⊗ (S' ⊗ R)) S ≅ (𝟙 R' ⊗ₘ braid (S' ⊗ R) S) ≫ assocInv R' S (S' ⊗ R) ≫ (braid R' S ⊗ₘ 𝟙 (S' ⊗ R)) ≫ assoc S R' (S' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ R) S ≫ braid (R' ⊗ (S' ⊗ R)) S) (assocCounit S R' (S' ⊗ R)).symm ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ R) S) (whiskerRightIso (assocUnit R' (S' ⊗ R) S) (braid (R' ⊗ (S' ⊗ R)) S ≫ assocInv S R' (S' ⊗ R) ≫ assoc S R' (S' ⊗ R))) ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ R) S ≫ assoc R' (S' ⊗ R) S) (whiskerRightIso (hexS R' (S' ⊗ R) S) (assoc S R' (S' ⊗ R))) ≪⊗≫
    whiskerRightIso (assocCounit R' (S' ⊗ R) S) ((𝟙 R' ⊗ₘ braid (S' ⊗ R) S) ≫ assocInv R' S (S' ⊗ R) ≫ (braid R' S ⊗ₘ 𝟙 (S' ⊗ R)) ≫ assoc S R' (S' ⊗ R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- `Φᵐ₂` is its left part whiskered by `(S ⊗ b_{R',Zᵐ}) ⊙ Tᵐ` (coherence). -/
theorem lambdaLMirrorCoreΦ₂_eq_left (R R' S S' : B) :
    cyclicShiftMirrorLambdaLCoreΦ₂ R R' S S' =
      Iso.refl _ ≪⊗≫ whiskerRightIso (cyclicShiftMirrorLambdaLCoreΦ₂L R R' S S') ((𝟙 S ⊗ₘ braid R' (S' ⊗ R)) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≪⊗≫ Iso.refl _ := by
  unfold cyclicShiftMirrorLambdaLCoreΦ₂ cyclicShiftMirrorLambdaLCoreΦ₂L
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The Pᵐ-side cells between slide_Zᵐ's tail letters and `strandBlockHalfToWord`, on the letters left of the tail: `Φᵐ₂`, the kill's rest, B5ᵐ's two units,
L5–L6 — from `a_{R',S,Zᵐ} ⊙ [KillLᵐ's opened block] ⊙ a•_{R',Zᵐ,S} ⊙ b_{Zᵐ⊗R',S}` to `a•_{R'⊗S,S',R} ⊙ ((b_{R',S} ⊗ S') ⊗ R) ⊙ (a_{S,R',S'} ⊗ R) ⊙ a_{S,R'⊗S',R} ⊙ (S ⊗ a_{R',S',R})`. -/
def cyclicShiftMirrorPSideLeft (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) ≫ (𝟙 R' ⊗ₘ assocInv S' R S)) ≫ assocInv R' (S' ⊗ R) S ≫ braid (R' ⊗ (S' ⊗ R)) S ≅ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ assoc R' S' R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) ≫ (𝟙 R' ⊗ₘ assocInv S' R S))) (cyclicShiftMirrorLambdaLCoreΦ₂L R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerRightIso (cyclicShiftMirrorKillLRest R R' S S') (assocInv R' S (S' ⊗ R) ≫ (braid R' S ⊗ₘ 𝟙 (S' ⊗ R)) ≫ assoc S R' (S' ⊗ R))) ≪⊗≫
    whiskerRightIso (assocUnit R' S (S' ⊗ R)).symm ((braid R' S ⊗ₘ 𝟙 (S' ⊗ R)) ≫ assoc S R' (S' ⊗ R)) ≪⊗≫
    whiskerRightIso (assocCounit (R' ⊗ S) S' R).symm ((braid R' S ⊗ₘ 𝟙 (S' ⊗ R)) ≫ assoc S R' (S' ⊗ R)) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (strandBlockHexToHalfLeft R' S S' R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- The Pᵐ-side after slide_Zᵐ's preparation, regrouped: the letter slides, the tail cell, the left cells, `strandBlockHalfToWord`'s opening
(`slideZHexRestMirror_eq_tail`, the two `_eq_left`s, coherence). -/
theorem middlePSideMirror₃_regroup (R R' S S' : B) :
    cyclicShiftMirrorMiddlePSide₃ R R' S S' =
      Iso.refl _ ≪⊗≫ whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) ≫ (𝟙 R' ⊗ₘ assocInv S' R S)) ≫ assocInv R' (S' ⊗ R) S) (whiskerRightIso (cyclicShiftMirrorSlideZMid R R' S S') ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
        (whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) ≫ (𝟙 R' ⊗ₘ assocInv S' R S)) ≫ assocInv R' (S' ⊗ R) S ≫ braid (R' ⊗ (S' ⊗ R)) S) (whiskerRightIso (cyclicShiftMirrorSlideZTail R R' S S') ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪≫
          whiskerRightIso (cyclicShiftMirrorPSideLeft R R' S S') ((𝟙 S ⊗ₘ braid R' (S' ⊗ R)) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
        whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R) (whiskerRightIso (tensorLeftIso₃₃ S (hexR R' S' R)) (assocInv S S' (R ⊗ R'))) ≪⊗≫
        Iso.refl _ := by
  unfold cyclicShiftMirrorMiddlePSide₃ cyclicShiftMirrorLambdaLCore₃Pre₃ cyclicShiftMirrorPSideLeft strandBlockHalfToWord
  rw [slideZHexRestMirror_eq_tail, lambdaLMirrorCoreΦ₂_eq_left, strandBlockHexToHalf_eq_left]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The Pᵐ-side cells after slide_Zᵐ's preparation with slide_Zᵐ's tail moved next to `strandBlockHalfToWord`'s opening: BB's `cyclicShiftMirrorPBrickPSlide`
(the slide side of brick PB'ᵐ) as one cell. -/
def cyclicShiftMirrorMiddlePSide₄ (R R' S S' : B) :
    (assoc R' S (S' ⊗ R) ≫ ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) ≫ (𝟙 R' ⊗ₘ assocInv S' R S)) ≫ assocInv R' (S' ⊗ R) S) ≫ (((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ (hexRTgt R' S' R ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S)) ≫ braid ((S' ⊗ R) ⊗ R') S) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≅ (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R')) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) ≫ (𝟙 R' ⊗ₘ assocInv S' R S)) ≫ assocInv R' (S' ⊗ R) S) (whiskerRightIso (cyclicShiftMirrorSlideZMid R R' S S') ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorPSideLeft R R' S S') (((𝟙 S ⊗ₘ assocInv R' S' R) ≫ ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) ≫ (𝟙 S ⊗ₘ assocInv S' R R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorPBrickPSlide R R' S S') (assocInv S S' (R ⊗ R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- P2.5bᵐ: slide_Zᵐ's tail passes the left cells (one interchange, CS's generic `whiskerIso_exchange_left_right`, cited) and joins `strandBlockHalfToWord`'s opening
into `cyclicShiftMirrorPBrickPSlide` (`pBrickPSlideMirror_eq_tail`). -/
theorem middlePSideMirror₃_eq₄ (R R' S S' : B) : cyclicShiftMirrorMiddlePSide₃ R R' S S' = cyclicShiftMirrorMiddlePSide₄ R R' S S' := by
  rw [middlePSideMirror₃_regroup, whiskerIso_exchange_left_right]
  unfold cyclicShiftMirrorMiddlePSide₄
  rw [pBrickPSlideMirror_eq_tail]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `Mᵐ₁₀`: `Mᵐ₉` with the Pᵐ-side's tail next to `strandBlockHalfToWord` — `cyclicShiftMirrorPBrickPSlide` is one cell of it. -/
def cyclicShiftMirrorMiddleM₁₀ (R R' S S' : B) : cyclicShiftMirrorOpenWord₀ R R' S S' ≅ cyclicShiftMirrorOpenWord₅ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R)
      (whiskerLeftIso (assocInv (S' ⊗ R) R' S) (whiskerRightIso (strandBlockNestedRest S' R R' S).symm (assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso ((blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S) (cyclicShiftMirrorPPart R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorFPartKZ R R' S S') ((braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≫ (blockBraidFront S S' R R' ≫ blockBraidHalfL S S' R R' ≫ blockBraidBack S S' R R')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorMiddlePSide₄ R R' S S') (blockBraidFront S S' R R' ≫ blockBraidHalfL S S' R R' ≫ blockBraidBack S S' R R') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R')) (whiskerLeftIso (blockBraidFront S S' R R') (whiskerRightIso (blockBraidHalfLToWordL S S' R R') (blockBraidBack S S' R R'))) ≪⊗≫
    Iso.refl _

/-- P2.5bᵐ: `cyclicShiftMirrorMiddleM₉ = cyclicShiftMirrorMiddleM₁₀` (`middlePSideMirror₃_eq₄`). -/
theorem middleMMirror_eq₁₀ (R R' S S' : B) : cyclicShiftMirrorMiddleM₉ R R' S S' = cyclicShiftMirrorMiddleM₁₀ R R' S S' := by
  unfold cyclicShiftMirrorMiddleM₉ cyclicShiftMirrorMiddleM₁₀
  rw [middlePSideMirror₃_eq₄]

end BraidedMonoidalBicategory
end Cattrace
