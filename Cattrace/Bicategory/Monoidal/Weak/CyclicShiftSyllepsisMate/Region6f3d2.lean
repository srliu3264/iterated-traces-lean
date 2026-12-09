import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3d1

/-!
# Region 6f₃d₂: the M-half, Stage 2, P2.5b — slide_Z's tail moved to `blockStrandHalfToWord`; CR's `cyclicShiftPBrickPSlide` in `Y_M`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-11-18; DESIGN57.md §7.5.D''''). After Region6f3d₁ the P-side of `Y_M` is:
slide_Z's letter slides, slide_Z's tail (on the letters `(a_{R,S',R'} ⊗ S) ⊙ (hexSTgt R S' R' ⊗ S) ⊙ (a_{R',R,S'} ⊗ S)` right of `b_{S,Z⊗R'}`), then `Φ₂`,
the kill's rest, B5's two units and L5–L6 — all on the letters LEFT of the tail's — then `blockStrandHalfToWord`'s opening `tensorRightIso₃₃ (hexS R S' R') S`
on `(a•_{R,S',R'} ⊗ S) ⊙ (b_{Z,R'} ⊗ S) ⊙ (a•_{R',R,S'} ⊗ S)`. One interchange moves the tail past the left cells, and the tail between the two frames followed
by the opening is CR's `cyclicShiftPBrickPSlide` (`pBrickPSlide_eq_tail`), the slide side of brick PB'; CR's `pBrickP_core` replaces it by the frame side.

* `whiskerIso_exchange_left_right` (generic); `blockStrandHexToHalfLeft`, `blockStrandHexToHalf_eq_left` (generic);
* `cyclicShiftLambdaLCoreΦ₂L`, `lambdaLCoreΦ₂_eq_left`; `cyclicShiftPSideLeft` (the left cells as one iso);
* `middlePSide₃_regroup`, `cyclicShiftMiddlePSide₄`, `middlePSide₃_eq₄`; `cyclicShiftMiddleM₁₀ : Word₀ ≅ Word₅`, `middleM_eq₁₀` — PROVED.

Mirror (BB) / Θ-half (CR): the same regrouping and interchange at the mirrored / Θ letters.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

omit [SymmetricMonoidalBicategoryWeak B] in
/-- The interchange law at the level of isos: a 2-iso on the left factor and one on the right factor commute. -/
theorem whiskerIso_exchange_left_right {a b c : B} {f g : a ⟶ b} {h i : b ⟶ c} (η : f ≅ g) (θ : h ≅ i) :
    whiskerLeftIso f θ ≪≫ whiskerRightIso η i = whiskerRightIso η h ≪≫ whiskerLeftIso g θ := by
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whisker_exchange]

/-- The frame moves L5–L6 of `blockStrandHexToHalf X Y Z W` without the two letters `(b_{X⊗Y,W} ⊗ Z) ⊙ (a•_{W,X,Y} ⊗ Z)` on their right, which they
do not touch: from `a•_{X,Y,Z⊗W} ⊙ (𝟙_{X⊗Y} ⊗ b_{Z,W}) ⊙ a•_{X⊗Y,W,Z}` to `(X ⊗ (Y ⊗ b_{Z,W})) ⊙ (X ⊗ a•_{Y,W,Z}) ⊙ a•_{X,Y⊗W,Z} ⊙ (a•_{X,Y,W} ⊗ Z)`. -/
def blockStrandHexToHalfLeft (X Y Z W : B) :
    assocInv X Y (Z ⊗ W) ≫ (𝟙 (X ⊗ Y) ⊗ₘ braid Z W) ≫ assocInv (X ⊗ Y) W Z ≅
      (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso
      (whiskerLeftIso (assocInv X Y (Z ⊗ W)) (tensorIdLeft X Y (braid Z W)).symm ≪≫
        (assocInvNat (𝟙 X) (𝟙 Y) (braid Z W)).symm)
      (assocInv (X ⊗ Y) W Z) ≪⊗≫
    whiskerLeftIso (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) (pentRev X Y W Z).symm ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- `blockStrandHexToHalf` is its left part whiskered by the two letters on the right (coherence). -/
theorem blockStrandHexToHalf_eq_left (X Y Z W : B) :
    blockStrandHexToHalf X Y Z W =
      Iso.refl _ ≪⊗≫ whiskerRightIso (blockStrandHexToHalfLeft X Y Z W) ((braid (X ⊗ Y) W ⊗ₘ 𝟙 Z) ≫ (assocInv W X Y ⊗ₘ 𝟙 Z)) ≪⊗≫ Iso.refl _ := by
  unfold blockStrandHexToHalf blockStrandHexToHalfLeft
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `Φ₂` without the right factor `(b_{Z,R'} ⊗ S) ⊙ T`, which its cells do not touch: `L3''⁻¹`, `L3'⁻¹`, `L3⁻¹`, `η⁻¹_{S,Z,R'}` on
`a_{S,Z,R'} ⊙ b_{S,Z⊗R'}`. -/
def cyclicShiftLambdaLCoreΦ₂L (R R' S S' : B) :
    assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R') ≅ (braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R')) (assocUnit (R ⊗ S') R' S) ≪⊗≫
    whiskerLeftIso (assoc S (R ⊗ S') R') (whiskerRightIso (assocCounit S (R ⊗ S') R').symm (braid S ((R ⊗ S') ⊗ R') ≫ assoc (R ⊗ S') R' S ≫ assocInv (R ⊗ S') R' S)) ≪⊗≫
    whiskerLeftIso (assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R') (whiskerRightIso (hexR S (R ⊗ S') R') (assocInv (R ⊗ S') R' S)) ≪⊗≫
    whiskerRightIso (assocUnit S (R ⊗ S') R').symm ((braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- `Φ₂` is its left part whiskered by `(b_{Z,R'} ⊗ S) ⊙ T` (coherence). -/
theorem lambdaLCoreΦ₂_eq_left (R R' S S' : B) :
    cyclicShiftLambdaLCoreΦ₂ R R' S S' =
      Iso.refl _ ≪⊗≫ whiskerRightIso (cyclicShiftLambdaLCoreΦ₂L R R' S S') ((braid (R ⊗ S') R' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≪⊗≫ Iso.refl _ := by
  unfold cyclicShiftLambdaLCoreΦ₂ cyclicShiftLambdaLCoreΦ₂L
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The P-side cells between slide_Z's tail letters and `blockStrandHalfToWord`, on the letters left of the tail: `Φ₂`, the kill's rest, B5's two units,
L5–L6 — from `a•_{Z,S,R'} ⊙ [KillL's opened block] ⊙ a_{S,Z,R'} ⊙ b_{S,Z⊗R'}` to `a_{R,S',S⊗R'} ⊙ (R ⊗ (S' ⊗ b_{S,R'})) ⊙ (R ⊗ a•_{S',R',S}) ⊙ a•_{R,S'⊗R',S} ⊙ (a•_{R,S',R'} ⊗ S)`. -/
def cyclicShiftPSideLeft (R R' S S' : B) :
    assocInv (R ⊗ S') S R' ≫ ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) ≫ (assoc S R S' ⊗ₘ 𝟙 R')) ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R') ≅ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) ≫ (assoc S R S' ⊗ₘ 𝟙 R'))) (cyclicShiftLambdaLCoreΦ₂L R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R') (whiskerRightIso (cyclicShiftKillLRest R R' S S') (assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S)) ≪⊗≫
    whiskerRightIso (assocCounit (R ⊗ S') S R') ((𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S) ≪⊗≫
    whiskerRightIso (assocUnit R S' (S ⊗ R')) ((𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (blockStrandHexToHalfLeft R S' S R') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- The P-side after slide_Z's preparation, regrouped: the letter slides, the tail cell, the left cells, `blockStrandHalfToWord`'s opening
(`slideZHexRest_eq_tail`, the two `_eq_left`s, coherence). -/
theorem middlePSide₃_regroup (R R' S S' : B) :
    cyclicShiftMiddlePSide₃ R R' S S' =
      Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) ≫ (assoc S R S' ⊗ₘ 𝟙 R')) ≫ assoc S (R ⊗ S') R') (whiskerRightIso (cyclicShiftSlideZMid R R' S S') ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≪⊗≫
        (whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) ≫ (assoc S R S' ⊗ₘ 𝟙 R')) ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R')) (whiskerRightIso (cyclicShiftSlideZTail R R' S S') ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≪≫
          whiskerRightIso (cyclicShiftPSideLeft R R' S S') ((braid (R ⊗ S') R' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≪⊗≫
        whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) (whiskerRightIso (tensorRightIso₃₃ (hexS R S' R') S) (assoc (R' ⊗ R) S' S)) ≪⊗≫
        Iso.refl _ := by
  unfold cyclicShiftMiddlePSide₃ cyclicShiftLambdaLCore₃Pre₃ cyclicShiftPSideLeft blockStrandHalfToWord
  rw [slideZHexRest_eq_tail, lambdaLCoreΦ₂_eq_left, blockStrandHexToHalf_eq_left]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The P-side cells after slide_Z's preparation with slide_Z's tail moved next to `blockStrandHalfToWord`'s opening: CR's `cyclicShiftPBrickPSlide`
(the slide side of brick PB') as one cell. -/
def cyclicShiftMiddlePSide₄ (R R' S S' : B) :
    (assocInv (R ⊗ S') S R' ≫ ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) ≫ (assoc S R S' ⊗ₘ 𝟙 R')) ≫ assoc S (R ⊗ S') R') ≫ (((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ hexSTgt R S' R') ≫ (𝟙 S ⊗ₘ assoc R' R S')) ≫ braid S (R' ⊗ (R ⊗ S'))) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≅ (assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) ≫ (assoc S R S' ⊗ₘ 𝟙 R')) ≫ assoc S (R ⊗ S') R') (whiskerRightIso (cyclicShiftSlideZMid R R' S S') ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≪⊗≫
    whiskerRightIso (cyclicShiftPSideLeft R R' S S') (((assoc R S' R' ⊗ₘ 𝟙 S) ≫ (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≫ (assoc R' R S' ⊗ₘ 𝟙 S)) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) (whiskerRightIso (cyclicShiftPBrickPSlide R R' S S') (assoc (R' ⊗ R) S' S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- P2.5b: slide_Z's tail passes the left cells (one interchange, `whiskerIso_exchange_left_right`) and joins `blockStrandHalfToWord`'s opening
into CR's `cyclicShiftPBrickPSlide` (`pBrickPSlide_eq_tail`). -/
theorem middlePSide₃_eq₄ (R R' S S' : B) : cyclicShiftMiddlePSide₃ R R' S S' = cyclicShiftMiddlePSide₄ R R' S S' := by
  rw [middlePSide₃_regroup, whiskerIso_exchange_left_right]
  unfold cyclicShiftMiddlePSide₄
  rw [pBrickPSlide_eq_tail]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `M₁₀`: `M₉` with the P-side's tail next to `blockStrandHalfToWord` — CR's `cyclicShiftPBrickPSlide` is one cell of it. -/
def cyclicShiftMiddleM₁₀ (R R' S S' : B) : cyclicShiftOpenWord₀ R R' S S' ≅ cyclicShiftOpenWord₅ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R')
      (whiskerLeftIso (assoc S R' (R ⊗ S')) (whiskerRightIso (blockStrandNestedRest S R' R S').symm (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso ((blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S')) (cyclicShiftPPart R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftFPartKZ R R' S S') ((braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ≫ ((assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ≫ hexRTgt (R' ⊗ R) S' S ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S)) ≪⊗≫
    whiskerRightIso (cyclicShiftMiddlePSide₄ R R' S S') (blockBraidFront R' R S' S ≫ blockBraidHalfR R' R S' S ≫ blockBraidBack R' R S' S) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S) (whiskerLeftIso (blockBraidFront R' R S' S) (whiskerRightIso (blockBraidHalfRToWordR R' R S' S) (blockBraidBack R' R S' S))) ≪⊗≫
    Iso.refl _

/-- P2.5b: `cyclicShiftMiddleM₉ = cyclicShiftMiddleM₁₀` (`middlePSide₃_eq₄`). -/
theorem middleM_eq₁₀ (R R' S S' : B) : cyclicShiftMiddleM₉ R R' S S' = cyclicShiftMiddleM₁₀ R R' S S' := by
  unfold cyclicShiftMiddleM₉ cyclicShiftMiddleM₁₀
  rw [middlePSide₃_eq₄]

end BraidedMonoidalBicategory
end Cattrace
