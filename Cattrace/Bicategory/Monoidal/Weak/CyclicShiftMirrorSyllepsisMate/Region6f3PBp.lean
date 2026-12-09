import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f3d2

/-!
# Region 6f₃ of the MIRROR mate identity, Stage 2, brick PB'ᵐ (Pᵐ-side, P2.5cᵐ) — the slide side replaced by the frame side in `Yᵐ_M`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CR's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3PBp` (md5 e435cbc2; generator `gen_region6f3PBp_mirror.py`). After Region6f3d₂ᵐ the Pᵐ-side of
`Yᵐ_M` has slide_Zᵐ's tail next to `strandBlockHalfToWord`'s opening as the ONE cell `cyclicShiftMirrorPBrickPSlide R R' S S'` (Region6f3PBpCoreᵐ), under
`(a•_{R'⊗S,S',R} ⊙ ((b_{R',S} ⊗ S') ⊗ R) ⊙ (a_{S,R',S'} ⊗ R) ⊙ a_{S,R'⊗S',R}) ◁ − ▷ a•_{S,S',R⊗R'}`. `pBrickPMirror_core` replaces it by the frame side
`cyclicShiftMirrorPBrickPFrame R R' S S'`: the two left-whiskered unit cancellations `whiskerLeftEquivCounit S η⁻¹_{R',S',R}`, `whiskerLeftEquivCounit S ε_{S',R,R'}`
on the outer frames. Nothing else in `Mᵐ₁₀` touches that cell, so the rewrite is one `rw`.

* `cyclicShiftMirrorMiddlePSide₅` — `cyclicShiftMirrorMiddlePSide₄` with `cyclicShiftMirrorPBrickPSlide` replaced by `cyclicShiftMirrorPBrickPFrame`; `middlePSideMirror₄_eq₅` (`pBrickPMirror_core`);
* `cyclicShiftMirrorMiddleM₁₁ : Word₀ᵐ ≅ Word₅ᵐ` — `Mᵐ₁₀` with `cyclicShiftMirrorMiddlePSide₅`; `middleMMirror_eq₁₁ : cyclicShiftMirrorMiddleM₁₀ = cyclicShiftMirrorMiddleM₁₁` — PROVED.

Dictionary of this module: CR's text letter for letter through the M-side atoms and the PB'ᵐ letters; `pBrickP_core ↦ pBrickPMirror_core`.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The Pᵐ-side cells after slide_Zᵐ's preparation with brick PB'ᵐ applied: `cyclicShiftMirrorMiddlePSide₄` with its `cyclicShiftMirrorPBrickPSlide` cell replaced by
the frame side `cyclicShiftMirrorPBrickPFrame` (the two left-whiskered unit cancellations on the outer frames). -/
def cyclicShiftMirrorMiddlePSide₅ (R R' S S' : B) :
    (assoc R' S (S' ⊗ R) ≫ ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) ≫ (𝟙 R' ⊗ₘ assocInv S' R S)) ≫ assocInv R' (S' ⊗ R) S) ≫ (((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ (hexRTgt R' S' R ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S)) ≫ braid ((S' ⊗ R) ⊗ R') S) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≅ (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R')) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) ≫ (𝟙 R' ⊗ₘ assocInv S' R S)) ≫ assocInv R' (S' ⊗ R) S) (whiskerRightIso (cyclicShiftMirrorSlideZMid R R' S S') ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorPSideLeft R R' S S') (((𝟙 S ⊗ₘ assocInv R' S' R) ≫ ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) ≫ (𝟙 S ⊗ₘ assocInv S' R R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorPBrickPFrame R R' S S') (assocInv S S' (R ⊗ R'))) ≪⊗≫
    Iso.refl _

/-- Brick PB'ᵐ in `Yᵐ_M`'s Pᵐ-side: `cyclicShiftMirrorMiddlePSide₄ = cyclicShiftMirrorMiddlePSide₅` (`pBrickPMirror_core`). -/
theorem middlePSideMirror₄_eq₅ (R R' S S' : B) : cyclicShiftMirrorMiddlePSide₄ R R' S S' = cyclicShiftMirrorMiddlePSide₅ R R' S S' := by
  unfold cyclicShiftMirrorMiddlePSide₄ cyclicShiftMirrorMiddlePSide₅
  rw [pBrickPMirror_core]

/-- `Mᵐ₁₁`: `Mᵐ₁₀` with brick PB'ᵐ applied on the Pᵐ-side — `cyclicShiftMirrorPBrickPFrame` in place of `cyclicShiftMirrorPBrickPSlide`. -/
def cyclicShiftMirrorMiddleM₁₁ (R R' S S' : B) : cyclicShiftMirrorOpenWord₀ R R' S S' ≅ cyclicShiftMirrorOpenWord₅ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R)
      (whiskerLeftIso (assocInv (S' ⊗ R) R' S) (whiskerRightIso (strandBlockNestedRest S' R R' S).symm (assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso ((blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S) (cyclicShiftMirrorPPart R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorFPartKZ R R' S S') ((braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≫ (blockBraidFront S S' R R' ≫ blockBraidHalfL S S' R R' ≫ blockBraidBack S S' R R')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorMiddlePSide₅ R R' S S') (blockBraidFront S S' R R' ≫ blockBraidHalfL S S' R R' ≫ blockBraidBack S S' R R') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R')) (whiskerLeftIso (blockBraidFront S S' R R') (whiskerRightIso (blockBraidHalfLToWordL S S' R R') (blockBraidBack S S' R R'))) ≪⊗≫
    Iso.refl _

/-- P2.5cᵐ: `cyclicShiftMirrorMiddleM₁₀ = cyclicShiftMirrorMiddleM₁₁` (`middlePSideMirror₄_eq₅`). -/
theorem middleMMirror_eq₁₁ (R R' S S' : B) : cyclicShiftMirrorMiddleM₁₀ R R' S S' = cyclicShiftMirrorMiddleM₁₁ R R' S S' := by
  unfold cyclicShiftMirrorMiddleM₁₀ cyclicShiftMirrorMiddleM₁₁
  rw [middlePSideMirror₄_eq₅]

end BraidedMonoidalBicategory
end Cattrace
