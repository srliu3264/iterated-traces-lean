import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT16
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fTFB

/-!
# Region 6f of the MIRROR mate identity, Θᵐ-half, Stage 2 — brick FBΘᵐ (pair 3) applied in `Xᵐ_Θ`'s head

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CR's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT17` (md5 5c61401b; generator `gen_region6fT17_mirror.py`). BB's brick
`thetaFPartKMirror_eq_frame : cyclicShiftMirrorThetaFPartK = cyclicShiftMirrorThetaFPartFrame` (Region6fTFBᵐ) replaces pair 3's LHS — one cell of the left cells
`cyclicShiftMirrorThetaPSideLeft` (Region6fT9ᵐ) of `Xᵐ_Θ`'s head — by its frame side; nothing else in the head touches that cell, so the replacement is one `rw` at
each level.

* `cyclicShiftMirrorThetaPSideLeftF`, `thetaPSideLeftMirror_eq_frame`; `cyclicShiftMirrorMiddleHeadΘ₁₀`, `middleThetaMirror_head₁₀`;
* `cyclicShiftMirrorMiddleΘ₁₃ := cyclicShiftMirrorMiddleHeadΘ₁₀ ≪≫ cyclicShiftMirrorMiddleTailΘ₉`, `middleThetaMirror_eq₁₃ : cyclicShiftMirrorMiddleΘ₁₂ = cyclicShiftMirrorMiddleΘ₁₃` — PROVED.

Pair 4 (PB'Θᵐ) follows the same way on `cyclicShiftMirrorMiddleTailΘ₉` when the brick lands.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The left cells of `Xᵐ_Θ`'s head (Region6fT9ᵐ) with pair 3's LHS `cyclicShiftMirrorThetaFPartK` replaced by its frame side `cyclicShiftMirrorThetaFPartFrame`
(Region6fTFBaᵐ): yΘ2ᵐ's `(tensorRightIso₃₃ (hexS R' S S') R)⁻¹` and `K_Lᵐ`'s `tensorRightIso₃₃ (hexS R' S S') R` are gone. -/
def cyclicShiftMirrorThetaPSideLeftF (R R' S S' : B) :
    (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S ≫ (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≅ assocInv (R' ⊗ S) S' R ≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) ≫ braid (S' ⊗ (R' ⊗ S)) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S) (strandBlockHexToHalfLeft S' R R' S).symm ≪⊗≫
    whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) (whiskerRightIso (assocCounit (S' ⊗ R) R' S) ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S))) ≪⊗≫
    whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) (whiskerRightIso (assocUnit S' R (R' ⊗ S)) ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaFPartFrame R R' S S') (assocInv S' R (R' ⊗ S) ≫ ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ≫ (assoc S' R' S ⊗ₘ 𝟙 R))) (cyclicShiftMirrorThetaLCoreL3 R R' S S') ≪⊗≫
    Iso.refl _

/-- Brick FBΘᵐ (pair 3) is BB's `thetaFPartKMirror_eq_frame`: `cyclicShiftMirrorThetaPSideLeft = cyclicShiftMirrorThetaPSideLeftF`. -/
theorem thetaPSideLeftMirror_eq_frame (R R' S S' : B) : cyclicShiftMirrorThetaPSideLeft R R' S S' = cyclicShiftMirrorThetaPSideLeftF R R' S S' := by
  unfold cyclicShiftMirrorThetaPSideLeft cyclicShiftMirrorThetaPSideLeftF
  rw [thetaFPartKMirror_eq_frame]

/-- `Xᵐ_Θ`'s head after brick FBΘᵐ. -/
def cyclicShiftMirrorMiddleHeadΘ₁₀ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀Θ R R' S S' ≅ cyclicShiftMirrorMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R)
      (whiskerLeftIso (assocInv (S' ⊗ R) R' S) (whiskerRightIso (whiskerLeftIso (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) (cyclicShiftMirrorPBrickPFrame S S' R R').symm) (assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaPSideLeftF R R' S S') (((𝟙 R ⊗ₘ assocInv S' R' S) ≫ ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ≫ (𝟙 R ⊗ₘ assocInv R' S S')) ≫ ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaLRest₆ R R' S S' ≪⊗≫ Iso.refl _

/-- `cyclicShiftMirrorMiddleHeadΘ₉ = cyclicShiftMirrorMiddleHeadΘ₁₀` (`thetaPSideLeftMirror_eq_frame`). -/
theorem middleThetaMirror_head₁₀ (R R' S S' : B) : cyclicShiftMirrorMiddleHeadΘ₉ R R' S S' = cyclicShiftMirrorMiddleHeadΘ₁₀ R R' S S' := by
  unfold cyclicShiftMirrorMiddleHeadΘ₉ cyclicShiftMirrorMiddleHeadΘ₁₀
  rw [thetaPSideLeftMirror_eq_frame]

/-- `Xᵐ_Θ¹³`: `Xᵐ_Θ¹²` after pair 3 (FBΘᵐ) — `Yᵐ_Θ` after the Θᵐ-side bricks 1, 2, 3, 5, 6; pair 4's LHS `cyclicShiftMirrorThetaPBpLHS` remains for the brick PB'Θᵐ. -/
def cyclicShiftMirrorMiddleΘ₁₃ (R R' S S' : B) : cyclicShiftMirrorOpenWord₀Θ R R' S S' ≅ cyclicShiftMirrorOpenWord₅Θ R R' S S' :=
  cyclicShiftMirrorMiddleHeadΘ₁₀ R R' S S' ≪≫ cyclicShiftMirrorMiddleTailΘ₉ R R' S S'

/-- `Xᵐ_Θ¹² = Xᵐ_Θ¹³`. -/
theorem middleThetaMirror_eq₁₃ (R R' S S' : B) : cyclicShiftMirrorMiddleΘ₁₂ R R' S S' = cyclicShiftMirrorMiddleΘ₁₃ R R' S S' := by
  unfold cyclicShiftMirrorMiddleΘ₁₂ cyclicShiftMirrorMiddleΘ₁₃
  rw [middleThetaMirror_head₁₀]

end BraidedMonoidalBicategory
end Cattrace
