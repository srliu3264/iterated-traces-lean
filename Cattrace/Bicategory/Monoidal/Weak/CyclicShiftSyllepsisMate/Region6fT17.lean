import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT16
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fTFB

/-!
# Region 6f, Θ-half, Stage 2 — brick FBΘ (pair 3, SU2) applied in `X_Θ`'s head

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; CS's DESIGN57.md §7.5.D''Θ, pair 3). SU2's brick
`thetaFPartK_eq_frame : cyclicShiftThetaFPartK = cyclicShiftThetaFPartFrame` (Region6fTFB) replaces pair 3's LHS — one cell of the left cells
`cyclicShiftThetaPSideLeft` (Region6fT9) of `X_Θ`'s head — by its frame side; nothing else in the head touches that cell, so the replacement is one `rw`
at each level.

* `cyclicShiftThetaPSideLeftF`, `thetaPSideLeft_eq_frame`; `cyclicShiftMiddleHeadΘ₁₀`, `middleΘ_head₁₀`;
* `cyclicShiftMiddleΘ₁₃ := cyclicShiftMiddleHeadΘ₁₀ ≪≫ cyclicShiftMiddleTailΘ₉`, `middleΘ_eq₁₃ : cyclicShiftMiddleΘ₁₂ = cyclicShiftMiddleΘ₁₃` — PROVED.

Pair 4 (PB'Θ, RB) follows the same way on `cyclicShiftThetaTailLeft₂` / `cyclicShiftMiddleTailΘ₉` when RB's brick lands. Mirror (BB): the same.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The left cells of `X_Θ`'s head (Region6fT9) with pair 3's LHS `cyclicShiftThetaFPartK` replaced by SU2's frame side `cyclicShiftThetaFPartFrame`
(Region6fTFBa): yΘ2's `(tensorLeftIso₃₃ R (hexR S' S R'))⁻¹` and `K_L`'s `tensorLeftIso₃₃ R (hexR S' S R')` are gone. -/
def cyclicShiftThetaPSideLeftF (R R' S S' : B) :
    (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S') ≫ ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≅ assoc R S' (S ⊗ R') ≫ ((𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) ≫ braid R ((S ⊗ R') ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S')) (blockStrandHexToHalfLeft S R' R S').symm ≪⊗≫
    whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') (whiskerRightIso (assocUnit S R' (R ⊗ S')).symm ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R)) ≪⊗≫
    whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') (whiskerRightIso (assocCounit (S ⊗ R') R S').symm ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaFPartFrame R R' S S') (assoc (S ⊗ R') R S' ≫ ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ ((𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) ≫ (𝟙 R ⊗ₘ assocInv S R' S'))) (cyclicShiftThetaLCoreL3 R R' S S') ≪⊗≫
    Iso.refl _

/-- Brick FBΘ (pair 3) is SU2's `thetaFPartK_eq_frame`: `cyclicShiftThetaPSideLeft = cyclicShiftThetaPSideLeftF`. -/
theorem thetaPSideLeft_eq_frame (R R' S S' : B) : cyclicShiftThetaPSideLeft R R' S S' = cyclicShiftThetaPSideLeftF R R' S S' := by
  unfold cyclicShiftThetaPSideLeft cyclicShiftThetaPSideLeftF
  rw [thetaFPartK_eq_frame]

/-- `X_Θ`'s head after brick FBΘ. -/
def cyclicShiftMiddleHeadΘ₁₀ (R R' S S' : B) :
    cyclicShiftOpenWord₀Θ R R' S S' ≅ cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R')
      (whiskerLeftIso (assoc S R' (R ⊗ S')) (whiskerRightIso (whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) (cyclicShiftPBrickPFrame S S' R R').symm) (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaPSideLeftF R R' S S') (((assoc S R' S' ⊗ₘ 𝟙 R) ≫ (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) ≫ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaLRest₆ R R' S S' ≪⊗≫ Iso.refl _

/-- `cyclicShiftMiddleHeadΘ₉ = cyclicShiftMiddleHeadΘ₁₀` (`thetaPSideLeft_eq_frame`). -/
theorem middleΘ_head₁₀ (R R' S S' : B) : cyclicShiftMiddleHeadΘ₉ R R' S S' = cyclicShiftMiddleHeadΘ₁₀ R R' S S' := by
  unfold cyclicShiftMiddleHeadΘ₉ cyclicShiftMiddleHeadΘ₁₀
  rw [thetaPSideLeft_eq_frame]

/-- `X_Θ¹³`: `X_Θ¹²` after pair 3 (FBΘ, SU2's brick) — `Y_Θ` after the Θ-side bricks 1, 2, 3, 5, 6; pair 4's LHS `cyclicShiftThetaPBpLHS` remains for RB's brick. -/
def cyclicShiftMiddleΘ₁₃ (R R' S S' : B) : cyclicShiftOpenWord₀Θ R R' S S' ≅ cyclicShiftOpenWord₅Θ R R' S S' :=
  cyclicShiftMiddleHeadΘ₁₀ R R' S S' ≪≫ cyclicShiftMiddleTailΘ₉ R R' S S'

/-- `X_Θ¹² = X_Θ¹³`. -/
theorem middleΘ_eq₁₃ (R R' S S' : B) : cyclicShiftMiddleΘ₁₂ R R' S S' = cyclicShiftMiddleΘ₁₃ R R' S S' := by
  unfold cyclicShiftMiddleΘ₁₂ cyclicShiftMiddleΘ₁₃
  rw [middleΘ_head₁₀]

end BraidedMonoidalBicategory
end Cattrace
