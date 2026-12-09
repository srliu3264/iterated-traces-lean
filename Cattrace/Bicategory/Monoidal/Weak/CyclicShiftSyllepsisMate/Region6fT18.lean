import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT19
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fTPB

/-!
# Region 6f, Θ-half, Stage 2, part T18 — pair 4 (PB'Θ) applied: `TailΘ₁₀`, `X_Θ¹⁴`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; CS's DESIGN57.md §7.5.D''Θ pair 4). RB's brick
`thetaPBpLHS_eq_frame : cyclicShiftThetaPBpLHS = cyclicShiftThetaPBpFrame` (Region6fTPB; the frame: `R ⊗ ε_{S',S,R'}` on the first two letters, R2,
`(pentRevShift R R' S' S)⁻¹` under `R ⊗ hexSTgt S' S R'`, R5) replaces the LHS `cyclicShiftThetaPBpLHS` inside `cyclicShiftThetaTailLeft₂` (Region6fT15):
* `cyclicShiftThetaTailLeft₂F` — `cyclicShiftThetaTailLeft₂` with `cyclicShiftThetaPBpLHS ↦ cyclicShiftThetaPBpFrame`; `thetaTailLeft₂_eq_frame`;
* `cyclicShiftMiddleTailΘ₁₀` — `cyclicShiftMiddleTailΘ₉` with `cyclicShiftThetaTailLeft₂ ↦ cyclicShiftThetaTailLeft₂F`; `middleΘ_tail₁₀`;
* `cyclicShiftMiddleΘ₁₄ := cyclicShiftMiddleHeadΘ₁₀ ≪≫ cyclicShiftMiddleTailΘ₁₀`; `middleΘ_eq₁₄`; `middleΘ_eq_stage2'` — `cyclicShiftMiddleΘ = cyclicShiftMiddleΘ₁₄`.
With this, every cell of `Y_Θ` is a landed library cell or a frame: Stage 2 of the Θ-half is complete (all six pairs). (Θ-tail) of Region6fT19 is then read with
`TailΘ₁₀` in place of `TailΘ₉`: `middleΘ_eq_canon_of_halves'`.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `cyclicShiftThetaTailLeft₂` with pair 4's LHS replaced by RB's frame `cyclicShiftThetaPBpFrame`. -/
def cyclicShiftThetaTailLeft₂F (R R' S S' : B) : ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≫ (assocInv R R' (S' ⊗ S)) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (blockBraidFront R' R S' S) ≫ (assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ braid R (S' ⊗ S)) ≫ (assocInv R' (S' ⊗ S) R)) ≅ ((assoc R S' (S ⊗ R')) ≫ blockStrandWord R S' S R' ≫ (assoc (R' ⊗ R) S' S) ≫ (blockBraidFront R' R S' S) ≫ (assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ braid R (S' ⊗ S)) ≫ (assocInv R' (S' ⊗ S) R)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≫ (assocInv R R' (S' ⊗ S)) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)))
      (whiskerRightIso (assocCounit (R' ⊗ R) S' S).symm ((blockBraidFront R' R S' S) ≫ (assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ braid R (S' ⊗ S)) ≫ (assocInv R' (S' ⊗ S) R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaPBpFrame R R' S S') ((assoc (R' ⊗ R) S' S) ≫ (blockBraidFront R' R S' S) ≫ (assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ braid R (S' ⊗ S)) ≫ (assocInv R' (S' ⊗ S) R))) ≪⊗≫
    Iso.refl _

theorem thetaTailLeft₂_eq_frame (R R' S S' : B) : cyclicShiftThetaTailLeft₂ R R' S S' = cyclicShiftThetaTailLeft₂F R R' S S' := by
  unfold cyclicShiftThetaTailLeft₂ cyclicShiftThetaTailLeft₂F
  rw [thetaPBpLHS_eq_frame]

/-- `TailΘ₁₀`: `TailΘ₉` after pair 4 (PB'Θ). -/
def cyclicShiftMiddleTailΘ₁₀ (R R' S S' : B) : cyclicShiftMid S S' R R' ≅ cyclicShiftOpenWord₅Θ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (braidNat (𝟙 R) (assocInv S' S R')).symm (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (cyclicShiftKillThetaRRest₂ R R' S S').symm ((braid R ((S' ⊗ S) ⊗ R')) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) (whiskerRightIso (cyclicShiftKSThetaRFrame R R' S S') ((braid R ((S' ⊗ S) ⊗ R')) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≫ (𝟙 R ⊗ₘ assoc R' S' S))) (whiskerRightIso (cyclicShiftSlideVMid R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaTailLeft₁ R R' S S') (((assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≫ (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaTailLeft₂F R R' S S') (((assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≫ (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ blockStrandWord R S' S R' ≫ (assoc (R' ⊗ R) S' S) ≫ (blockBraidFront R' R S' S) ≫ (assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ braid R (S' ⊗ S))) (whiskerRightIso (cyclicShiftGBThetaFrame R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (((assoc R S' (S ⊗ R')) ≫ blockStrandWord R S' S R' ≫ (assoc (R' ⊗ R) S' S) ≫ (blockBraidFront R' R S' S) ≫ (assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ braid R (S' ⊗ S))) ≫ ((𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R))) (whiskerRightIso (assocUnit S' (S ⊗ R') R) ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ blockStrandWord R S' S R' ≫ (assoc (R' ⊗ R) S' S) ≫ (blockBraidFront R' R S' S) ≫ (assoc R' (R ⊗ S') S))
      (whiskerRightIso (tensorLeftIso₃₃ R' (hexR R S' S)) (assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assoc S' (S ⊗ R') R) ≫ (blockBraidBack R' R S' S))) ≪⊗≫
    Iso.refl _

theorem middleΘ_tail₁₀ (R R' S S' : B) : cyclicShiftMiddleTailΘ₉ R R' S S' = cyclicShiftMiddleTailΘ₁₀ R R' S S' := by
  unfold cyclicShiftMiddleTailΘ₉ cyclicShiftMiddleTailΘ₁₀
  rw [thetaTailLeft₂_eq_frame]

/-- `X_Θ¹⁴`: `X_Θ¹³` after pair 4 — every cell a landed library cell or a frame. -/
def cyclicShiftMiddleΘ₁₄ (R R' S S' : B) : cyclicShiftOpenWord₀Θ R R' S S' ≅ cyclicShiftOpenWord₅Θ R R' S S' :=
  cyclicShiftMiddleHeadΘ₁₀ R R' S S' ≪≫ cyclicShiftMiddleTailΘ₁₀ R R' S S'

theorem middleΘ_eq₁₄ (R R' S S' : B) : cyclicShiftMiddleΘ₁₃ R R' S S' = cyclicShiftMiddleΘ₁₄ R R' S S' := by
  unfold cyclicShiftMiddleΘ₁₃ cyclicShiftMiddleΘ₁₄
  rw [middleΘ_tail₁₀]

/-- Stage 2 of the Θ-half complete: `Y_Θ = HeadΘ₁₀ ≪≫ TailΘ₁₀`. -/
theorem middleΘ_eq_stage2' (R R' S S' : B) : cyclicShiftMiddleΘ R R' S S' = cyclicShiftMiddleΘ₁₄ R R' S S' := by
  rw [middleΘ_eq_stage2, middleΘ_eq₁₃, middleΘ_eq₁₄]

/-- `middleΘ_eq_canon_of_halves` with (Θ-tail) read on `TailΘ₁₀`. -/
theorem middleΘ_eq_canon_of_halves' (R R' S S' : B)
    (hH : cyclicShiftDressing₀ R R' S S' ≪≫ cyclicShiftMiddleHeadΘ₁₀ R R' S S' ≪≫ cyclicShiftThetaOmega R R' S S' =
      cyclicShiftReduce₀ R R' S S')
    (hT : (cyclicShiftThetaOmega R R' S S').symm ≪≫ cyclicShiftMiddleTailΘ₁₀ R R' S S' ≪≫ (cyclicShiftDressing₅ R R' S S').symm =
      (cyclicShiftReduce₅ R R' S S').symm) :
    cyclicShiftDressing₀ R R' S S' ≪≫ cyclicShiftMiddleΘ R R' S S' ≪≫ (cyclicShiftDressing₅ R R' S S').symm =
      cyclicShiftReduce₀ R R' S S' ≪≫ (cyclicShiftReduce₅ R R' S S').symm := by
  rw [middleΘ_eq_stage2', ← hH, ← hT]
  unfold cyclicShiftMiddleΘ₁₄
  simp only [Iso.trans_assoc, Iso.self_symm_id_assoc]

end BraidedMonoidalBicategory
end Cattrace
