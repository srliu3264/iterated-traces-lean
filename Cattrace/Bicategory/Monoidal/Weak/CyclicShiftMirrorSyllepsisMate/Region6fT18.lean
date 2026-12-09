import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT19
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fTPB

/-!
# Region 6f of the MIRROR mate identity, Θᵐ-half, Stage 2, part T18 — pair 4 (PB'Θᵐ) applied: `TailΘ₁₀`, `Xᵐ_Θ¹⁴`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CR's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT18` (md5 f6e16ce8; generator `gen_region6fT18_mirror.py`). BB's brick
`thetaPBpLHSMirror_eq_frame : cyclicShiftMirrorThetaPBpLHS = cyclicShiftMirrorThetaPBpFrame` (Region6fTPBᵐ) replaces pair 4's LHS in `Xᵐ_Θ`'s tail.

ASYMMETRY with CR's T18: his tail carries pair 4's LHS inside `cyclicShiftThetaTailLeft₂` (hence `cyclicShiftThetaTailLeft₂F`, `thetaTailLeft₂_eq_frame`); the
mirror's `cyclicShiftMirrorMiddleTailΘ₉` (Region6fT16ᵐ, the T15ᵐ engine's cell list) carries `cyclicShiftMirrorThetaPBpLHS` as ONE of its cells, so `TailΘ₁₀` is
its text with that cell replaced by the frame, and `middleThetaMirror_tail₁₀` is one `rw` — no `TailLeft₂F` in the mirror.

* `cyclicShiftMirrorMiddleTailΘ₁₀`, `middleThetaMirror_tail₁₀`; `cyclicShiftMirrorMiddleΘ₁₄ := cyclicShiftMirrorMiddleHeadΘ₁₀ ≪≫ cyclicShiftMirrorMiddleTailΘ₁₀`,
  `middleThetaMirror_eq₁₄`; `middleThetaMirror_eq_stage2' : cyclicShiftMirrorMiddleΘ = cyclicShiftMirrorMiddleΘ₁₄`.
With this, every cell of `Yᵐ_Θ` is a landed library cell or a frame: Stage 2 of the Θᵐ-half is complete (all six pairs). (Θᵐ-tail) of Region6fT19ᵐ is then read with
`TailΘ₁₀` in place of `TailΘ₉`: `middleThetaMirror_eq_canon_of_halves'`.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `TailΘ₁₀`: `TailΘ₉` after pair 4 (PB'Θᵐ) — `cyclicShiftMirrorThetaPBpLHS` replaced by BB's frame `cyclicShiftMirrorThetaPBpFrame`. -/
def cyclicShiftMirrorMiddleTailΘ₁₀ (R R' S S' : B) : cyclicShiftMirrorMid S S' R R' ≅ cyclicShiftMirrorOpenWord₅Θ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso ((braidNat (assoc R' S S') (𝟙 R)).symm) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso ((cyclicShiftMirrorKillThetaRRest₂ R R' S S').symm) (braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorKSThetaRFrame R R' S S') (braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorSlideVMid R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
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

/-- `cyclicShiftMirrorMiddleTailΘ₉ = cyclicShiftMirrorMiddleTailΘ₁₀` (`thetaPBpLHSMirror_eq_frame`). -/
theorem middleThetaMirror_tail₁₀ (R R' S S' : B) : cyclicShiftMirrorMiddleTailΘ₉ R R' S S' = cyclicShiftMirrorMiddleTailΘ₁₀ R R' S S' := by
  unfold cyclicShiftMirrorMiddleTailΘ₉ cyclicShiftMirrorMiddleTailΘ₁₀
  rw [thetaPBpLHSMirror_eq_frame]

/-- `Xᵐ_Θ¹⁴`: `Xᵐ_Θ¹³` after pair 4 — every cell a landed library cell or a frame. -/
def cyclicShiftMirrorMiddleΘ₁₄ (R R' S S' : B) : cyclicShiftMirrorOpenWord₀Θ R R' S S' ≅ cyclicShiftMirrorOpenWord₅Θ R R' S S' :=
  cyclicShiftMirrorMiddleHeadΘ₁₀ R R' S S' ≪≫ cyclicShiftMirrorMiddleTailΘ₁₀ R R' S S'

/-- `Xᵐ_Θ¹³ = Xᵐ_Θ¹⁴`. -/
theorem middleThetaMirror_eq₁₄ (R R' S S' : B) : cyclicShiftMirrorMiddleΘ₁₃ R R' S S' = cyclicShiftMirrorMiddleΘ₁₄ R R' S S' := by
  unfold cyclicShiftMirrorMiddleΘ₁₃ cyclicShiftMirrorMiddleΘ₁₄
  rw [middleThetaMirror_tail₁₀]

/-- Stage 2 of the Θᵐ-half complete: `Yᵐ_Θ = HeadΘ₁₀ ≪≫ TailΘ₁₀`. -/
theorem middleThetaMirror_eq_stage2' (R R' S S' : B) : cyclicShiftMirrorMiddleΘ R R' S S' = cyclicShiftMirrorMiddleΘ₁₄ R R' S S' := by
  rw [middleThetaMirror_eq_stage2, middleThetaMirror_eq₁₃, middleThetaMirror_eq₁₄]

/-- `middleThetaMirror_eq_canon_of_halves` with (Θᵐ-tail) read on `TailΘ₁₀`. -/
theorem middleThetaMirror_eq_canon_of_halves' (R R' S S' : B)
    (hH : cyclicShiftMirrorDressing₀ R R' S S' ≪≫ cyclicShiftMirrorMiddleHeadΘ₁₀ R R' S S' ≪≫ cyclicShiftMirrorThetaOmega R R' S S' =
      cyclicShiftMirrorReduce₀ R R' S S')
    (hT : (cyclicShiftMirrorThetaOmega R R' S S').symm ≪≫ cyclicShiftMirrorMiddleTailΘ₁₀ R R' S S' ≪≫ (cyclicShiftMirrorDressing₅ R R' S S').symm =
      (cyclicShiftMirrorReduce₅ R R' S S').symm) :
    cyclicShiftMirrorDressing₀ R R' S S' ≪≫ cyclicShiftMirrorMiddleΘ R R' S S' ≪≫ (cyclicShiftMirrorDressing₅ R R' S S').symm =
      cyclicShiftMirrorReduce₀ R R' S S' ≪≫ (cyclicShiftMirrorReduce₅ R R' S S').symm := by
  rw [middleThetaMirror_eq_stage2', ← hH, ← hT]
  unfold cyclicShiftMirrorMiddleΘ₁₄
  simp only [Iso.trans_assoc, Iso.self_symm_id_assoc]

end BraidedMonoidalBicategory
end Cattrace
