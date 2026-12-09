import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5bt
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5bh

/-!
# Region 6f₅b: `cyclicShiftPPrimeNF ≪≫ cyclicShiftSixV3 = cyclicShiftBHead₁` — block B0 and the junction J1 assembled

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-12-02; `REMAINING_20261202.md` §4f). The last statements of the
HEAD block: from the cut of Region6f₅b₀ — the head `bkHead_eq_steps` (Region6f₅bh) and the tail `bkSixTail_eq_frame_steps` (Region6f₅bt) —
and RB2's `pPrime_eq_nf` (Region6f₅a). Iso algebra only. `middleM₁₆_eq_head₁` follows in Region6f₆ from `middleM₁₆_split`, `lambdaR_eq_six`
and `pPrime_six_eq_head₁`.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **B0 + J1.** The normal form of the `P'`-side followed by Six is the head of the path `P1`. -/
theorem pPrimeNF_six_eq_head₁ (R R' S S' : B) :
    cyclicShiftPPrimeNF R R' S S' ≪≫ cyclicShiftSixV3 R R' S S' = cyclicShiftBHead₁ R R' S S' := by
  have h := congrArg (· ≪≫ (cyclicShiftBHStep₈ R R' S S' ≪≫ cyclicShiftBHStep₉ R R' S S' ≪≫ cyclicShiftBHStep₁₀ R R' S S'))
    (bkHead_eq_steps R R' S S')
  simp only [Iso.trans_assoc] at h
  rw [sixV3_eq_head_tail, bkSixTail_eq_frame_steps]
  unfold cyclicShiftBHead₁
  exact h

/-- **The HEAD block's second half.** The `P'`-side of `M₁₆` (the first factor of `middleM₁₆_split`) followed by Six is `cyclicShiftBHead₁`. -/
theorem pPrime_six_eq_head₁ (R R' S S' : B) :
    (Iso.refl _ ≪⊗≫ cyclicShiftStage3F₀ R R' S S' ≪⊗≫ cyclicShiftStage3Y₁ R R' S S' ≪⊗≫ cyclicShiftStage3Y₂ R R' S S' ≪⊗≫
        cyclicShiftStage3GBF R R' S S' : cyclicShiftOpenWord₀ R R' S S' ≅ cyclicShiftV3 R R' S S') ≪≫ cyclicShiftSixV3 R R' S S' =
      cyclicShiftBHead₁ R R' S S' := by
  rw [pPrime_eq_nf, pPrimeNF_six_eq_head₁]

end BraidedMonoidalBicategory
end Cattrace
