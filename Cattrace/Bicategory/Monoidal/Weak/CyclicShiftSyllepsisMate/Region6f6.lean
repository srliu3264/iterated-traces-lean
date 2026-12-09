import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3g2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4e
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5b
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5s6
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4f

/-!
# Region 6f₆: the M-half of (γ) — `middleM_eq_canon`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-12-02; DESIGN57.md §7.5.C, §7.6.P0; `REMAINING_20261202.md` §1,
§4e). The M middle between the fully opened words is the canonical reduction of `Word₀` to the minimal word followed by the inverse of that
of `Word₅`:

* `middleM₁₆_eq_head₁ : cyclicShiftMiddleM₁₆ = cyclicShiftBHead₁` — the HEAD block: `middleM₁₆_split` (Region6f₄a), (A) `lambdaR_eq_six`
  (SU3, Region6f₄e), (B0 + J1) `pPrime_six_eq_head₁` (Region6f₅b);
* `middleM_eq_canon : cyclicShiftMiddleM = cyclicShiftReduce₀ ≪≫ (cyclicShiftReduce₅).symm` — `middleM_eq_stage2'` (Region6f₃g₂), the HEAD
  block, block B1 `bPath₁_eq_path₃` (Region6f₅s₆) with `cyclicShiftBPath₁ = cyclicShiftBHead₁ ≪≫ cyclicShiftRedWord₅` (by definition),
  `bPath₃_eq_reduce₀` (Region6f₅a₀P3) and (C) `reduce₅_eq_red` (Region6f₄f).

No 2-cell computation here.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **The HEAD block.** `M₁₆` is the head of the path `P1`. -/
theorem middleM₁₆_eq_head₁ (R R' S S' : B) : cyclicShiftMiddleM₁₆ R R' S S' = cyclicShiftBHead₁ R R' S S' := by
  rw [middleM₁₆_split, lambdaR_eq_six, pPrime_six_eq_head₁]

/-- **The M-half of (γ)** (DESIGN57 §7.5.C): `X_M = Reduce₀ ≪≫ Reduce₅⁻¹`. -/
theorem middleM_eq_canon (R R' S S' : B) :
    cyclicShiftMiddleM R R' S S' = cyclicShiftReduce₀ R R' S S' ≪≫ (cyclicShiftReduce₅ R R' S S').symm := by
  have h := bPath₁_eq_path₃ R R' S S'
  rw [bPath₃_eq_reduce₀] at h
  unfold cyclicShiftBPath₁ at h
  rw [middleM_eq_stage2', middleM₁₆_eq_head₁, reduce₅_eq_red, ← h]
  simp only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

end BraidedMonoidalBicategory
end Cattrace
