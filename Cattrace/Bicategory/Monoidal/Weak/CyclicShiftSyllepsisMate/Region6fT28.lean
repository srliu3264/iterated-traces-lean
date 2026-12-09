import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT27p
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT21

/-!
# Region 6f, Θ-half, Stage 3, part 28 — the two halves of `Θ'` in canonical form

Part module of the lower kit (G1 hand CR, 2026-12-02), written for step 2 of the node `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak`
((u6); `lean/.sandbox/G1/direct_plans/U6/NODE_FRAGMENT.md` §1 step 2, §3). The 2-cell `Θ' = cyclicShiftBraid S S' R R'` of the lower kit is
`cyclicShiftBraidL S S' R R' ≪≫ (cyclicShiftBraidR S S' R R').symm` (two halves meeting at `cyclicShiftMid S S' R R'`). Each half alone is its
opening of the block crossings followed by the canonical reduction to the minimal word and the inverse of `Ω`:

* `cyclicShiftBraidL_eq_canon : cyclicShiftBraidL S S' R R' = O₀ ≪≫ Reduce₀ ≪≫ Ω⁻¹` — from (Θ-head) `thetaHead_eq_reduce₀` (Region6fT27p) ALONE;
* `cyclicShiftBraidR_eq_canon : cyclicShiftBraidR S S' R R' = O₅ ≪≫ Reduce₅ ≪≫ Ω⁻¹` — from (Θ-tail) `thetaTail_eq_reduce₅` (Region6fT21) ALONE.

The letters: the lower kit's openings, reductions and `Ω` at `(R, R', S, S')` for the cells `cyclicShiftBraidL/R` at `(S, S', R, R')`
(`cyclicShiftThetaOmega R R' S S' : cyclicShiftMid S S' R R' ≅ cyclicShiftMinWord R R' S S'`).

Iso algebra over the landed chain, no 2-cell computation: `thetaL_eq_strand`, `thetaR_eq_strand` (Region6d: the block syllepses at strand
level), `thetaLStrand_eq₁…₃`, `thetaRStrand_eq₁…₃` (Region6eT7–T12), `middleΘ_head₁…₁₀`, `middleΘ_tail₁…₁₀` (Region6fT2–T18: the two halves of
the Θ middle, each a statement about its half alone), `cyclicShiftOpen₀_dressing`, `cyclicShiftOpen₅_dressing` (Region5c). Nothing of the M half
enters.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The left half of `Θ₃` at strand level is the Θ-opening `O₀Θ` followed by the head `HeadΘ₁₀` of the Θ middle (`middleΘ_head₁…₁₀`). -/
theorem thetaLStrand₃_eq_open_head (R R' S S' : B) :
    cyclicShiftThetaLStrand₃ R R' S S' = cyclicShiftOpen₀Θ R R' S S' ≪≫ cyclicShiftMiddleHeadΘ₁₀ R R' S S' := by
  rw [← middleΘ_head₁₀, ← middleΘ_head₉, ← middleΘ_head₈, ← middleΘ_head₇, ← middleΘ_head₆, ← middleΘ_head₅, ← middleΘ_head₄,
    ← middleΘ_head₃, ← middleΘ_head₂, ← middleΘ_head₁, Iso.self_symm_id_assoc]

/-- The right half of `Θ₃` at strand level is the Θ-opening `O₅Θ` followed by the inverse of the tail `TailΘ₁₀` of the Θ middle
(`middleΘ_tail₁…₁₀`). -/
theorem thetaRStrand₃_eq_open_tail (R R' S S' : B) :
    cyclicShiftThetaRStrand₃ R R' S S' = cyclicShiftOpen₅Θ R R' S S' ≪≫ (cyclicShiftMiddleTailΘ₁₀ R R' S S').symm := by
  have hR : (cyclicShiftThetaRStrand₃ R R' S S').symm =
      cyclicShiftMiddleTailΘ₁₀ R R' S S' ≪≫ (cyclicShiftOpen₅Θ R R' S S').symm := by
    rw [← middleΘ_tail₁₀, ← middleΘ_tail₉, ← middleΘ_tail₈, ← middleΘ_tail₇, ← middleΘ_tail₆, ← middleΘ_tail₅, ← middleΘ_tail₄,
      ← middleΘ_tail₃, ← middleΘ_tail₂, ← middleΘ_tail₁]
    simp only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  have h := congrArg Iso.symm hR
  simpa only [Iso.symm_symm_eq, Iso.trans_symm] using h

/-- **The left half of `Θ'` in canonical form** ((u6), step 2): `cyclicShiftBraidL S S' R R'` is the opening `O₀` of the lower kit at
`(R, R', S, S')`, the canonical reduction `cyclicShiftReduce₀` of `Word₀` to the minimal word, and the inverse of `Ω`. From
`thetaHead_eq_reduce₀` alone. -/
theorem cyclicShiftBraidL_eq_canon (R R' S S' : B) :
    cyclicShiftBraidL S S' R R' =
      cyclicShiftOpen₀ R R' S S' ≪≫ cyclicShiftReduce₀ R R' S S' ≪≫ (cyclicShiftThetaOmega R R' S S').symm := by
  rw [thetaL_eq_strand, thetaLStrand_eq₁, thetaLStrand_eq₂, thetaLStrand_eq₃, thetaLStrand₃_eq_open_head, ← cyclicShiftOpen₀_dressing,
    ← thetaHead_eq_reduce₀]
  simp only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

/-- **The right half of `Θ'` in canonical form** ((u6), step 2): `cyclicShiftBraidR S S' R R'` is the opening `O₅` of the lower kit at
`(R, R', S, S')`, the canonical reduction `cyclicShiftReduce₅` of `Word₅` to the minimal word, and the inverse of `Ω`. From
`thetaTail_eq_reduce₅` alone. -/
theorem cyclicShiftBraidR_eq_canon (R R' S S' : B) :
    cyclicShiftBraidR S S' R R' =
      cyclicShiftOpen₅ R R' S S' ≪≫ cyclicShiftReduce₅ R R' S S' ≪≫ (cyclicShiftThetaOmega R R' S S').symm := by
  rw [thetaR_eq_strand, thetaRStrand_eq₁, thetaRStrand_eq₂, thetaRStrand_eq₃, thetaRStrand₃_eq_open_tail, ← cyclicShiftOpen₅_dressing,
    ← thetaTail_eq_reduce₅]
  simp only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

end BraidedMonoidalBicategory
end Cattrace
