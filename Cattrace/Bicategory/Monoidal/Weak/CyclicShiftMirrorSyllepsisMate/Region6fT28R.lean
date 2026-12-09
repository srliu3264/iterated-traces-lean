import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT21

/-!
# Region 6f (mirror), Θᵐ-half, Stage 3, part 28 (R) — the right half of `Θ'ᵐ` in canonical form

Part module of the mirror kit (G1 hand BB2, 2026-12-02): the right half of the mirror of CR's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT28` (md5 ed78268a), written for step 2 of the node
`lem_cyclic_shift_mirror_braid_eq_lower_braided_weak` ((u6); `lean/.sandbox/G1/direct_plans/U6/NODE_FRAGMENT.md` §1 step 2, §3). The 2-cell
`Θ'ᵐ = cyclicShiftMirrorBraid R R' S S'` of the mirror kit is `cyclicShiftMirrorBraidL R R' S S' ≪≫ (cyclicShiftMirrorBraidR R R' S S').symm` (two halves
meeting at `cyclicShiftMirrorMid R R' S S'`). Each half alone is its opening of the block crossings followed by the canonical reduction to the
mirror's minimal word and the inverse of `Ωᵐ`; this module has the right half, the left half is in Region6fT28L (it rests on the Θᵐ-head):

* `cyclicShiftMirrorBraidR_eq_canon : cyclicShiftMirrorBraidR R R' S S' = Oᵐ₅ ≪≫ Reduceᵐ₅ ≪≫ Ωᵐ⁻¹` — from (Θᵐ-tail) `thetaTailMirror_eq_reduce₅`
  (Region6fT21ᵐ) ALONE.

The letters are those of the node (u6): the cell `cyclicShiftMirrorBraidR` at `(R, R', S, S')`, the mirror kit's opening, reduction and `Ωᵐ` at
`(S, S', R, R')` (`cyclicShiftMirrorThetaOmega S S' R R' : cyclicShiftMirrorMid R R' S S' ≅ cyclicShiftMirrorMinWord S S' R R'`); the auxiliary
statement is in the kit's own letters, as the chain it collects.

Iso algebra over the landed mirror chain, no 2-cell computation: `thetaRMirror_eq_strand` (Region6dᵐ), `thetaRMirrorStrand_eq₁…₃`
(Region6eT7ᵐ–T12ᵐ), `middleThetaMirror_tail₁…₄`, `middleThetaMirror_tail₄_eq₈`, `middleThetaMirror_tail₉`, `middleThetaMirror_tail₁₀`
(Region6fT2ᵐ–T18ᵐ; the mirror's GBΘᵐ engine goes from `TailΘ₄` to `TailΘ₈` in one step), `cyclicShiftMirrorOpen₅_dressing` (Region5cᵐ). Nothing of
the Mᵐ half enters.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The right half of `Θᵐ₃` at strand level is the Θᵐ-opening `Oᵐ₅Θ` followed by the inverse of the tail `TailΘᵐ₁₀` of the Θᵐ middle
(`middleThetaMirror_tail₁…₁₀`). The mirror of `thetaRStrand₃_eq_open_tail`. -/
theorem thetaRMirrorStrand₃_eq_open_tail (R R' S S' : B) :
    cyclicShiftMirrorThetaRStrand₃ R R' S S' = cyclicShiftMirrorOpen₅Θ R R' S S' ≪≫ (cyclicShiftMirrorMiddleTailΘ₁₀ R R' S S').symm := by
  have hR : (cyclicShiftMirrorThetaRStrand₃ R R' S S').symm =
      cyclicShiftMirrorMiddleTailΘ₁₀ R R' S S' ≪≫ (cyclicShiftMirrorOpen₅Θ R R' S S').symm := by
    rw [← middleThetaMirror_tail₁₀, ← middleThetaMirror_tail₉, ← middleThetaMirror_tail₄_eq₈, ← middleThetaMirror_tail₄, ← middleThetaMirror_tail₃,
      ← middleThetaMirror_tail₂, ← middleThetaMirror_tail₁]
    simp only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  have h := congrArg Iso.symm hR
  simpa only [Iso.symm_symm_eq, Iso.trans_symm] using h

/-- **The right half of `Θ'ᵐ` in canonical form** ((u6), step 2): `cyclicShiftMirrorBraidR R R' S S'` is the opening `Oᵐ₅` of the mirror kit at
`(S, S', R, R')`, the canonical reduction `cyclicShiftMirrorReduce₅` of `Word₅ᵐ` to the mirror's minimal word, and the inverse of `Ωᵐ`. From
`thetaTailMirror_eq_reduce₅` alone. The mirror of `cyclicShiftBraidR_eq_canon`. -/
theorem cyclicShiftMirrorBraidR_eq_canon (R R' S S' : B) :
    cyclicShiftMirrorBraidR R R' S S' =
      cyclicShiftMirrorOpen₅ S S' R R' ≪≫ cyclicShiftMirrorReduce₅ S S' R R' ≪≫ (cyclicShiftMirrorThetaOmega S S' R R').symm := by
  rw [thetaRMirror_eq_strand, thetaRMirrorStrand_eq₁, thetaRMirrorStrand_eq₂, thetaRMirrorStrand_eq₃, thetaRMirrorStrand₃_eq_open_tail,
    ← cyclicShiftMirrorOpen₅_dressing, ← thetaTailMirror_eq_reduce₅]
  simp only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

end BraidedMonoidalBicategory
end Cattrace
