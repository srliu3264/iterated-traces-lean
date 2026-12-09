import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT26

/-!
# Region 6f (mirror), Θᵐ-half, Stage 3, part 28 (L) — the left half of `Θ'ᵐ` in canonical form

Part module of the mirror kit (G1 hand BB2, 2026-12-02): the left half of the mirror of CR's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT28` (md5 ed78268a), written for step 2 of the node
`lem_cyclic_shift_mirror_braid_eq_lower_braided_weak` ((u6); `lean/.sandbox/G1/direct_plans/U6/NODE_FRAGMENT.md` §1 step 2, §3). The 2-cell
`Θ'ᵐ = cyclicShiftMirrorBraid R R' S S'` of the mirror kit is `cyclicShiftMirrorBraidL R R' S S' ≪≫ (cyclicShiftMirrorBraidR R R' S S').symm` (two halves
meeting at `cyclicShiftMirrorMid R R' S S'`). Each half alone is its opening of the block crossings followed by the canonical reduction to the
mirror's minimal word and the inverse of `Ωᵐ`; this module has the left half, the right half is in Region6fT28R (it rests on the Θᵐ-tail):

* `cyclicShiftMirrorBraidL_eq_canon : cyclicShiftMirrorBraidL R R' S S' = Oᵐ₀ ≪≫ Reduceᵐ₀ ≪≫ Ωᵐ⁻¹` — from (Θᵐ-head) `thetaHeadMirror_eq_reduce₀`
  (Region6fT26ᵐ) ALONE.

The letters are those of the node (u6): the cell `cyclicShiftMirrorBraidL` at `(R, R', S, S')`, the mirror kit's opening, reduction and `Ωᵐ` at
`(S, S', R, R')` (`cyclicShiftMirrorThetaOmega S S' R R' : cyclicShiftMirrorMid R R' S S' ≅ cyclicShiftMirrorMinWord S S' R R'`); the auxiliary
statement is in the kit's own letters, as the chain it collects.

Iso algebra over the landed mirror chain, no 2-cell computation: `thetaLMirror_eq_strand` (Region6dᵐ), `thetaLMirrorStrand_eq₁…₃`
(Region6eT7ᵐ–T12ᵐ), `middleThetaMirror_head₁…₁₀` (Region6fT2ᵐ–T18ᵐ), `cyclicShiftMirrorOpen₀_dressing` (Region5cᵐ). Nothing of the Mᵐ half enters.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The left half of `Θᵐ₃` at strand level is the Θᵐ-opening `Oᵐ₀Θ` followed by the head `HeadΘᵐ₁₀` of the Θᵐ middle
(`middleThetaMirror_head₁…₁₀`). The mirror of `thetaLStrand₃_eq_open_head`. -/
theorem thetaLMirrorStrand₃_eq_open_head (R R' S S' : B) :
    cyclicShiftMirrorThetaLStrand₃ R R' S S' = cyclicShiftMirrorOpen₀Θ R R' S S' ≪≫ cyclicShiftMirrorMiddleHeadΘ₁₀ R R' S S' := by
  rw [← middleThetaMirror_head₁₀, ← middleThetaMirror_head₉, ← middleThetaMirror_head₈, ← middleThetaMirror_head₇, ← middleThetaMirror_head₆,
    ← middleThetaMirror_head₅, ← middleThetaMirror_head₄, ← middleThetaMirror_head₃, ← middleThetaMirror_head₂, ← middleThetaMirror_head₁,
    Iso.self_symm_id_assoc]

/-- **The left half of `Θ'ᵐ` in canonical form** ((u6), step 2): `cyclicShiftMirrorBraidL R R' S S'` is the opening `Oᵐ₀` of the mirror kit at
`(S, S', R, R')`, the canonical reduction `cyclicShiftMirrorReduce₀` of `Word₀ᵐ` to the mirror's minimal word, and the inverse of `Ωᵐ`. From
`thetaHeadMirror_eq_reduce₀` alone. The mirror of `cyclicShiftBraidL_eq_canon`. -/
theorem cyclicShiftMirrorBraidL_eq_canon (R R' S S' : B) :
    cyclicShiftMirrorBraidL R R' S S' =
      cyclicShiftMirrorOpen₀ S S' R R' ≪≫ cyclicShiftMirrorReduce₀ S S' R R' ≪≫ (cyclicShiftMirrorThetaOmega S S' R R').symm := by
  rw [thetaLMirror_eq_strand, thetaLMirrorStrand_eq₁, thetaLMirrorStrand_eq₂, thetaLMirrorStrand_eq₃, thetaLMirrorStrand₃_eq_open_head,
    ← cyclicShiftMirrorOpen₀_dressing, ← thetaHeadMirror_eq_reduce₀]
  simp only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

end BraidedMonoidalBicategory
end Cattrace
