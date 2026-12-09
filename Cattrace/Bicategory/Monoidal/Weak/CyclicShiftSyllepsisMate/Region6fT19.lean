import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT17
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f1b
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f1c

/-!
# Region 6f, Θ-half, Stage 3, part 0 — `Ω : Mid_Θ ≅ MinWord` and the reduction of `middleΘ_eq_canon` to the two halves

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; CS's DESIGN57.md §7.6.P0, the Θ-half). `cyclicShiftMid S S' R R'`
is the single block crossing `R × (S' ⊗ Q)` whose crossing sequence is the minimal word's (`R×S' · R×S · R×R'`): `Ω` opens it by `hexR R S' Q`, `hexR R S R'`
and frames. Since `Y_Θ = HeadΘ ≪≫ TailΘ` through `Mid_Θ`, the Θ-half goal (§7.5.C) splits into (Θ-head) `D₀ ≪≫ HeadΘ ≪≫ Ω = Reduce₀` and (Θ-tail)
`Ω⁻¹ ≪≫ TailΘ ≪≫ D₅⁻¹ = Reduce₅⁻¹` — two comparisons of reductions of the same words, no tetrahedron (§7.6.P0): the elementary model connects them by
KYB, FN, FN, KYB (+ free commutations) and KYB, FN respectively.

* `cyclicShiftThetaOmega : cyclicShiftMid S S' R R' ≅ cyclicShiftMinWord R R' S S'`;
* `middleΘ_eq_canon_of_halves` — the Iso algebra: (Θ-head) and (Θ-tail) imply `cyclicShiftDressing₀ ≪≫ cyclicShiftMiddleΘ ≪≫ (cyclicShiftDressing₅).symm =
  cyclicShiftReduce₀ ≪≫ (cyclicShiftReduce₅).symm` (the Θ-half of `cyclicShiftStrand_eq_of_middles`'s hypothesis) — PROVED (`middleΘ_eq_stage2`, `middleΘ_eq₁₃`).

The two halves are the Θ Stage 3 regions (next). Mirror (BB): the same at the mirrored letters.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `Ω`: the opening of the block crossing `R × (S' ⊗ Q)` of `cyclicShiftMid S S' R R'` into the minimal word `cyclicShiftMinWord` (`σ₁ σ₂ σ₃`: `R` passes
`S'`, `S`, `R'` in turn): the unit `a_{S',Q,R} ⊙ a•_{S',Q,R}` after the braid, `R_{R,S',Q}` (`hexR R S' Q`), the units `(S' ⊗ a•_{R,S,R'}) ⊙ (S' ⊗ a_{R,S,R'})`
and `(S' ⊗ a_{S,R',R}) ⊙ (S' ⊗ a•_{S,R',R})` around `S' ⊗ b_{R,Q}`, `S' ⊗ R_{R,S,R'}` (`tensorLeftIso₃₃ S' (hexR R S R')`), then the frame closes:
`pentRev S' S R' R` turns `(S' ⊗ a•_{S,R',R}) ⊙ a•_{S',Q,R} ⊙ (a•_{S',S,R'} ⊗ R)` into `a•_{S',S,W} ⊙ a•_{V,R',R}` and `ε_{V,R',R}` kills `a•_{V,R',R} ⊙ a_{V,R',R}`
(DESIGN57 §7.6.P0, the Θ-half; all cells landed). -/
def cyclicShiftThetaOmega (R R' S S' : B) : cyclicShiftMid S S' R R' ≅ cyclicShiftMinWord R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ braid R (S' ⊗ (S ⊗ R')))
      (whiskerRightIso (assocUnit S' (S ⊗ R') R) ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (hexR R S' (S ⊗ R')) (assocInv S' (S ⊗ R') R ≫ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R'))
      (whiskerRightIso (whiskerLeftEquivCounit S' (assocCounit R S R')).symm
        ((𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ assocInv S' (S ⊗ R') R ≫ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso ((((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R')) ≫ (𝟙 S' ⊗ₘ assocInv R S R')) ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')))
      (whiskerRightIso (whiskerLeftEquivCounit S' (assocUnit S R' R).symm).symm (assocInv S' (S ⊗ R') R ≫ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso (((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R')) ≫ (𝟙 S' ⊗ₘ assocInv R S R'))
      (whiskerRightIso (tensorLeftIso₃₃ S' (hexR R S R')) ((𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso ((((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R')) ≫ (𝟙 S' ⊗ₘ assocInv R S R')) ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) (whiskerRightIso (pentRev S' S R' R) (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (((((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R')) ≫ (𝟙 S' ⊗ₘ assocInv R S R')) ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) ≫ assocInv S' S (R' ⊗ R)) (assocCounit (S' ⊗ S) R' R) ≪⊗≫
    Iso.refl ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R))

/-- **The Θ-half goal reduced to two comparisons of reductions of the same word** (DESIGN57 §7.6.P0). With `Y_Θ = HeadΘ ≪≫ TailΘ`
(`cyclicShiftMiddleΘ₁₃ = cyclicShiftMiddleHeadΘ₁₀ ≪≫ cyclicShiftMiddleTailΘ₉`, Region6fT17), the Θ-half goal `middleΘ_eq_canon`
(§7.5.C: `D₀ ≪≫ X_Θ ≪≫ D₅⁻¹ = Reduce₀ ≪≫ Reduce₅⁻¹`) follows from
(Θ-head) `D₀ ≪≫ HeadΘ ≪≫ Ω = Reduce₀` (two reductions `Word₀ ≅ MinWord`) and
(Θ-tail) `Ω⁻¹ ≪≫ TailΘ ≪≫ D₅⁻¹ = Reduce₅⁻¹` (two expansions `MinWord ≅ Word₅`) by Iso algebra. (When RB's PB'Θ frame lands, `TailΘ₉` becomes
`TailΘ₁₀` in (Θ-tail) and `cyclicShiftMiddleΘ₁₄` replaces `₁₃`; the algebra is the same.) -/
theorem middleΘ_eq_canon_of_halves (R R' S S' : B)
    (hH : cyclicShiftDressing₀ R R' S S' ≪≫ cyclicShiftMiddleHeadΘ₁₀ R R' S S' ≪≫ cyclicShiftThetaOmega R R' S S' =
      cyclicShiftReduce₀ R R' S S')
    (hT : (cyclicShiftThetaOmega R R' S S').symm ≪≫ cyclicShiftMiddleTailΘ₉ R R' S S' ≪≫ (cyclicShiftDressing₅ R R' S S').symm =
      (cyclicShiftReduce₅ R R' S S').symm) :
    cyclicShiftDressing₀ R R' S S' ≪≫ cyclicShiftMiddleΘ R R' S S' ≪≫ (cyclicShiftDressing₅ R R' S S').symm =
      cyclicShiftReduce₀ R R' S S' ≪≫ (cyclicShiftReduce₅ R R' S S').symm := by
  rw [middleΘ_eq_stage2, middleΘ_eq₁₃, ← hH, ← hT]
  unfold cyclicShiftMiddleΘ₁₃
  simp only [Iso.trans_assoc, Iso.self_symm_id_assoc]

end BraidedMonoidalBicategory
end Cattrace
