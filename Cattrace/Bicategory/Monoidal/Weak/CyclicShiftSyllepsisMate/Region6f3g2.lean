import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3h
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3GB

/-!
# Region 6f₃g₂: the M-half after all four bricks — `M₁₆`, Stage 2's final end form, and its inventory

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-11-18; DESIGN57.md §7.5.D'''', §7.6). RB's brick GB
(`gbLHS_eq_frame : cyclicShiftGBLHS = cyclicShiftGBFrame`, Region6f3GB) is rewritten into `cyclicShiftMiddleM₁₅` (Region6f3g), where `cyclicShiftGBLHS` occurs
once. With FB (SU2), PB (RB), PB' (CR) and GB (RB) applied, `M₁₆` is Stage 2's end form: no hexagon of a second-stage re-closing is left; its strand-level
cells are the blocks `Y₁`–`Y₄` of Region6f3h, its frame cells the four bricks' frames and B1/B2's cells.

* `cyclicShiftMiddleM₁₆ : Word₀ ≅ Word₅`, `middleM_eq₁₆` (one `rw`), `middleM_eq_stage2' : cyclicShiftMiddleM = cyclicShiftMiddleM₁₆`;
* `cyclicShiftStage3GBF` (the GB block with the frame), `middleM₁₆_blocks` (the inventory of `M₁₆`; one `rw` on `middleM₁₅_blocks`).

Mirror (BB) / Θ-half (CR): the same rewrite with their GB bricks.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `M₁₆`: `M₁₅` with brick GB applied (`cyclicShiftGBFrame`, RB) — Stage 2's end form of the M-half. -/
def cyclicShiftMiddleM₁₆ (R R' S S' : B) : cyclicShiftOpenWord₀ R R' S S' ≅ cyclicShiftOpenWord₅ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R')
      (whiskerLeftIso (assoc S R' (R ⊗ S')) (whiskerRightIso (cyclicShiftPBFrame R R' S S') (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso (((blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S'))) (cyclicShiftPPart₄ R R' S S') ≪⊗≫
    whiskerLeftIso (((blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S')) ≫ braid S (R' ⊗ (R ⊗ S'))) (cyclicShiftGBFrame R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMiddleFP₂ R R' S S') (blockBraidFront R' R S' S ≫ blockBraidWordR R' R S' S ≫ blockBraidBack R' R S' S) ≪⊗≫
    Iso.refl _

/-- Brick GB applied: `cyclicShiftMiddleM₁₅ = cyclicShiftMiddleM₁₆` (`gbLHS_eq_frame`). -/
theorem middleM_eq₁₆ (R R' S S' : B) : cyclicShiftMiddleM₁₅ R R' S S' = cyclicShiftMiddleM₁₆ R R' S S' := by
  unfold cyclicShiftMiddleM₁₅ cyclicShiftMiddleM₁₆
  rw [gbLHS_eq_frame]

/-- Stage 2's end: `X_M = M₁₆`. -/
theorem middleM_eq_stage2' (R R' S S' : B) : cyclicShiftMiddleM R R' S S' = cyclicShiftMiddleM₁₆ R R' S S' := by
  rw [middleM_eq_stage2, middleM_eq₁₆]

/-- The GB block with RB's frame in place of the LHS: frame-only on `R×S' · R'×S' · R×S · R'×S`. -/
def cyclicShiftStage3GBF (R R' S S' : B) :=
  whiskerLeftIso ((blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S') ≫ braid S (R' ⊗ (R ⊗ S'))) (cyclicShiftGBFrame R R' S S')

/-- The inventory of `M₁₆`: the eight blocks with `cyclicShiftStage3GBF` in place of `cyclicShiftStage3GB`. -/
theorem middleM₁₆_blocks (R R' S S' : B) :
    cyclicShiftMiddleM₁₆ R R' S S' =
      Iso.refl _ ≪⊗≫ cyclicShiftStage3F₀ R R' S S' ≪⊗≫ cyclicShiftStage3Y₁ R R' S S' ≪⊗≫ cyclicShiftStage3Y₂ R R' S S' ≪⊗≫
        cyclicShiftStage3GBF R R' S S' ≪⊗≫ cyclicShiftStage3Ff R R' S S' ≪⊗≫ cyclicShiftStage3Y₃ R R' S S' ≪⊗≫ cyclicShiftStage3Y₄ R R' S S' ≪⊗≫
        cyclicShiftStage3F₅ R R' S S' ≪⊗≫ Iso.refl _ := by
  rw [← middleM_eq₁₆, middleM₁₅_blocks]
  unfold cyclicShiftStage3GB cyclicShiftStage3GBF
  rw [gbLHS_eq_frame]

end BraidedMonoidalBicategory
end Cattrace
