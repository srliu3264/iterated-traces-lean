import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5b0
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5btcb
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5btcg
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5btcv
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5btcw

/-!
# Region 6f₅bt: the tail of the cut — Six behind its first kill against Steps 8, 9, 10 (STATEMENT STUB; the cut of block B0 + J1)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (statement G1 hand CS, 2026-12-02; `REMAINING_20261202.md` §4f; the loan note
`BRIEF_6F5B_20261202.md` has the cells, the words and the engine patterns).

Cells. Left (the tail of `cyclicShiftSixV3`, fifteen named cells): `cyclicShiftA6Pre`, `cyclicShiftA4Post`, `cyclicShiftA5Pre` (frames),
`tensorLeftIso₆₆ R (breenFramedIsoMirror S' S R')`, the counit `whiskerLeftEquivCounit R (assocCounit R' S S')`, `cyclicShiftA6Mid`, the far move
`(braidInterchange R S' R' S).symm`, the kill `whiskerLeftEquivCounit (R' ⊗ R) (syllepsis S' S)`, `cyclicShiftA6Post`, `cyclicShiftA5Post`, and
the last five cells of `Λ_R` (a counit, a unit, `blockStrandHexToHalfLeft R S' S R'`, two counits). Right: `cyclicShiftBKFrame` (22 frame
cells), `cyclicShiftBHStep₈` (eight frame cells, then the same Yang–Baxter cell), `cyclicShiftBHStep₉` (five frame cells, the same far move),
`cyclicShiftBHStep₁₀` (`a` passes `S×S'`, the same kill, then the nineteen cells of `cyclicShiftBCTen`).

Proof in words. A pure frame junction: the three moves are the same cells on both sides, in the same order. The last fourteen cells of
`cyclicShiftBKFrame` are the inverses of the last fourteen cells of `cyclicShiftBCTen` and act on the letters behind `S×S'`, which Steps 8, 9
and the kill do not touch: exchange them to the end and cancel (fourteen inverse pairs). What is left compares the frames of
`S'×S · S'×R' · S×R' · R×R'` and of the kill on the two sides: on the right the frames of Steps 8, 9, 10 in the words of Region6f₅a₀H1 (cores
`cyclicShiftBCEight`, `cyclicShiftBCNine`, `cyclicShiftBCKill`, the first five cells of `cyclicShiftBCTen`), on the left SU3's net frames
(`cyclicShiftA6Pre … cyclicShiftA5Post`, Region6f₄c₃ … c₅) and the closing cells of `Λ_R`.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

theorem bkSixTail_eq_frame_steps (R R' S S' : B) :
    cyclicShiftSixTail R R' S S' =
      cyclicShiftBKFrame R R' S S' ≪≫ cyclicShiftBHStep₈ R R' S S' ≪≫ cyclicShiftBHStep₉ R R' S S' ≪≫ cyclicShiftBHStep₁₀ R R' S S' := by
  have hl := bkTail_sixTail_bridge R R' S S'
  have hr := bkTail_right_bridge R R' S S'
  rw [← bkTail_left_top R R' S S', bkTail_chain_eq R R' S S'] at hl
  exact hl.trans hr.symm

end BraidedMonoidalBicategory
end Cattrace
