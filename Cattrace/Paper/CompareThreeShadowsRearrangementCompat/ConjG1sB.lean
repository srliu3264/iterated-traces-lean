import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sBSteps5
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenF
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenStart
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sBLadder

/-!
# The conjugation of `g1sB d M N P (pentLZ0 d)` into the opened encoding: the same program on the opened words (`B^{Z₀'}` opened → `N(Π'^{Z₀'})`)

`g1sB d M N P (pentLZ0 d)` MOVES the slot: its slot-passive moves become the moves of the content's four events `b`, `E_x`, `E*_8`, `b'` (Σ and casts), and where the content acts as one factor (crossing a crossing of its pair, the conjugations, the fused sink's slides), G4's re-nest route (`slotSinkSrc` backwards and `slotConj` (the four events as the slot `Z₀'`), the engine's `slotConj`, `slotAcrossCrossW`, `slotConjCancel`, `slotBoxSinkFuse` and the fused sink's slides, then `slotConj` and `slotSinkSrc` forwards; at the end the bare re-association); the
72 engine moves on the opened start word (`rcLW0BslotText`) give an iso `rcL_g1sBOp` between the opened start word and the opened normal form. The conjugation
`rcL_conjG1sB` then says that the landed route, followed by the opening of the normal form, is the opening of the start word followed by the
opened route — step by step `whisker_exchange` and the naturality of the associators (every factor but the moves is a cast under the
quasistrict fields).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedVariables false

noncomputable section

/-- **The conjugation of `g1sB d M N P (pentLZ0 d)`** (one named sorry, AGENTS.md §5). SOURCE: WIDENING_REQUEST.md §5.2; PIECES.md (G4's re-nest ruling, 2026-10-30). CLAIM: `g1sB d M N P (pentLZ0 d) ≪≫ rcL_openBSlot d M N P = rcL_open0BSlot d M N P ≪≫ rcL_g1sBOp d M N P`. PROOF: step by step along the 72 steps of the opened route against the steps of the landed route. The slot-passive steps (jumps, merges, slides, sink/source/box swaps away from the content) are the same cells on both sides, `whisker_exchange` moving the opening through them as in `rcL_conjG1sA`. Each slot move of the landed route (the content past the top source `C_1`: `slotTopInsert`; past boxes, crossings with the pair in `P`, and the sinks `E_x`, `E_d`: `slotPast`) equals the composite of the two content events' moves (`(srcEmptyPast C1 C5).symm` lifted, `srcTopPast`; the generic `srcBottomPast`/`sinkBottomPast` pairs; the transports) up to casts — the landed statements `slotTopInsert_sinkSrc`, `slotTopSinkPast_sinkSrc` and the `slotPast` splitting (NecklaceSlotMoveSinkSrc, NecklaceSlotMoveFour, NecklaceSlotOpen: `nestComp`), i.e. slot move = casts ≫ Σ ≫ casts. The steps where the content acts as one factor are literally the same cells on both sides, conjugated by the re-nest casts (`slotSinkSrc` backwards and `slotConj` (the four events as the slot `Z₀'`), the engine's `slotConj`, `slotAcrossCrossW`, `slotConjCancel`, `slotBoxSinkFuse` and the fused sink's slides, then `slotConj` and `slotSinkSrc` forwards; at the end the bare re-association). Under the quasistrict fields a cast-only identity: Route E instance (erase + Σ-sort) of the conjugation leaf. -/
theorem rcL_conjG1sB (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1sB d M N P (pentLZ0 d) ≪≫ rcL_openBSlot d M N P = rcL_open0BSlot d M N P ≪≫ rcL_g1sBOp d M N P := by
  rw [rcL_conjG1sB_h0, rcL_conjG1sB_hN]
  exact rcL_conjG1sB_ladder d M N P

end

end TwoDualizableData

end Cattrace
