import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rBSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.OpenF
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.RhoBOpen
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rBLadder

/-!
# The conjugation of `g1rB d M N P (pentRZ0 d)` into the opened encoding: the same program on the opened words (`B'^{Z₀'}` opened → `N'B^{slot}(Z₀')` opened)

The engine program of `g1rB d M N P (pentRZ0 d)` replayed on the opened start word gives an iso `rcR_g1rBOp` between the opened start word and the opened normal
form (`31` steps; the Steps module). The closed route carries `C*_7` past the F-form slot once (`slotPast`, a slot-touching step); opened, `C*_7` passes the content's four events `b, E_6, E*_y, b'` one by one, its pair below theirs (generic swaps), so the opened route has three more steps than the closed one and one re-nesting. The conjugation `rcR_conjG1rB` says that the landed route, followed by the opening of the normal form, is
the opening of the start word followed by the opened route: step by step `whisker_exchange` and the naturality of the associators for the
steps that do not touch the slot (the slot's events enter only through the `_` suffix of the window splice), and the slot-move-kind lemmas of
`NecklaceSlotMoveSinkSrc/*`, `NecklaceSlotMoveFour/*` (or casts under the quasistrict fields) for the steps that do. G3, right residue
worker, 2026-10-30; one `sorry`; prefix `rcR_`.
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

/-- **The conjugation of `g1rB d M N P (pentRZ0 d)`** (one named sorry, AGENTS.md §5). SOURCE: WIDENING_REQUEST.md §5.2; PIECES.md. CLAIM: `g1rB d M N P (pentRZ0 d) ≪≫ rcR_openBSlot d M N P = rcR_openB0 d M N P ≪≫ rcR_g1rBOp d M N P`. PROOF: see the module docstring — the opening of the k-th word is the opening of the start word carried through the first k steps; each slot-passive step commutes with it by `whisker_exchange` (`ext; simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whisker_exchange_assoc, associator_naturality_*]`), each slot-touching step is an instance of the landed slot-move-kind lemma of its kind at the content (`slotPast_sinkSrc`, `slotTopInsert_sinkSrc`, `slotTopSinkPast_sinkSrc`, `slotPast_four`, …) or a cast under the quasistrict fields. -/
theorem rcR_conjG1rB (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1rB d M N P (pentRZ0 d) ≪≫ rcR_openBSlot d M N P = rcR_openB0 d M N P ≪≫ rcR_g1rBOp d M N P := by
  exact rcR_cj_to_conj (rcR_cjB_chain d M N P) (rcR_cjB_isCast_openB0 d M N P) (rcR_cjB_isCast_openBSlot d M N P)

end

end TwoDualizableData

end Cattrace
