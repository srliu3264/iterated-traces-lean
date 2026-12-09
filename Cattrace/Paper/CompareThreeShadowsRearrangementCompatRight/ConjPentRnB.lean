import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjPentRnBSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.OpenF
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.FrameOpen
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjPentRnBLadder

/-!
# The conjugation of `pentRnB d M N P (d.coevDual ≫ d.coev)` into the opened encoding: the same program on the opened words (`B3'` → `N'(Π'_B)(Z₀)` opened)

The engine program of `pentRnB d M N P (d.coevDual ≫ d.coev)` replayed on the opened start word gives an iso `rcR_pentRnBOp` between the opened start word and the opened normal
form (`17` steps; the Steps module). The closed route carries `E*_y` and `E*_b` past the F-form slot `Z₀ = C*_7 ⊙ C_1` (two slot-touching steps: `slotTopInsert`-kind, `slotPast`-kind, instances of `slotTopInsert_sinkSrc`/`slotPast_sinkSrc`); opened, each source passes the sink `C*_7` and the source `C_1` (generic swaps). The conjugation `rcR_conjPentRnB` says that the landed route, followed by the opening of the normal form, is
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

/-- **The conjugation of `pentRnB d M N P (d.coevDual ≫ d.coev)`** (one named sorry, AGENTS.md §5). SOURCE: WIDENING_REQUEST.md §5.2; PIECES.md. CLAIM: `pentRnB d M N P (d.coevDual ≫ d.coev) ≪≫ rcR_openBPent d M N P = rcR_openPentB0 d M N P ≪≫ rcR_pentRnBOp d M N P`. PROOF: see the module docstring — the opening of the k-th word is the opening of the start word carried through the first k steps; each slot-passive step commutes with it by `whisker_exchange` (`ext; simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whisker_exchange_assoc, associator_naturality_*]`), each slot-touching step is an instance of the landed slot-move-kind lemma of its kind at the content (`slotPast_sinkSrc`, `slotTopInsert_sinkSrc`, `slotTopSinkPast_sinkSrc`, `slotPast_four`, …) or a cast under the quasistrict fields. -/
theorem rcR_conjPentRnB (d : TwoDualizableData A) (M N P : A ⟶ A) :
    pentRnB d M N P (d.coevDual ≫ d.coev) ≪≫ rcR_openBPent d M N P = rcR_openPentB0 d M N P ≪≫ rcR_pentRnBOp d M N P := by
  rw [← rcR_conjPentRnB_h0, ← rcR_conjPentRnB_hN]
  exact rcR_conjPentRnB_ladder d M N P

end

end TwoDualizableData

end Cattrace
