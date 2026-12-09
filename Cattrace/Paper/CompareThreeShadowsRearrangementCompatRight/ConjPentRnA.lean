import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjPentRnASteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.OpenF
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.FrameOpen
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjPentRnALadder

/-!
# The conjugation of `pentRnA d M N P (d.coevDual ≫ d.coev)` into the opened encoding: the same program on the opened words (`pentRPreWord2` (`A'^{Z₀}` frame opened) → `N'(Π'_A)(Z₀)` opened)

The engine program of `pentRnA d M N P (d.coevDual ≫ d.coev)` replayed on the opened start word gives an iso `rcR_pentRnAOp` between the opened start word and the opened normal
form (`66` steps; the Steps module). The closed route carries the F-form slot `Z₀ = C*_7 ⊙ C_1` before `jEy` (`mv_before(Z, jEy)`: slot-touching `slotPast`-kind steps past `jEy`'s strands, instances of `slotPast_sinkSrc`); opened, the sink `C*_7` and the source `C_1` pass the same events one by one (generic swaps), so the opened route has more steps than the closed one (66 against 58) and the jump, top-insertion and slide steps are the same cells on words with two more factors. The conjugation `rcR_conjPentRnA` says that the landed route, followed by the opening of the normal form, is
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

/-- **The conjugation of `pentRnA d M N P (d.coevDual ≫ d.coev)`** (one named sorry, AGENTS.md §5). SOURCE: WIDENING_REQUEST.md §5.2; PIECES.md. CLAIM: `pentRnA d M N P (d.coevDual ≫ d.coev) ≪≫ rcR_openAPent d M N P = rcR_openPentA0 d M N P ≪≫ rcR_pentRnAOp d M N P`. PROOF: see the module docstring — the opening of the k-th word is the opening of the start word carried through the first k steps; each slot-passive step commutes with it by `whisker_exchange` (`ext; simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whisker_exchange_assoc, associator_naturality_*]`), each slot-touching step is an instance of the landed slot-move-kind lemma of its kind at the content (`slotPast_sinkSrc`, `slotTopInsert_sinkSrc`, `slotTopSinkPast_sinkSrc`, `slotPast_four`, …) or a cast under the quasistrict fields. -/
theorem rcR_conjPentRnA (d : TwoDualizableData A) (M N P : A ⟶ A) :
    pentRnA d M N P (d.coevDual ≫ d.coev) ≪≫ rcR_openAPent d M N P = rcR_openPentA0 d M N P ≪≫ rcR_pentRnAOp d M N P := by
  rw [rcR_conjPentRnA_h0, rcR_conjPentRnA_hN]
  exact rcR_conjPentRnA_ladder d M N P

end

end TwoDualizableData

end Cattrace
