import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rASteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.OpenF
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BetaSwap
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rALadder

/-!
# The conjugation of `g1rA d M N P (pentRZ0 d)` into the opened encoding: the same program on the opened words (`C1'^{Z₀'}` opened (`rcRWA0Text`) → `N'A^{slot}(Z₀')` opened (`rcRWAslotText`))

The engine program of `g1rA d M N P (pentRZ0 d)` replayed on the opened start word gives an iso `rcR_g1rAOp` between the opened start word and the opened normal
form (`63` steps; the Steps module). The closed route's slot step `slot_over_strand` (the syllepsis pair `⟦ccA* ▷ (c1A c1A*)⟧ ⊙ ⟦(c1A c1A*) ▷ ccA*⟧` inserted after the slot, then `slotAcrossCrossW` carrying the slot across the first crossing) acts, on the opened words, by G4's RE-NEST route: the opened content `b ⊙ E_6 ⊙ E*_y ⊙ b'` is re-nested as ONE factor on the pair (`openSlotFour`/`nestIso`/`nestSplit₄` of NecklaceSlotOpen read backwards — OpenF's opening cell at this position; an explicit step, a cast), the same two closed cells act on the slot `pentRZ0 d`, and the content is re-opened by the same cast forwards (an explicit step). Every other step is the closed step on words with three more factors (the content's events), generic swaps included; `E*_b`'s passage over the content uses the engine's two-top-sources and `srcTopPastCore` dispatch. The conjugation `rcR_conjG1rA` says that the landed route, followed by the opening of the normal form, is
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

/-- **The conjugation of `g1rA d M N P (pentRZ0 d)`** (one named sorry, AGENTS.md §5). SOURCE: WIDENING_REQUEST.md §5.2; PIECES.md. CLAIM: `g1rA d M N P (pentRZ0 d) ≪≫ rcR_openASlot d M N P = rcR_openA0 d M N P ≪≫ rcR_g1rAOp d M N P`. PROOF: see the module docstring — the opening of the k-th word is the opening of the start word carried through the first k steps; each slot-passive step commutes with it by `whisker_exchange` (`ext; simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whisker_exchange_assoc, associator_naturality_*]`), each slot-touching step is an instance of the landed slot-move-kind lemma of its kind at the content (`slotPast_sinkSrc`, `slotTopInsert_sinkSrc`, `slotTopSinkPast_sinkSrc`, `slotPast_four`, …) or a cast under the quasistrict fields. -/
theorem rcR_conjG1rA (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1rA d M N P (pentRZ0 d) ≪≫ rcR_openASlot d M N P = rcR_openA0 d M N P ≪≫ rcR_g1rAOp d M N P := by
  exact rcR_cj_to_conj (rcR_cjA_chain d M N P) (rcR_cjA_isCast_openA0 d M N P) (rcR_cjA_isCast_openASlot d M N P)

end

end TwoDualizableData

end Cattrace
