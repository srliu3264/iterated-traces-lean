import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeA.Bridge
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rASteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjPentRnASteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BetaSwap
import Cattrace.Paper.CompareThreeShadowsPentagonRightWords
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.Fold
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BlockSwapSort

/-!
# The right A-side leaf

`rcR_sideA_leaf`, split out of `CompareThreeShadowsRearrangementCompatRight.Leaves` (statement and docstring byte-identical) so that the leaf
has a landed module of its own (ES root `…CompatRight.LeafA.ES`, segment `RcRSideALeaf`), as the designer asked for the left residue
(`ANSWERS_L.md` Q8); `Leaves` imports this module and keeps the name visible to its importers. Mirror of the left residue's split.
G3, right residue worker, 2026-10-31.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory Cattrace.EndMonoidal CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedVariables false

noncomputable section

/-- **The right A-side leaf** (one named sorry). SOURCE: residues/PIECES.md; instances/R/sideA_leaf_input.py. CLAIM: `g1rAop ≫ RA = rcR_blockSwap ≫
Step1 ≫ Step2 ≫ pentRnAop` between `rcRWA0Text` and `rcRWApentText`. PROOF: LEFT = the replayed `g1rA` (`rcR_g1rAOp`, 63 moves: the closed program
with the slot step by the re-nest route, two cast steps), the slot-A stage (23), β_A (casts), the pentagon-A stage backwards (13); RIGHT = the braiding
of the two blocks `S`, `Q'` (`rcR_blockSwap = β_ S Q'` of `B(I, I)`, the Σ-sort of the four events of `S` past the eleven of `Q₊`), the two source
moves `pentRPreStep1` (`sinkBottomPast`), `pentRPreStep2` (`sinkTopEmptyPast`), the replayed `pentRnA` (`rcR_pentRnAOp`, 66). Erase the casts, sort the
Σ-moves to the common label order: the same word. -/
theorem rcR_sideA_leaf (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcR_g1rAOp d M N P).hom ≫ (rcR_RA d M N P).hom =
      (rcR_blockSwap d M N P).hom ≫ (pentRPreStep1 d M N P ≪≫ pentRPreStep2 d M N P).hom ≫ (rcR_pentRnAOp d M N P).hom := by
  have h := RcRSideALeaf.rcR_sideA_leaf_es d M N P
  rw [rcR_blockSwap_eq_sort]
  simp only [rcR_RA, Iso.trans_hom, Iso.symm_hom, ← Category.assoc]
  rw [Iso.comp_inv_eq]
  simp only [rcR_g1rAOp, rcRbrAslot, rcRbrApent, rcR_pentRnAOp, rcR_blockSwapOp, Iso.trans_hom, Category.assoc]
  exact h

end

end TwoDualizableData

end Cattrace
