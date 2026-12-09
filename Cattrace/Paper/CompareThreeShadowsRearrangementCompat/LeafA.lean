import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeA
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sASteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjPentLnASteps7
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BetaSwap
import Cattrace.Paper.CompareThreeShadowsPentagonWords
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA.ES.Fold

/-!
# The A-side leaf of the left residue's reduction

The hypothesis `leafA` of the proved square `rcL_sideA_of_routes` (SideA), instantiated at the bridge `rcL_RA` (BridgeA), the block swap
`rcL_blockSwap` (BetaSwap) and the opened routes `rcL_g1sAOp`, `rcL_pentLnAOp` (ConjG1sASteps, ConjPentLnASteps), as a theorem of its own:
an equality between two composites of engine moves on opened words (G4's erase+sort emitter, input lean/.sandbox/G3/leaves_input/L/rcl_sideA_leaf_input.py).
Moved here from Leaves.lean (statement byte-identical) so that each leaf has its own landed module and ES root. One named sorry (AGENTS.md §5).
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

/-- **The A-side leaf** (one named sorry). SOURCE: PIECES.md; instances/sideA_L_input.py. CLAIM: `g1sAop ≫ RA = rcL_blockSwap ≫ Step1 ≫ Step2 ≫
pentLnAop` between `rcLW0AslotText` and `rcLWApentText`. PROOF: LEFT = the replayed `g1sA` (35 moves), the slot-A stage (72), β_A (casts), the
pentagon-A stage backwards (18); RIGHT = the braiding of the two blocks `S'`, `Q'` (= the 44 engine swaps of `rcL_blockSwapOp`, instances/betaSwap_L),
the two source moves, the replayed `pentLnA` (103). Erase the casts, sort the Σ-moves: the same word. -/
theorem rcL_sideA_leaf (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcL_g1sAOp d M N P).hom ≫ (rcL_RA d M N P).hom =
      (rcL_blockSwap d M N P).hom ≫ (pentLPreStep1 d M N P ≪≫ pentLPreStep2 d M N P).hom ≫ (rcL_pentLnAOp d M N P).hom := by
  -- the S-instance Fold (LeafA/ES/Fold): both sides followed by κ of the end word equal κ of the start word followed by the (identified)
  -- bridge chain; κ(end) is an iso, hence mono
  have hL := RcLSideALeaf.rcL_sideA_leaf_hL d M N P
  have hR := RcLSideALeaf.rcL_sideA_leaf_hR d M N P
  exact (cancel_mono (RcLSideALeaf.kL126C d M N P).hom).1 (hL.trans hR.symm)

end

end TwoDualizableData

end Cattrace
