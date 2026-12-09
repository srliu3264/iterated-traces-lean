import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeA
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeB
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiOpenSlot
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiOpenPent
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sASteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjPentLnASteps7
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sBSteps5
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjPentLnBSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.FrameOpen
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BetaSwap
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.RhoBOpen
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafLadder
import Cattrace.Paper.CompareThreeShadowsPentagonWords
import Cattrace.Paper.CompareThreeShadowsPentagonCells
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafB

/-!
# The three leaves of the left residue's reduction

The hypotheses `leaf`, `leafA`, `leafB` of the proved squares `rcL_xi_of_routes`, `rcL_sideA_of_routes`, `rcL_sideB_of_routes` (Xi, SideA,
SideB), instantiated at the bridges `rcL_RA`, `rcL_RB` (BridgeA, BridgeB) and the opened routes `rcL_g1sAOp`, `rcL_pentLnAOp`, `rcL_g1sBOp`,
`rcL_pentLnBOp` (the Conj* modules), as theorems of their own: equalities between two composites of engine moves on opened words. The xi leaf is
proved here (`rcL_xi_ladder`, XiLeafLadder); the two side leaves `rcL_sideA_leaf`, `rcL_sideB_leaf` are stated in LeafA / LeafB (one module per leaf,
for G4's erase+sort emitter; statements byte-identical to the former ones here) and imported, so that every importer of this module still sees the
three names.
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

/-- **The xi leaf** (one named sorry). SOURCE: PIECES.md, the reduction layer (LEFT); instances/xi_L_input.py. CLAIM: `RA ≫ Ξ_pent^op = Ξ_slot^op ≫ RB`
between `rcLWAslotText` and `rcLWBpentText`. PROOF: both sides are composites of engine moves on opened words (the slot-side stages, the braid
comparisons β_A, β_B and the Ξ chains (casts), the pentagon-side stages backwards); erase the casts and sort the Σ-moves (sink/source/box interchanges)
to the common label order: the two Σ-sorted words coincide (the same sources, boxes and sinks in the same places), so the composites are equal.
Under the quasistrict fields a cast-only identity. -/
theorem rcL_xi_leaf (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcL_RA d M N P).hom ≫ (rcL_xiPentOp d M N P).hom = (rcL_xiSlotOp d M N P).hom ≫ (rcL_RB d M N P).hom := by
  simpa only [Iso.trans_hom] using congrArg Iso.hom (rcL_xi_ladder d M N P)

end

end TwoDualizableData

end Cattrace
