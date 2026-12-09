import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeA.Bridge
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeB.Bridge
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiOpen
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rASteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjPentRnASteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rBSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjPentRnBSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BetaSwap
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.RhoBOpen
import Cattrace.Paper.CompareThreeShadowsPentagonRightWords
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafRungCastsB
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafLadder
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafSquares1
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafSquares2
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafB

/-!
# The three leaves of the right residue's reduction

The hypotheses `leaf`, `leafA`, `leafB` of the proved squares `rcR_xi_of_routes`, `rcR_sideA_of_routes`, `rcR_sideB_of_routes` (Xi, SideA, SideB),
instantiated at the bridges `rcR_RA` (BridgeA/Bridge: `rcRbrAslot ≪≫ rcR_betaA ≪≫ rcRbrApent⁻¹`), `rcR_RB` (BridgeB/Bridge: `rcRbrBslot ≪≫
rcR_RBbraid ≪≫ rcRbrBpent⁻¹`) and the opened routes `rcR_g1rAOp` (63 steps), `rcR_pentRnAOp` (66), `rcR_g1rBOp` (31), `rcR_pentRnBOp` (17) (the
Conj*Steps modules), as theorems of their own: equalities between two composites of engine moves on opened words — Route E's instances
`xi_leaf_input.py`, `sideA_leaf_input.py`, `sideB_leaf_input.py` in `lean/.sandbox/G3/residues/instances/R/` (`residues/PIECES.md`). `rcR_xi_leaf` is proved by the twelve-rung ladder of the direct route (`SCOPE_XI_R_DIRECT.md` §7); the other two are one named
sorry each (AGENTS.md §5). Mirror of the left residue's `CompareThreeShadowsRearrangementCompat.Leaves`. G3, right residue worker, 2026-10-30.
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

/-- **The right xi leaf** (PROVED by the direct route, `lean/.sandbox/G3/residues/R/SCOPE_XI_R_DIRECT.md` §7: the twelve-rung ladder `rcRxl_ladderXi` on the twelve pass squares `rcRxl_sq1–12` (`XiLeafSquares*`), the rung casts `rcRxl_*` (`XiLeafRung*`, `XiLeafRungCasts*`) and the definitional rung identities `rcRxl_r1, r4, r7, r8`). SOURCE: residues/PIECES.md (the reduction layer, RIGHT); instances/R/xi_leaf_input.py. CLAIM:
`RA ≫ Ξ_pent^op = Ξ_slot^op ≫ RB` between `rcRWAslotText` and `rcRWBpentText`. PROOF: both sides are composites of engine moves on opened words —
LEFT the slot-A `N_full` stage (`rcRbrAslot`, 23 generic moves and `src_across`/jump casts), the braid comparison β_A (`rcR_betaA`: hexagons,
Yang–Baxter, syllepsis — casts under R0), the pentagon-A stage backwards (13) and the Ξ chain `pentRBraidCompat` whiskered (casts); RIGHT the Ξ chains
`slotBraidCompatR1/R2` whiskered (casts), the slot-B stage (14 generic moves), the two syllepsis cancellations `rcR_RBbraid` (casts), the pentagon-B
stage backwards (8). Erase the casts and sort the Σ-moves (sink/source/box interchanges) to the common label order `Cc E8 Ey Eb C1 M N P … E6 C7 Ed C2
Ca`: the two Σ-sorted words coincide (the same sources, boxes and sinks in the same places; `E*_y` read above the pair it re-emits, κ may lower it),
so the composites are equal. Under the quasistrict fields a cast-only identity. -/
theorem rcR_xi_leaf (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcR_RA d M N P).hom ≫ (rcR_XiPentOpen d M N P).hom = (rcR_XiSlotOpen d M N P).hom ≫ (rcR_RB d M N P).hom := by
  have h := rcRxl_ladderXi rfl (rcRxl_sq1 d M N P) (rcRxl_sq2 d M N P) (rcRxl_sq3 d M N P) (rcRxl_sq4 d M N P) (rcRxl_sq5 d M N P)
    (rcRxl_sq6 d M N P) (rcRxl_sq7 d M N P) (rcRxl_sq8 d M N P) (rcRxl_sq9 d M N P) (rcRxl_sq10 d M N P) (rcRxl_sq11 d M N P) (rcRxl_sq12 d M N P)
    (rcRxl_r1 d M N P) (rcRxl_r4 d M N P) (rcRxl_r7 d M N P) (rcRxl_r8 d M N P) rfl
  simp only [rcR_RA, rcR_RB, rcRbrAslot, rcRbrBslot, rcRbrApent, rcRbrBpent, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Category.assoc] at h ⊢
  exact h

end

end TwoDualizableData

end Cattrace
