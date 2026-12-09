import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeB
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sBSteps5
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjPentLnBSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.FrameOpen
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.RhoBOpen
import Cattrace.Paper.CompareThreeShadowsPentagonWords
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafB.ES.Fold

/-!
# The B-side leaf of the left residue's reduction

The hypothesis `leafB` of the proved square `rcL_sideB_of_routes` (SideB), instantiated at the bridge `rcL_RB` (BridgeB), the opened `ρ_B`
route `rcL_rhoBOp` (RhoBOpen), the frame coherence `rcL_B3open` (FrameOpen) and the opened routes `rcL_g1sBOp`, `rcL_pentLnBOp` (ConjG1sBSteps,
ConjPentLnBSteps), as a theorem of its own: an equality between two composites of engine moves on opened words (G4's erase+sort emitter, input
lean/.sandbox/G3/leaves_input/L/rcl_sideB_leaf_input.py). Moved here from Leaves.lean (statement byte-identical) so that each leaf has its own
landed module and ES root. One named sorry (AGENTS.md §5).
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

set_option maxRecDepth 10000 in
/-- **The B-side leaf** (one named sorry). SOURCE: PIECES.md; instances/sideB_L_input.py. CLAIM: `rcL_rhoBOp = g1sBop ≫ RB ≫ pentLnBop⁻¹` between
`rcLW0BslotText` and `pentLB3`, with `pentLnBop = rcL_B3open⁻¹ ≪≫ rcL_pentLnBOp`. PROOF: LEFT = the two syllepsis cancellations and four swaps of
`rcL_rhoBOp`; RIGHT = the replayed `g1sB` (72), the slot-B stage (84), β_B (casts), the pentagon-B stage backwards (9), the replayed `pentLnB`
backwards (14). Erase the casts, sort the Σ-moves: the same word. -/
theorem rcL_sideB_leaf (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcL_rhoBOp d M N P).hom =
      (rcL_g1sBOp d M N P).hom ≫ (rcL_RB d M N P).hom ≫ ((rcL_B3open d M N P).symm ≪≫ rcL_pentLnBOp d M N P).inv := by
  have : Bicategory.Strict B := MonoidalBicategory.strict
  have : IsGrayMonoid B := MonoidalBicategory.isGrayMonoid
  simp only [rcL_rhoBOp, rcL_g1sBOp, rcL_RB, rcL_brBslot, rcL_brBpent, rcL_pentLnBOp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, Category.assoc]
  have h := RcLSideBLeaf.rcL_sideB_leaf_es d M N P
  rw [← cancel_mono (pentLRhoBClose d M N P).hom] at h
  simp only [Category.assoc] at h
  rw [h]
  -- the two closing casts the instance dropped are the same cell: both `Iso.refl _ ≪⊗≫ Iso.refl _` between the same words
  have hc : (pentLRhoBClose d M N P).hom = (rcL_B3open d M N P).hom := rfl
  rw [hc]

end

end TwoDualizableData

end Cattrace
