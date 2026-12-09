import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeB.Bridge
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rBSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjPentRnBSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.RhoBOpen
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafB.ES.Fold

/-!
# The right B-side leaf

`rcR_sideB_leaf`, split out of `CompareThreeShadowsRearrangementCompatRight.Leaves` (statement and docstring byte-identical) so that the leaf
has a landed module of its own (ES root `…CompatRight.LeafB.ES`, segment `RcRSideBLeaf`), as the designer asked for the left residue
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

/-- **The right B-side leaf** (one named sorry). SOURCE: residues/PIECES.md; instances/R/sideB_leaf_input.py (complete: every cell landed). CLAIM:
`rcR_RhoBOpen = g1rBop ≫ RB ≫ pentRnBop⁻¹` between `rcRWB0Text` and `pentRB3`. PROOF: LEFT = the two syllepsis cancellations of `rcR_RhoBOpen`
(`c₁ ⊙ b`, `b' ⊙ c₂` under `pA`: casts); RIGHT = the replayed `g1rB` (`rcR_g1rBOp`, 31: generic swaps and two `sink_across` casts), the slot-B stage
(14 generic moves), the two cancellations `rcR_RBbraid` (casts), the pentagon-B stage backwards (8), the replayed `pentRnB` backwards (17). Erase the
casts, sort the Σ-moves to the common label order: the same word (the crossings `c₁, b, b', c₂` carry no generating event). -/
theorem rcR_sideB_leaf (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcR_RhoBOpen d M N P).hom =
      (rcR_g1rBOp d M N P).hom ≫ (rcR_RB d M N P).hom ≫ (rcR_pentRnBOp d M N P).inv := by
  -- the FLAT pattern (F1's R-A, LEFT_HOLDER's L-B re-lands): the two inverses of the frozen statement move to the left as `.hom`s
  -- (`Iso.eq_comp_inv` twice), the chain defs unfold to the two flat step chains, which end on the instance's end word — the Fold's `_es`
  have h := RcRSideBLeaf.rcR_sideB_leaf_es d M N P
  simp only [rcR_RB, Iso.trans_hom, Iso.symm_hom, ← Category.assoc]
  rw [Iso.eq_comp_inv, Iso.eq_comp_inv]
  simp only [rcR_g1rBOp, rcRbrBslot, rcRbrBpent, rcR_pentRnBOp, Iso.trans_hom, Category.assoc]
  exact h

end

end TwoDualizableData

end Cattrace
