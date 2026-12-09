import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenF
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitCarry
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.G1XiOpenHelpers

/-!
# The pentagon frames' Ξ of the left pentagon residue on the opened words, and its exchange with `openF`
(`lem_compare_3_shadows_rearrangement_compat`, G3; WIDENING_REQUEST.md §4–§5, PIECES.md)

`pentLNA_eq_NB` whiskers the braid comparison `pentLBraidCompat` by the events before the braid block and by the tail `SINKS^Z`, in which the slot sits as a
passive factor. On the opened words (`OpenF`) the same whiskering, with the opened tail, is ``rcL_xiPentOp``; the opening `openF` acts in the tail
only, so it commutes with the Ξ by the interchange law of `B` (`whisker_exchange`) and the naturality of the associators: the one named
sorry ``rcL_xiPent_exchange``, a cast-only identity under the quasistrict fields (Route E).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- `pentLNA_eq_NB` read on the opened normal forms `rcLWApentText ≅ rcLWBpentText` (the same whiskering of `pentLPiA_eq ≪≫ pentLBraidCompat ≪≫ pentLPiB_eq⁻¹`; the opened tail `Ex ≫ Ed ≫ C2 ≫ C5 ≫ E6 ≫ Ca` is the passive suffix). -/
def rcL_xiPentOp (d : TwoDualizableData A) (M N P : A ⟶ A) : rcLWApentText d M N P ≅ rcLWBpentText d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (pentLPiA_eq d ≪≫ pentLBraidCompat d ≪≫ (pentLPiB_eq d).symm) _ ≪≫ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm).symm))))))))

/-- **The opening commutes with the pentagon frames' Ξ.** SOURCE: WIDENING_REQUEST.md §5.1. CLAIM: `rcL_openAPent ≪≫ rcL_xiPentOp = pentLNA_eq_NB (d.coevDual ≫ d.coev) ≪≫ rcL_openBPent` as isomorphisms `pentLNA d M N P (d.coevDual ≫ d.coev) ≅ rcLWBpentText d M N P`. PROOF: `rcL_openAPent`/`rcL_openBPent` are `slotSinkSrc d.coevDual d.coev (A ⊗ d.dual)` whiskered into the tail (then `α_`); `pentLNA_eq_NB` and `rcL_xiPentOp` are `whiskerLeftIso`¹¹ of a `whiskerRightIso` of the same braid comparison by the tail; the two act on disjoint segments (the braid block, the tail), so they commute by `whisker_exchange` and the naturality of `α_`, component-wise (`ext; simp only [...]` as for `rcL_xiSlot_exchange`). Under the quasistrict fields a cast-only identity. -/
theorem rcL_xiPent_exchange (d : TwoDualizableData A) (M N P : A ⟶ A) :
    rcL_openAPent d M N P ≪≫ rcL_xiPentOp d M N P = pentLNA_eq_NB d M N P (d.coevDual ≫ d.coev) ≪≫ rcL_openBPent d M N P := by
  unfold rcL_openAPent rcL_xiPentOp pentLNA_eq_NB rcL_openBPent
  exact rcLg1_wL_trans_eq (rcLg1_wL_trans_eq (rcLg1_wL_trans_eq (rcLg1_wL_trans_eq (rcLg1_wL_trans_eq (rcLg1_wL_trans_eq (rcLg1_wL_trans_eq (rcLg1_assemble4 (rcLg1_reassocInv_step (rcLg1_reassocInv_step (rcLg1_reassocInv_step (rcLg1_reassocInv_step (rcLg1_reassocInv_step (rcLg1_reassocInv_step (rcLg1_reassocInv_step (rcLg1_reassocInv_step (rcLg1_reassocInv_step (rcLg1_reassocInv_step (rcLg1_reassocInv_base _))))))))))) (whiskerLeftIso_whiskerRightIso_exchange _ _) (rcLg1_symm_nat (rcLg1_reassocInv_step (rcLg1_reassocInv_base _))))))))))

end

end TwoDualizableData

end Cattrace
