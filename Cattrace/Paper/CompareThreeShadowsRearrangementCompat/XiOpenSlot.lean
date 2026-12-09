import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenF
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitCarry
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.G1XiOpenHelpers

/-!
# The γ₁ slot program's Ξ of the left pentagon residue on the opened words, and its exchange with `openF`
(`lem_compare_3_shadows_rearrangement_compat`, G3; WIDENING_REQUEST.md §4–§5, PIECES.md)

`gamma1SlotXi` whiskers the braid comparison `slotBraidCompat` by the events before the braid block and by the tail `SINKS^Z`, in which the slot sits as a
passive factor. On the opened words (`OpenF`) the same whiskering, with the opened tail, is ``rcL_xiSlotOp``; the opening `openF` acts in the tail
only, so it commutes with the Ξ by the interchange law of `B` (`whisker_exchange`) and the naturality of the associators: the one named
sorry ``rcL_xiSlot_exchange``, a cast-only identity under the quasistrict fields (Route E).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- `gamma1SlotXi` read on the opened normal forms `rcLWAslotText ≅ rcLWBslotText` (the same whiskering of `gamma1SlotPiJ_eq ≪≫ slotBraidCompat ≪≫ gamma1SlotPiPrime_eq⁻¹`; the opened tail `E6 ≫ Ca ≫ Ed ≫ b ≫ Ex ≫ E8 ≫ b' ≫ P ≫ C2` is the passive suffix). -/
def rcL_xiSlotOp (d : TwoDualizableData A) (M N P : A ⟶ A) : rcLWAslotText d M N P ≅ rcLWBslotText d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (gamma1SlotPiJ_eq d ≪≫ slotBraidCompat d ≪≫ (gamma1SlotPiPrime_eq d).symm) _ ≪≫ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm).symm)))))))

/-- **The opening commutes with the slot program's Ξ.** SOURCE: WIDENING_REQUEST.md §5.1 (the `xi` square's reduction to the opened words). CLAIM: `rcL_openASlot ≪≫ rcL_xiSlotOp = gamma1SlotXi (pentLZ0 d) ≪≫ rcL_openBSlot` as isomorphisms `gamma1SlotNA d M N P (pentLZ0 d) ≅ rcLWBslotText d M N P`. PROOF: `rcL_openASlot`/`rcL_openBSlot` are the associator re-associations of the tail (`Iso.refl ≪⊗≫ Iso.refl`, bicategorical coherence), `gamma1SlotXi` and `rcL_xiSlotOp` are `whiskerLeftIso`⁶ of a `whiskerRightIso` of the same braid comparison by the tail; by `whisker_exchange` (`(η ▷ s) ≫ (b ◁ θ) = (a ◁ θ) ≫ (η ▷ s')`) and the naturality of `α_` the two composites agree component-wise: `ext; simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp, whisker_exchange_assoc, associator_naturality_*]` after unfolding both Ξ's. Under the quasistrict fields every factor but the braid comparison is a cast and the identity is cast-only. -/
theorem rcL_xiSlot_exchange (d : TwoDualizableData A) (M N P : A ⟶ A) :
    rcL_openASlot d M N P ≪≫ rcL_xiSlotOp d M N P = gamma1SlotXi d M N P (pentLZ0 d) ≪≫ rcL_openBSlot d M N P := by
  unfold rcL_openASlot rcL_openBSlot
  simp only [bicategoricalIsoComp, Iso.refl_trans, Iso.trans_refl, Iso.trans_assoc, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, rcLg1_detour, rcLg1_detour_assoc]
  unfold rcL_xiSlotOp gamma1SlotXi
  exact rcLg1_wL_trans_eq (rcLg1_wL_trans_eq (rcLg1_wL_trans_eq (rcLg1_wL_trans_eq (rcLg1_wL_trans_eq (rcLg1_wL_trans_eq (rcLg1_assemble4 (rcLg1_reassocInv_step (rcLg1_reassocInv_step (rcLg1_reassocInv_base _))) (whiskerLeftIso_whiskerRightIso_exchange _ _) (rcLg1_symm_nat (rcLg1_reassocInv_step (rcLg1_reassocInv_step (rcLg1_reassocInv_step (rcLg1_reassocInv_step (rcLg1_reassocInv_step (rcLg1_reassocInv_step (rcLg1_reassocInv_step (rcLg1_reassocInv_step (rcLg1_reassocInv_base _))))))))))))))))

end

end TwoDualizableData

end Cattrace
