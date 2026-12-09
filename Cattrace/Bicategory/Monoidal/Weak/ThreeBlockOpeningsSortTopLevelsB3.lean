import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpeningsSortTopLevelsB3Core
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpeningsSortTopLevelsB3b
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpeningsSortTopExchange

/-!
# Sorting the top opening, Part B3: `mergeSlot`, `slotLift` and the slot split are `coevMoveS ≪≫ boxMoveN` and `boxMoveQ`'s `splitP` (hand MS)

Under `L•_I` and whiskered by the split P-closing tail, the slot identity of Part B3a (`matchB3core`) becomes the three middle cells of
the reordered left route against bc's `coevMoveS ≪≫ boxMoveN` followed by the first cell of `boxMoveQ`: Part B3b's slot forms
(`coevMoveS_slot`, `boxMoveN_slot`, `boxMoveQ_splitP_slot`), one whisker exchange of `tailMergeP` past `slotN` (`whiskerLeft_exchange_under`),
and `tailMergeP ≫ tailMergeP⁻¹ = 𝟙`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P) (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

omit [SymmetricMonoidalBicategoryWeak B] in
/-- `L•_I ◁ (x ◁ σ)` followed by `L•_I ◁ (x ◁ σ⁻¹)` is the identity (a nested `Iso.self_symm_id`). -/
private theorem whiskerLeftIso₂_self_symm {a b c d : B} (p : a ⟶ b) (x : b ⟶ c) {s s' : c ⟶ d} (σ : s ≅ s') :
    whiskerLeftIso p (whiskerLeftIso x σ) ≪≫ whiskerLeftIso p (whiskerLeftIso x σ.symm) = Iso.refl _ := by
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.refl_hom, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id]

/-- PART B3: `mergeSlot` under `L•_I ◁ (C'_P ⊗ C'_R) ◁ (− ▷ tail)`, κ's `slotLift` under `L•_I ◁ (− ▷ tail)` (the middle cell of
`lhs_reordered_eq_levels`) and the slot split `tensorLeftComp₃⁻¹` (the two slot splits of `restMoves`, moved before the Q-moves) are
bc's `coevMoveS ≪≫ boxMoveN` followed by the first cell of `boxMoveQ` (`splitP`, in slot form). -/
theorem matchB3 :
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dP.coev ⊗ₘ dR.coev)
        (whiskerRightIso (mergeSlot dR dS dP M N) (tailSplit dR dP Q))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (slotLift dR dS dP M N) (tailSplit dR dP Q)) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))
        (whiskerLeftIso (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))
          (whiskerRightIso (tensorLeftComp₃ (P ⊗ dP.dual) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
            (assocInv (P ⊗ dS.dual) S dR.dual) (blockClose dS P ⊗ₘ 𝟙 dR.dual)).symm (tailSplit dR dP Q)))) =
      Iso.refl _ ≪⊗≫ (coevMoveS dR dS dP M N Q ≪≫ boxMoveN dR dS dP M N Q) ≪⊗≫
        whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (slotW3 dR dS dP M N) (tailMergeP dR dP Q).symm) ≪⊗≫ Iso.refl _ := by
  -- the left side regrouped as "the slot core ▷ tail" under `L•_I` (coherence), then the core (Part B3a)
  have hL : whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dP.coev ⊗ₘ dR.coev)
        (whiskerRightIso (mergeSlot dR dS dP M N) (tailSplit dR dP Q))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (slotLift dR dS dP M N) (tailSplit dR dP Q)) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))
        (whiskerLeftIso (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))
          (whiskerRightIso (tensorLeftComp₃ (P ⊗ dP.dual) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
            (assocInv (P ⊗ dS.dual) S dR.dual) (blockClose dS P ⊗ₘ 𝟙 dR.dual)).symm (tailSplit dR dP Q)))) =
      Iso.refl _ ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso
        (whiskerLeftIso (dP.coev ⊗ₘ dR.coev) (mergeSlot dR dS dP M N) ≪⊗≫ slotLift dR dS dP M N ≪⊗≫
          whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) (whiskerLeftIso (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))
            (tensorLeftComp₃ (P ⊗ dP.dual) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (assocInv (P ⊗ dS.dual) S dR.dual)
              (blockClose dS P ⊗ₘ 𝟙 dR.dual)).symm)) (tailSplit dR dP Q)) ≪⊗≫ Iso.refl _ := by
    ext
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
    bicategory
  -- the right side: the slot forms of Part B3b, then one whisker exchange and `tailMergeP ≫ tailMergeP⁻¹`
  have hR : Iso.refl (lunitInv (unitObj B) ≫ ((dP.coev ⊗ₘ dR.coev) ≫ (((𝟙 (P ⊗ dP.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (lunitInv S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (runit S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dR.dual))) ≫ tailSplit dR dP Q))) ≪⊗≫ (coevMoveS dR dS dP M N Q ≪≫ boxMoveN dR dS dP M N Q) ≪⊗≫
        whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (slotW3 dR dS dP M N) (tailMergeP dR dP Q).symm) ≪⊗≫
        Iso.refl (lunitInv (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫ (((𝟙 (P ⊗ dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual))) ≫ tailSplit dR dP Q)))) =
      Iso.refl (lunitInv (unitObj B) ≫ ((dP.coev ⊗ₘ dR.coev) ≫ (((𝟙 (P ⊗ dP.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (lunitInv S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (runit S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dR.dual))) ≫ tailSplit dR dP Q))) ≪⊗≫ ((whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (slotS dR dS dP M N) (tailSplit dR dP Q)) ≪≫
        (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (slotW2 dR dS dP M N) (tailMergeP dR dP Q)) ≪≫
          whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (slotN dR dS dP M N) (tailMerged dR dP Q)))) ≪≫
        whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (slotW3 dR dS dP M N) (tailMergeP dR dP Q).symm)) ≪⊗≫
        Iso.refl (lunitInv (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫ (((𝟙 (P ⊗ dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual))) ≫ tailSplit dR dP Q)))) := by
    rw [coevMoveS_slot, boxMoveN_slot]
    ext
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Category.id_comp, Category.comp_id, Category.assoc]
    bicategory
  rw [hL, matchB3core, hR, ← Cattrace.Bicategory.exchangeIso (lunitInv (unitObj B)) (slotN dR dS dP M N) (tailMergeP dR dP Q),
    Iso.trans_assoc, Iso.trans_assoc, whiskerLeftIso₂_self_symm, Iso.trans_refl]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp,
    Category.comp_id, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

end Cattrace.ShadowDatum
