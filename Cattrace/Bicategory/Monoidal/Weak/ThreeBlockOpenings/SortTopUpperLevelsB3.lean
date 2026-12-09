import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortTopUpperLevelsB3Core
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortTopUpperLevelsB3b
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpeningsSortTopExchange

/-!
# Sorting the upper top opening, Part B3°: `mergeSlotMirror`, `slotLift` and the slot split are `coevMoveS ≪≫ boxMoveN` and `boxMoveQ`'s `splitP` (G3 hand MF, the mirror of MS's landed module)

Under `L•_I` and whiskered by the split P-closing tail, the slot identity of Part B3a° (`matchB3coreMirror`) becomes the three middle cells of
the reordered left route against bc's `coevMoveS ≪≫ boxMoveN` followed by the first cell of `boxMoveQ`: Part B3b's slot forms
(`coevMoveSMirror_slot`, `boxMoveNMirror_slot`, `boxMoveQ_splitP_slot`), one whisker exchange of `tailMergeP` past `slotN` (`whiskerLeft_exchange_under`),
and `tailMergeP ≫ tailMergeP⁻¹ = 𝟙`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P) (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

omit [SymmetricMonoidalBicategoryWeak B] in
/-- `R•_I ◁ (x ◁ σ)` followed by `R•_I ◁ (x ◁ σ⁻¹)` is the identity (a nested `Iso.self_symm_id`). -/
private theorem whiskerLeftIso₂_self_symm' {a b c d : B} (p : a ⟶ b) (x : b ⟶ c) {s s' : c ⟶ d} (σ : s ≅ s') :
    whiskerLeftIso p (whiskerLeftIso x σ) ≪≫ whiskerLeftIso p (whiskerLeftIso x σ.symm) = Iso.refl _ := by
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.refl_hom, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id]

/-- PART B3°: `mergeSlotMirror` under `R•_I ◁ (C'_P ⊗ C'_R) ◁ (− ▷ tail)`, κ's `slotLift` under `R•_I ◁ (− ▷ tail)` (the middle cell of
`lhs_reordered_eq_levels`) and the slot split `tensorRightComp₃⁻¹` (the two slot splits of `restMoves`, moved before the Q-moves) are
bc's `coevMoveS ≪≫ boxMoveN` followed by the first cell of `boxMoveQ` (`splitP`, in slot form). -/
theorem matchB3Mirror :
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dP.coev)
        (whiskerRightIso (mergeSlotMirror dR dS dP M N) (tailSplitMirror dR dP Q))) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (slotLiftMirror dR dS dP M N) (tailSplitMirror dR dP Q)) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))
        (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)
          (whiskerRightIso (tensorRightComp₃ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) (assoc dR.dual S (dS.dual ⊗ P)) (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) (dP.dual ⊗ P)).symm (tailSplitMirror dR dP Q)))) =
      Iso.refl _ ≪⊗≫ (coevMoveSMirror dR dS dP M N Q ≪≫ boxMoveNMirror dR dS dP M N Q) ≪⊗≫
        whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (slotW3Mirror dR dS dP M N) (tailMergePMirror dR dP Q).symm) ≪⊗≫ Iso.refl _ := by
  -- the left side regrouped as "the slot core ▷ tail" under `L•_I` (coherence), then the core (Part B3a)
  have hL : whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dP.coev)
        (whiskerRightIso (mergeSlotMirror dR dS dP M N) (tailSplitMirror dR dP Q))) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (slotLiftMirror dR dS dP M N) (tailSplitMirror dR dP Q)) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))
        (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)
          (whiskerRightIso (tensorRightComp₃ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) (assoc dR.dual S (dS.dual ⊗ P)) (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) (dP.dual ⊗ P)).symm (tailSplitMirror dR dP Q)))) =
      Iso.refl _ ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso
        (whiskerLeftIso (dR.coev ⊗ₘ dP.coev) (mergeSlotMirror dR dS dP M N) ≪⊗≫ slotLiftMirror dR dS dP M N ≪⊗≫
          whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)
            (tensorRightComp₃ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) (assoc dR.dual S (dS.dual ⊗ P)) (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) (dP.dual ⊗ P)).symm)) (tailSplitMirror dR dP Q)) ≪⊗≫ Iso.refl _ := by
    ext
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
    bicategory
  -- the right side: the slot forms of Part B3b, then one whisker exchange and `tailMergeP ≫ tailMergeP⁻¹`
  have hR : Iso.refl (runitInv (unitObj B) ≫ ((dR.coev ⊗ₘ dP.coev) ≫ ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ runitInv S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ lunit S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ tailSplitMirror dR dP Q))) ≪⊗≫ (coevMoveSMirror dR dS dP M N Q ≪≫ boxMoveNMirror dR dS dP M N Q) ≪⊗≫
        whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (slotW3Mirror dR dS dP M N) (tailMergePMirror dR dP Q).symm) ≪⊗≫
        Iso.refl (runitInv (unitObj B) ≫ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫ (((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ tailSplitMirror dR dP Q)))) =
      Iso.refl (runitInv (unitObj B) ≫ ((dR.coev ⊗ₘ dP.coev) ≫ ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ runitInv S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ lunit S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ tailSplitMirror dR dP Q))) ≪⊗≫ ((whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (slotSMirror dR dS dP M N) (tailSplitMirror dR dP Q)) ≪≫
        (whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (slotW2Mirror dR dS dP M N) (tailMergePMirror dR dP Q)) ≪≫
          whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (slotNMirror dR dS dP M N) (tailMergedMirror dR dP Q)))) ≪≫
        whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (slotW3Mirror dR dS dP M N) (tailMergePMirror dR dP Q).symm)) ≪⊗≫
        Iso.refl (runitInv (unitObj B) ≫ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫ (((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ tailSplitMirror dR dP Q)))) := by
    rw [coevMoveSMirror_slot, boxMoveNMirror_slot]
    ext
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Category.id_comp, Category.comp_id, Category.assoc]
    bicategory
  rw [hL, matchB3coreMirror, hR, ← Cattrace.Bicategory.exchangeIso (runitInv (unitObj B)) (slotNMirror dR dS dP M N) (tailMergePMirror dR dP Q),
    Iso.trans_assoc, Iso.trans_assoc, whiskerLeftIso₂_self_symm', Iso.trans_refl]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp,
    Category.comp_id, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

end Cattrace.ShadowDatum
