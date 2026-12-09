import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpeningsSortTopLevelsB3Slot

/-!
# Sorting the top opening, Part B3b: bc's `coevMoveS`, `boxMoveN` and `boxMoveQ`'s first cell in slot form (hand MS)

The three level cells regrouped as "a slot cell ▷ the P-closing tail" under `L•_I`: `coevMoveS` is `slotS` whiskered by the split tail and
then bc's `mergeP` under the slot (`tailMergeP`), `boxMoveN` is `slotN` whiskered by the merged tail, and the first cell of `boxMoveQ`
(`splitP`) is `tailMergeP⁻¹` under the slot word `slotW3`. Each is `X_eq` (`ThreeBlockOpeningsSortTopLevels`) and the coherence of the
whisker nestings (`bicategory`): no cell is changed, only regrouped. With these, B3 reduces to the slot identity of Part B3a by one whisker
exchange (`tailMergeP` past `slotN`) and the cancellation `tailMergeP ≫ tailMergeP⁻¹`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P) (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- `coevMoveS` in slot form: `slotS` whiskered by the split P-closing tail, then `mergeP` (`tailMergeP`) under the slot word `slotW2`. -/
theorem coevMoveS_slot :
    coevMoveS dR dS dP M N Q =
      Iso.refl _ ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (slotS dR dS dP M N) (tailSplit dR dP Q)) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (slotW2 dR dS dP M N) (tailMergeP dR dP Q)) ≪⊗≫
      Iso.refl _ := by
  rw [coevMoveS_eq]
  ext
  simp only [slotS, tailMergeP, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp, Category.comp_id,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- `boxMoveN` in slot form: `slotN` whiskered by the merged P-closing tail. -/
theorem boxMoveN_slot :
    boxMoveN dR dS dP M N Q =
      Iso.refl _ ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (slotN dR dS dP M N) (tailMerged dR dP Q)) ≪⊗≫ Iso.refl _ := by
  rw [boxMoveN_eq]
  ext
  simp only [slotN, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp, Category.comp_id,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- The first cell of `boxMoveQ` (`boxMoveQ_eq`, the P-closing word split) in slot form: `tailMergeP⁻¹` under the slot word `slotW3`. -/
theorem boxMoveQ_splitP_slot :
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual)) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso (assocInv (P ⊗ dP.dual) P dR.dual) (whiskerRightIso ((tensorRightComp₃ (assoc P dP.dual P) (𝟙 P ⊗ₘ dP.ev) (runit P) dR.dual).symm) ((Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))))))) =
      Iso.refl _ ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (slotW3 dR dS dP M N) (tailMergeP dR dP Q).symm) ≪⊗≫ Iso.refl _ := by
  ext
  simp only [tailMergeP, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, Iso.trans_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.id_comp, Category.comp_id,
    Category.assoc, whiskerLeft_comp]
  bicategory

end Cattrace.ShadowDatum
