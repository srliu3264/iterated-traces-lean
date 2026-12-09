import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortTopUpperLevelsB3Slot

/-!
# Sorting the upper top opening, Part B3b°: `coevMoveSMirror`, `boxMoveNMirror` and `boxMoveQMirror`'s `splitP°` in slot form

Part of `lem_three_block_openings_sort_top_upper_levels` (G3 hand MF, for G2): the MIRROR of MS's landed `ThreeBlockOpeningsSortTopLevelsB3b`
(md5 605eee68). bc's two level isomorphisms are their slot cells (`SortTopUpperLevelsB3Slot`) whiskered by the P-closing tail, the merge of the
tail (`tailMergePMirror`) under the slot word; the first cell of `boxMoveQMirror` is `tailMergePMirror⁻¹` under `slotW3Mirror`. The proofs are
MS's: `rw` the `_eq` of `SortTopUpperLevels`, `ext`, `simp only` the hom forms, `bicategory`. Every cell genuine.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P) (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- `coevMoveSMirror` in slot form: `slotSMirror` whiskered by the split P-closing tail, then `mergeP°` (`tailMergePMirror`) under the slot word
`slotW2Mirror`. Mirror of `coevMoveS_slot`. -/
theorem coevMoveSMirror_slot :
    coevMoveSMirror dR dS dP M N Q =
      Iso.refl _ ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (slotSMirror dR dS dP M N) (tailSplitMirror dR dP Q)) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (slotW2Mirror dR dS dP M N) (tailMergePMirror dR dP Q)) ≪⊗≫
      Iso.refl _ := by
  rw [coevMoveSMirror_eq]
  ext
  simp only [slotSMirror, tailMergePMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp, Category.comp_id,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- `boxMoveNMirror` in slot form: `slotNMirror` whiskered by the merged P-closing tail. Mirror of `boxMoveN_slot`. -/
theorem boxMoveNMirror_slot :
    boxMoveNMirror dR dS dP M N Q =
      Iso.refl _ ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (slotNMirror dR dS dP M N) (tailMergedMirror dR dP Q)) ≪⊗≫ Iso.refl _ := by
  rw [boxMoveNMirror_eq]
  ext
  simp only [slotNMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp, Category.comp_id,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- The first cell of `boxMoveQMirror` (`boxMoveQMirror_eq`, the P-closing word split) in slot form: `tailMergePMirror⁻¹` under the slot word
`slotW3Mirror`. Mirror of `boxMoveQ_splitP_slot`. -/
theorem boxMoveQMirror_splitP_slot :
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)) (whiskerLeftIso ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso (assoc dR.dual P (dP.dual ⊗ P)) (whiskerRightIso ((tensorLeftComp₃ dR.dual (assocInv P dP.dual P) (dP.ev ⊗ₘ 𝟙 P) (lunit P)).symm) ((𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)))))))) =
      Iso.refl _ ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (slotW3Mirror dR dS dP M N) (tailMergePMirror dR dP Q).symm) ≪⊗≫ Iso.refl _ := by
  ext
  simp only [tailMergePMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, Iso.trans_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.id_comp, Category.comp_id,
    Category.assoc, whiskerLeft_comp]
  bicategory

end Cattrace.ShadowDatum
