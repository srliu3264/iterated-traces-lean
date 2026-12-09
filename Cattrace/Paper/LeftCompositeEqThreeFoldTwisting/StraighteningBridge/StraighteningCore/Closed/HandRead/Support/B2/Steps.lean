import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.B2.Frame

/-!
# Row B2: `hsBStep4`, `hsBStep5`, `hsBHandStep3` in the frame (the `Word.transport` cells by `rfl`)

From the G4 sandbox file `proofs/b2/B2.lean.in`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedVariables false

noncomputable section

set_option linter.unusedSimpArgs false

theorem hsBAux2_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsBAux2 d M N P = (α_ _ _ _).symm ≪≫ whiskerRightIso (assocInvNat M (𝟙 d.dual) (𝟙 A ⊗ₘ 𝟙 d.dual)) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (braidNat (M ⊗ₘ 𝟙 d.dual) (𝟙 A ⊗ₘ 𝟙 d.dual)) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (assocNat (𝟙 A) (𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm := rfl
theorem hsGenBoxesAux1_eq (d : TwoDualizableData A) (M N : A ⟶ A) :
    hsGenBoxesAux1 A d.dual A d.dual M N = (α_ _ _ _).symm ≪≫ whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso (assocInvNat M (𝟙 d.dual) (𝟙 A ⊗ₘ 𝟙 d.dual)) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (braidNat (M ⊗ₘ 𝟙 d.dual) (𝟙 A ⊗ₘ 𝟙 d.dual)) ≪≫ (α_ _ _ _).symm) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (assocNat (𝟙 A) (𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)) ≪≫ (α_ _ _ _).symm := rfl
theorem hsBAux3_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsBAux3 d M N P = (α_ _ _ _).symm ≪≫ whiskerRightIso (assocInvNat (𝟙 A) (𝟙 d.dual) (N ⊗ₘ 𝟙 d.dual)) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (braidNat (𝟙 A ⊗ₘ 𝟙 d.dual) (N ⊗ₘ 𝟙 d.dual)) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (assocNat N (𝟙 d.dual) (𝟙 A ⊗ₘ 𝟙 d.dual)) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm := rfl
theorem hsGenBoxesAux2_eq (d : TwoDualizableData A) (M N : A ⟶ A) :
    hsGenBoxesAux2 A d.dual A d.dual M N = (α_ _ _ _).symm ≪≫ whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso (assocInvNat (𝟙 A) (𝟙 d.dual) (N ⊗ₘ 𝟙 d.dual)) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (braidNat (𝟙 A ⊗ₘ 𝟙 d.dual) (N ⊗ₘ 𝟙 d.dual)) ≪≫ (α_ _ _ _).symm) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (assocNat N (𝟙 d.dual) (𝟙 A ⊗ₘ 𝟙 d.dual)) ≪≫ (α_ _ _ _).symm := rfl

set_option maxHeartbeats 3200000 in
theorem hsBStep4_homB2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsBStep4 d M N P).hom = 𝟙 _ ⊗≫ hsB2PreE d M N P ◁ ((hsGenBoxesStep1 A d.dual A d.dual M N).hom ▷ hsB2SufE d) ⊗≫ 𝟙 _ := by
  rw [hsBStep4, hsGenBoxesStep1, hsBAux2_eq, hsGenBoxesAux1_eq]
  simp only [bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

set_option maxHeartbeats 3200000 in
theorem hsBStep5_homB2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsBStep5 d M N P).hom = 𝟙 _ ⊗≫ hsB2PreE d M N P ◁ ((hsGenBoxesStep2 A d.dual A d.dual M N).hom ▷ hsB2SufE d) ⊗≫ 𝟙 _ := by
  rw [hsBStep5, hsGenBoxesStep2, hsBAux3_eq, hsGenBoxesAux2_eq]
  simp only [bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

theorem hsBHandStep3_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsBHandStep3 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _
      (((α_ _ _ _).symm ≪≫ whiskerRightIso (braidNat (M ⊗ₘ 𝟙 d.dual) (N ⊗ₘ 𝟙 d.dual)).symm _ ≪≫ α_ _ _ _)))))) := rfl

theorem hsBHandStep3_homB2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsBHandStep3 d M N P).hom = 𝟙 _ ⊗≫ hsB2HandPre d M N P ◁ ((braidNat (M ⊗ₘ 𝟙 d.dual) (N ⊗ₘ 𝟙 d.dual)).inv ▷ hsB2HandSuf d) ⊗≫ 𝟙 _ := by
  rw [hsBHandStep3_eq]
  simp only [bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

end

end TwoDualizableData

end Cattrace
