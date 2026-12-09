import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.GenEqTransport
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.GenEqErase

/-!
# (GEN_eq) step (C), kind 1 — transport squares, B side: the landed `pentRnBStep15…1` read backwards (`.inv`) against `rcgStep52–64` (all BELOW, `transport_square_below`; the `.symm` sits inside GEN's cell and outside the landed one, as in parts 3–6), GEN's `rcgNBAux3–6` as the landed `pentRnBAux1–4 (𝟙 X)` (`rfl`), and the 65th pair `pentRNA_eq_NB (𝟙 X)` ↔ `rcgStep51` (by definition).

G1 hand RS, 2026-11-17 (node `lem_rcg_head_transport_squares`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory RcrRES

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

theorem rcgAux_pentRnBAux4 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnBAux4 d M N P (𝟙 (A ⊗ d.dual)) = rcgNBAux4 d M N P := rfl
theorem rcgAux_pentRnBAux3 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnBAux3 d M N P (𝟙 (A ⊗ d.dual)) = rcgNBAux3 d M N P := rfl
theorem rcgAux_pentRnBAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnBAux2 d M N P (𝟙 (A ⊗ d.dual)) = rcgNBAux5 d M N P := rfl
theorem rcgAux_pentRnBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnBAux1 d M N P (𝟙 (A ⊗ d.dual)) = rcgNBAux6 d M N P := rfl

/-- BELOW: `pentRnBStep15⁻¹` at `Z := 𝟙 X` (JMOVE, P past G2a) is `rcgStep52` (CAST) up to the slot erasures of `B15` and `B14`. -/
theorem rcgSq_B15 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnBStep15 d M N P (𝟙 (A ⊗ d.dual))).inv = eqToHom (rcgEraseB15 d M N P) ≫ (rcgStep52 d M N P).hom ≫ eqToHom (rcgEraseB14 d M N P).symm := by
  simp only [pentRnBStep15, rcgStep52, rcgAux_pentRnBAux4, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.trans_inv, Iso.symm_inv, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- BELOW: `pentRnBStep14⁻¹` at `Z := 𝟙 X` (JMOVE, P past G2b) is `rcgStep53` (CAST) up to the slot erasures of `B14` and `B13`. -/
theorem rcgSq_B14 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnBStep14 d M N P (𝟙 (A ⊗ d.dual))).inv = eqToHom (rcgEraseB14 d M N P) ≫ (rcgStep53 d M N P).hom ≫ eqToHom (rcgEraseB13 d M N P).symm := by
  simp only [pentRnBStep14, rcgStep53, rcgAux_pentRnBAux3, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.trans_inv, Iso.symm_inv, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- BELOW: `pentRnBStep13⁻¹` at `Z := 𝟙 X` (JMOVE, P past G1) is `rcgStep54` (CAST_SIGMACROSS) up to the slot erasures of `B13` and `B12`. -/
theorem rcgSq_B13 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnBStep13 d M N P (𝟙 (A ⊗ d.dual))).inv = eqToHom (rcgEraseB13 d M N P) ≫ (rcgStep54 d M N P).hom ≫ eqToHom (rcgEraseB12 d M N P).symm := by
  simp only [pentRnBStep13, rcgStep54, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- BELOW: `pentRnBStep12⁻¹` at `Z := 𝟙 X` (SIGMA, P past E6) is `rcgStep55` (SIGMA) up to the slot erasures of `B12` and `B11`. -/
theorem rcgSq_B12 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnBStep12 d M N P (𝟙 (A ⊗ d.dual))).inv = eqToHom (rcgEraseB12 d M N P) ≫ (rcgStep55 d M N P).hom ≫ eqToHom (rcgEraseB11 d M N P).symm := by
  simp only [pentRnBStep12, rcgStep55, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- BELOW: `pentRnBStep11⁻¹` at `Z := 𝟙 X` (SIGMA, P past Ed) is `rcgStep56` (SIGMA) up to the slot erasures of `B11` and `B10`. -/
theorem rcgSq_B11 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnBStep11 d M N P (𝟙 (A ⊗ d.dual))).inv = eqToHom (rcgEraseB11 d M N P) ≫ (rcgStep56 d M N P).hom ≫ eqToHom (rcgEraseB10 d M N P).symm := by
  simp only [pentRnBStep11, rcgStep56, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- BELOW: `pentRnBStep9⁻¹` at `Z := 𝟙 X` (SIGMA, Eb past M) is `rcgStep57` (SIGMA) up to the slot erasures of `B9` and `B8`. -/
theorem rcgSq_B9 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnBStep9 d M N P (𝟙 (A ⊗ d.dual))).inv = eqToHom (rcgEraseB9 d M N P) ≫ (rcgStep57 d M N P).hom ≫ eqToHom (rcgEraseB8 d M N P).symm := by
  simp only [pentRnBStep9, rcgStep57, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- BELOW: `pentRnBStep7⁻¹` at `Z := 𝟙 X` (SIGMA, Ey past M) is `rcgStep58` (SIGMA) up to the slot erasures of `B7` and `B6`. -/
theorem rcgSq_B7 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnBStep7 d M N P (𝟙 (A ⊗ d.dual))).inv = eqToHom (rcgEraseB7 d M N P) ≫ (rcgStep58 d M N P).hom ≫ eqToHom (rcgEraseB6 d M N P).symm := by
  simp only [pentRnBStep7, rcgStep58, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- BELOW: `pentRnBStep6⁻¹` at `Z := 𝟙 X` (SIGMA, Ey past Eb) is `rcgStep59` (SIGMA) up to the slot erasures of `B6` and `B5`. -/
theorem rcgSq_B6 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnBStep6 d M N P (𝟙 (A ⊗ d.dual))).inv = eqToHom (rcgEraseB6 d M N P) ≫ (rcgStep59 d M N P).hom ≫ eqToHom (rcgEraseB5 d M N P).symm := by
  simp only [pentRnBStep6, rcgStep59, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.trans_inv, Iso.symm_inv, tlComp₂₂_symm, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- BELOW: `pentRnBStep5⁻¹` at `Z := 𝟙 X` (SIGMA, Ey past N) is `rcgStep60` (SIGMA) up to the slot erasures of `B5` and `B4`. -/
theorem rcgSq_B5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnBStep5 d M N P (𝟙 (A ⊗ d.dual))).inv = eqToHom (rcgEraseB5 d M N P) ≫ (rcgStep60 d M N P).hom ≫ eqToHom (rcgEraseB4 d M N P).symm := by
  simp only [pentRnBStep5, rcgStep60, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.trans_inv, Iso.symm_inv, tlComp₂₂_symm, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- BELOW: `pentRnBStep4⁻¹` at `Z := 𝟙 X` (JMOVE, Ey past G2a) is `rcgStep61` (CAST_SIGMACROSS) up to the slot erasures of `B4` and `B3`. -/
theorem rcgSq_B4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnBStep4 d M N P (𝟙 (A ⊗ d.dual))).inv = eqToHom (rcgEraseB4 d M N P) ≫ (rcgStep61 d M N P).hom ≫ eqToHom (rcgEraseB3 d M N P).symm := by
  simp only [pentRnBStep4, rcgStep61, rcgAux_pentRnBAux2, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- BELOW: `pentRnBStep3⁻¹` at `Z := 𝟙 X` (JMOVE, Ey past G2b) is `rcgStep62` (CAST_SIGMACROSS) up to the slot erasures of `B3` and `B2`. -/
theorem rcgSq_B3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnBStep3 d M N P (𝟙 (A ⊗ d.dual))).inv = eqToHom (rcgEraseB3 d M N P) ≫ (rcgStep62 d M N P).hom ≫ eqToHom (rcgEraseB2 d M N P).symm := by
  simp only [pentRnBStep3, rcgStep62, rcgAux_pentRnBAux1, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- BELOW: `pentRnBStep2⁻¹` at `Z := 𝟙 X` (JMOVE, Ey past G1) is `rcgStep63` (CAST_SIGMACROSS) up to the slot erasures of `B2` and `B1`. -/
theorem rcgSq_B2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnBStep2 d M N P (𝟙 (A ⊗ d.dual))).inv = eqToHom (rcgEraseB2 d M N P) ≫ (rcgStep63 d M N P).hom ≫ eqToHom (rcgEraseB1 d M N P).symm := by
  simp only [pentRnBStep2, rcgStep63, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.trans_inv, Iso.symm_inv, tlComp₂₂_symm, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- BELOW: `pentRnBStep1⁻¹` at `Z := 𝟙 X` (SIGMA, Ey past E6) is `rcgStep64` (SIGMA) up to the slot erasures of `B1` and `B0`. -/
theorem rcgSq_B1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnBStep1 d M N P (𝟙 (A ⊗ d.dual))).inv = eqToHom (rcgEraseB1 d M N P) ≫ (rcgStep64 d M N P).hom ≫ eqToHom (rcgEraseB0 d M N P).symm := by
  simp only [pentRnBStep1, rcgStep64, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.trans_inv, Iso.symm_inv, tlComp₂₂_symm, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- The 65th pair, BY DEFINITION: `rcgStep51 = rcgBetaA = eqToIso _ ≪≫ pentRNA_eq_NB (𝟙 X) ≪≫ eqToIso _` (WholeCells.lean), so the landed braid
comparison at the unit slot is GEN's step 51 up to the erasures of `pentRnAWord58` and `pentRnBWord15`. -/
theorem rcgSq_mid (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRNA_eq_NB d M N P (𝟙 (A ⊗ d.dual))).hom =
      eqToHom (rcgEraseA58 d M N P) ≫ (rcgStep51 d M N P).hom ≫ eqToHom (rcgEraseB15 d M N P).symm := by
  simp only [rcgStep51, rcgBetaA, Iso.trans_hom, eqToIso.hom, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
    Category.comp_id, Category.assoc]

end TwoDualizableData

end Cattrace
