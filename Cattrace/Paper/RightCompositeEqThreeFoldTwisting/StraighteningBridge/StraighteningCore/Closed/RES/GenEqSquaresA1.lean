import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.GenEqTransport
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.GenEqErase

/-!
# (GEN_eq) step (C), kind 1 — transport squares, A side, part 1: `pentRnAStep1–15` (ABOVE, the slot in the window's right whisker, `transport_square_above`) and `pentRnAStep24–35` (BELOW, the slot a `whiskerLeftIso` layer, `transport_square_below`), with GEN's bookkeeping cells `esRAux4–11` as the landed `pentRnAAux1–8 (𝟙 X)` (`rfl`).

G1 hand RS, 2026-11-17 (node `lem_rcg_head_transport_squares`). Each square: `(pentRnAStep k (𝟙 X)).hom = eqToHom (rcgEraseA (k−1)) ≫ (rcgStep j).hom ≫ eqToHom (rcgEraseA k).symm`, by `simp only` with the generic lemmas of `GenEqTransport.lean` and Mathlib's projections (`data/c_head.json` of the RS sandbox for the pairing).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory RcrRES

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

theorem rcgAux_pentRnAAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAAux1 d M N P (𝟙 (A ⊗ d.dual)) = esRAux4 d M N P := rfl
theorem rcgAux_pentRnAAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAAux2 d M N P (𝟙 (A ⊗ d.dual)) = esRAux5 d M N P := rfl
theorem rcgAux_pentRnAAux3 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAAux3 d M N P (𝟙 (A ⊗ d.dual)) = esRAux6 d M N P := rfl
theorem rcgAux_pentRnAAux4 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAAux4 d M N P (𝟙 (A ⊗ d.dual)) = esRAux7 d M N P := rfl
theorem rcgAux_pentRnAAux5 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAAux5 d M N P (𝟙 (A ⊗ d.dual)) = esRAux8 d M N P := rfl

/-- ABOVE: `pentRnAStep1` at `Z := 𝟙 X` (SIGMA, Cc past N) is `rcgStep1` (SIGMA) up to the slot erasures of `A0` and `A1`. -/
theorem rcgSq_A1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep1 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA0 d M N P) ≫ (rcgStep1 d M N P).hom ≫ eqToHom (rcgEraseA1 d M N P).symm := by
  have hr : ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ 𝟙 (A ⊗ d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev : _ ⟶ _) = (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev := by
    simp only [Category.id_comp]
  simp only [pentRnAStep1, rcgStep1, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, whiskerRight_of_eq _ hr, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- ABOVE: `pentRnAStep2` at `Z := 𝟙 X` (SIGMA, Cc past Ca) is `rcgStep2` (SIGMA) up to the slot erasures of `A1` and `A2`. -/
theorem rcgSq_A2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep2 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA1 d M N P) ≫ (rcgStep2 d M N P).hom ≫ eqToHom (rcgEraseA2 d M N P).symm := by
  have hr : ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ 𝟙 (A ⊗ d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev : _ ⟶ _) = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev := by
    simp only [Category.id_comp]
  simp only [pentRnAStep2, rcgStep2, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, whiskerRight_of_eq _ hr, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- ABOVE: `pentRnAStep3` at `Z := 𝟙 X` (SIGMA, Cc past Eb) is `rcgStep3` (SIGMA) up to the slot erasures of `A2` and `A3`. -/
theorem rcgSq_A3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep3 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA2 d M N P) ≫ (rcgStep3 d M N P).hom ≫ eqToHom (rcgEraseA3 d M N P).symm := by
  have hr : ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ 𝟙 (A ⊗ d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev : _ ⟶ _) = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev := by
    simp only [Category.id_comp]
  simp only [pentRnAStep3, rcgStep3, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, whiskerRight_of_eq _ hr, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- ABOVE: `pentRnAStep4` at `Z := 𝟙 X` (BRAIDCROSS, Cc past bp) is `rcgStep4` (CAST_SIGMACROSS) up to the slot erasures of `A3` and `A4`. -/
theorem rcgSq_A4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep4 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA3 d M N P) ≫ (rcgStep4 d M N P).hom ≫ eqToHom (rcgEraseA4 d M N P).symm := by
  have hr : ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ 𝟙 (A ⊗ d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev : _ ⟶ _) = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev := by
    simp only [Category.id_comp]
  simp only [pentRnAStep4, rcgStep4, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, whiskerRight_of_eq _ hr, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- ABOVE: `pentRnAStep5` at `Z := 𝟙 X` (SIGMA, Cc past Ey past srcEmptyPast) is `rcgStep5` (SIGMA) up to the slot erasures of `A4` and `A5`. -/
theorem rcgSq_A5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep5 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA4 d M N P) ≫ (rcgStep5 d M N P).hom ≫ eqToHom (rcgEraseA5 d M N P).symm := by
  have hr : ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ 𝟙 (A ⊗ d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev : _ ⟶ _) = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev := by
    simp only [Category.id_comp]
  simp only [pentRnAStep5, rcgStep5, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, whiskerRight_of_eq _ hr, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- ABOVE: `pentRnAStep6` at `Z := 𝟙 X` (SIGMA, E8 past Ed) is `rcgStep6` (SIGMA) up to the slot erasures of `A5` and `A6`. -/
theorem rcgSq_A6 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep6 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA5 d M N P) ≫ (rcgStep6 d M N P).hom ≫ eqToHom (rcgEraseA6 d M N P).symm := by
  have hr : ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ 𝟙 (A ⊗ d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev : _ ⟶ _) = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev := by
    simp only [Category.id_comp]
  simp only [pentRnAStep6, rcgStep6, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, whiskerRight_of_eq _ hr, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- ABOVE: `pentRnAStep7` at `Z := 𝟙 X` (SIGMA, E8 past N) is `rcgStep7` (SIGMA) up to the slot erasures of `A6` and `A7`. -/
theorem rcgSq_A7 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep7 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA6 d M N P) ≫ (rcgStep7 d M N P).hom ≫ eqToHom (rcgEraseA7 d M N P).symm := by
  have hr : ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ 𝟙 (A ⊗ d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev : _ ⟶ _) = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev := by
    simp only [Category.id_comp]
  simp only [pentRnAStep7, rcgStep7, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, whiskerRight_of_eq _ hr, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- ABOVE: `pentRnAStep8` at `Z := 𝟙 X` (SIGMA, E8 past Ca) is `rcgStep8` (SIGMA) up to the slot erasures of `A7` and `A8`. -/
theorem rcgSq_A8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep8 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA7 d M N P) ≫ (rcgStep8 d M N P).hom ≫ eqToHom (rcgEraseA8 d M N P).symm := by
  have hr : ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ 𝟙 (A ⊗ d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev : _ ⟶ _) = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev := by
    simp only [Category.id_comp]
  simp only [pentRnAStep8, rcgStep8, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, whiskerRight_of_eq _ hr, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- ABOVE: `pentRnAStep9` at `Z := 𝟙 X` (SIGMA, E8 past Eb) is `rcgStep9` (SIGMA) up to the slot erasures of `A8` and `A9`. -/
theorem rcgSq_A9 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep9 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA8 d M N P) ≫ (rcgStep9 d M N P).hom ≫ eqToHom (rcgEraseA9 d M N P).symm := by
  have hr : ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ 𝟙 (A ⊗ d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev : _ ⟶ _) = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev := by
    simp only [Category.id_comp]
  simp only [pentRnAStep9, rcgStep9, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, whiskerRight_of_eq _ hr, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- ABOVE: `pentRnAStep10` at `Z := 𝟙 X` (BRAIDCROSS, E8 past bp) is `rcgStep10` (CAST_SIGMACROSS) up to the slot erasures of `A9` and `A10`. -/
theorem rcgSq_A10 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep10 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA9 d M N P) ≫ (rcgStep10 d M N P).hom ≫ eqToHom (rcgEraseA10 d M N P).symm := by
  have hr : ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ 𝟙 (A ⊗ d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev : _ ⟶ _) = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev := by
    simp only [Category.id_comp]
  simp only [pentRnAStep10, rcgStep10, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, whiskerRight_of_eq _ hr, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- ABOVE: `pentRnAStep11` at `Z := 𝟙 X` (SIGMA, E8 past Ey) is `rcgStep11` (SIGMA) up to the slot erasures of `A10` and `A11`. -/
theorem rcgSq_A11 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep11 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA10 d M N P) ≫ (rcgStep11 d M N P).hom ≫ eqToHom (rcgEraseA11 d M N P).symm := by
  have hr : ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ 𝟙 (A ⊗ d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev : _ ⟶ _) = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev := by
    simp only [Category.id_comp]
  simp only [pentRnAStep11, rcgStep11, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, whiskerRight_of_eq _ hr, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- ABOVE: `pentRnAStep12` at `Z := 𝟙 X` (SPELL, Ey) is `rcgStep12` (CAST) up to the slot erasures of `A11` and `A12`. -/
theorem rcgSq_A12 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep12 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA11 d M N P) ≫ (rcgStep12 d M N P).hom ≫ eqToHom (rcgEraseA12 d M N P).symm := by
  have hr : ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ 𝟙 (A ⊗ d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev : _ ⟶ _) = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev := by
    simp only [Category.id_comp]
  simp only [pentRnAStep12, rcgStep12, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, whiskerRight_of_eq _ hr, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, Category.assoc]

/-- ABOVE: `pentRnAStep13` at `Z := 𝟙 X` (SPELL, Eb) is `rcgStep13` (CAST) up to the slot erasures of `A12` and `A13`. -/
theorem rcgSq_A13 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep13 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA12 d M N P) ≫ (rcgStep13 d M N P).hom ≫ eqToHom (rcgEraseA13 d M N P).symm := by
  have hr : ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ 𝟙 (A ⊗ d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev : _ ⟶ _) = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev := by
    simp only [Category.id_comp]
  simp only [pentRnAStep13, rcgStep13, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, whiskerRight_of_eq _ hr, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, Category.assoc]

/-- ABOVE: `pentRnAStep14` at `Z := 𝟙 X` (BRAIDCROSS, Eb past bp) is `rcgStep14` (CAST) up to the slot erasures of `A13` and `A14`. -/
theorem rcgSq_A14 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep14 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA13 d M N P) ≫ (rcgStep14 d M N P).hom ≫ eqToHom (rcgEraseA14 d M N P).symm := by
  have hr : ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ 𝟙 (A ⊗ d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev : _ ⟶ _) = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev := by
    simp only [Category.id_comp]
  simp only [pentRnAStep14, rcgStep14, rcgAux_pentRnAAux1, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, whiskerRight_of_eq _ hr, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- ABOVE: `pentRnAStep15` at `Z := 𝟙 X` (JMOVE, Eb past jEy) is `rcgStep15` (CAST) up to the slot erasures of `A14` and `A15`. -/
theorem rcgSq_A15 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep15 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA14 d M N P) ≫ (rcgStep15 d M N P).hom ≫ eqToHom (rcgEraseA15 d M N P).symm := by
  have hr : ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ 𝟙 (A ⊗ d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev : _ ⟶ _) = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev := by
    simp only [Category.assoc, Category.id_comp]
  simp only [pentRnAStep15, rcgStep15, rcgAux_pentRnAAux2, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, whiskerRight_of_eq _ hr, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- BELOW: `pentRnAStep24` at `Z := 𝟙 X` (SIGMA, M past C2) is `rcgStep16` (SIGMA) up to the slot erasures of `A23` and `A24`. -/
theorem rcgSq_A24 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep24 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA23 d M N P) ≫ (rcgStep16 d M N P).hom ≫ eqToHom (rcgEraseA24 d M N P).symm := by
  simp only [pentRnAStep24, rcgStep16, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- BELOW: `pentRnAStep25` at `Z := 𝟙 X` (SIGMA, M past P) is `rcgStep17` (SIGMA) up to the slot erasures of `A24` and `A25`. -/
theorem rcgSq_A25 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep25 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA24 d M N P) ≫ (rcgStep17 d M N P).hom ≫ eqToHom (rcgEraseA25 d M N P).symm := by
  simp only [pentRnAStep25, rcgStep17, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- BELOW: `pentRnAStep26` at `Z := 𝟙 X` (SIGMA, M past Ed) is `rcgStep18` (SIGMA) up to the slot erasures of `A25` and `A26`. -/
theorem rcgSq_A26 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep26 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA25 d M N P) ≫ (rcgStep18 d M N P).hom ≫ eqToHom (rcgEraseA26 d M N P).symm := by
  simp only [pentRnAStep26, rcgStep18, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- BELOW: `pentRnAStep27` at `Z := 𝟙 X` (SIGMA, M past N) is `rcgStep19` (SIGMA) up to the slot erasures of `A26` and `A27`. -/
theorem rcgSq_A27 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep27 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA26 d M N P) ≫ (rcgStep19 d M N P).hom ≫ eqToHom (rcgEraseA27 d M N P).symm := by
  simp only [pentRnAStep27, rcgStep19, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- BELOW: `pentRnAStep28` at `Z := 𝟙 X` (SIGMA, M past Ca) is `rcgStep20` (SIGMA) up to the slot erasures of `A27` and `A28`. -/
theorem rcgSq_A28 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep28 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA27 d M N P) ≫ (rcgStep20 d M N P).hom ≫ eqToHom (rcgEraseA28 d M N P).symm := by
  simp only [pentRnAStep28, rcgStep20, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- BELOW: `pentRnAStep29` at `Z := 𝟙 X` (JMOVE, M past jEb) is `rcgStep21` (CAST_SIGMACROSS) up to the slot erasures of `A28` and `A29`. -/
theorem rcgSq_A29 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep29 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA28 d M N P) ≫ (rcgStep21 d M N P).hom ≫ eqToHom (rcgEraseA29 d M N P).symm := by
  simp only [pentRnAStep29, rcgStep21, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- BELOW: `pentRnAStep30` at `Z := 𝟙 X` (BRAIDCROSS, M past bp) is `rcgStep22` (CAST_SIGMACROSS) up to the slot erasures of `A29` and `A30`. -/
theorem rcgSq_A30 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep30 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA29 d M N P) ≫ (rcgStep22 d M N P).hom ≫ eqToHom (rcgEraseA30 d M N P).symm := by
  simp only [pentRnAStep30, rcgStep22, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- BELOW: `pentRnAStep31` at `Z := 𝟙 X` (JMOVE, M past jEy) is `rcgStep23` (CAST_SIGMACROSS) up to the slot erasures of `A30` and `A31`. -/
theorem rcgSq_A31 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep31 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA30 d M N P) ≫ (rcgStep23 d M N P).hom ≫ eqToHom (rcgEraseA31 d M N P).symm := by
  simp only [pentRnAStep31, rcgStep23, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- BELOW: `pentRnAStep32` at `Z := 𝟙 X` (SIGMA, N past Ca) is `rcgStep24` (SIGMA) up to the slot erasures of `A31` and `A32`. -/
theorem rcgSq_A32 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep32 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA31 d M N P) ≫ (rcgStep24 d M N P).hom ≫ eqToHom (rcgEraseA32 d M N P).symm := by
  simp only [pentRnAStep32, rcgStep24, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- BELOW: `pentRnAStep33` at `Z := 𝟙 X` (JMOVE, N past jEb) is `rcgStep25` (CAST) up to the slot erasures of `A32` and `A33`. -/
theorem rcgSq_A33 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep33 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA32 d M N P) ≫ (rcgStep25 d M N P).hom ≫ eqToHom (rcgEraseA33 d M N P).symm := by
  simp only [pentRnAStep33, rcgStep25, rcgAux_pentRnAAux3, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- BELOW: `pentRnAStep34` at `Z := 𝟙 X` (BRAIDCROSS, N past bp) is `rcgStep26` (CAST_SIGMACROSS) up to the slot erasures of `A33` and `A34`. -/
theorem rcgSq_A34 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep34 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA33 d M N P) ≫ (rcgStep26 d M N P).hom ≫ eqToHom (rcgEraseA34 d M N P).symm := by
  simp only [pentRnAStep34, rcgStep26, rcgAux_pentRnAAux4, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- BELOW: `pentRnAStep35` at `Z := 𝟙 X` (JMOVE, N past jEy) is `rcgStep27` (CAST_SIGMACROSS) up to the slot erasures of `A34` and `A35`. -/
theorem rcgSq_A35 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep35 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA34 d M N P) ≫ (rcgStep27 d M N P).hom ≫ eqToHom (rcgEraseA35 d M N P).symm := by
  simp only [pentRnAStep35, rcgStep27, rcgAux_pentRnAAux5, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

end TwoDualizableData

end Cattrace
