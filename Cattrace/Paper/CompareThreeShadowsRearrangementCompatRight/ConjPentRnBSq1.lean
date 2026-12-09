import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjPentRnBOpens1
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiConjShapes
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegLTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms

/-!
# `rcR_conjPentRnB`, the pass squares (G1 hand CRB for G3 RESIDUE_R, 2026-10-31; SCOPE_CONJ.md §2–3)

One square per step of the slotted route `pentRnB d M N P (d.coevDual ≫ d.coev)`: `step_k ≪≫ open_k = open_{k-1} ≪≫ opened step(s)`.
The 13 passive steps (the slot before the step's window; the opened cell is the slotted cell under one more `whiskerLeftIso`) are
`xlc_passBefore12` (XiConjShapes) read with `σ := slotSinkSrc d.coevDual d.coev _` as the opening of the slot letter and `η` the step on the
rest, under the `xlc_wl_sq` tower of the letters before the slot. The two slot-pass steps (8: `E*_y` past `Z₀`, 10: `E*_b` past `Z₀`) against
the opened pairs (8, 9) and (11, 12) are the landed `slotPast_sinkSrc` (SlotUnitForms) whiskered by the rest of the word.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- `slotPast_sinkSrc` read backwards: the slot's inverse pass then the opening after equals the opening before then the two inverse passes. -/
theorem rcR_conjPentRnB_slotPass_symm {y₁ y₂ R R' : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S : unitObj B ⟶ y₁ ⊗ y₂) (G : R ⟶ R') :
    (slotPast (F ≫ S) G).symm ≪≫ whiskerLeftIso (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ G)) (slotSinkSrc F S R') =
      whiskerRightIso (slotSinkSrc F S R) (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ G)) ≪≫ (α_ _ _ _ ≪≫ whiskerLeftIso _ (srcBottomPast S G).symm ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast F G).symm _ ≪≫ α_ _ _ _) := by
  have E := slotPast_sinkSrc F S G
  ext
  have h := congrArg Iso.hom E
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at h ⊢
  rw [Iso.inv_comp_eq, reassoc_of% h]
  simp

/-- The slot-pass square inside the word: the slot's inverse pass whiskered by the rest of the word, against the two inverse passes of
the opened pair `C*_7`, `C_1`, with the rung casts (the openings) before and after. -/
theorem rcR_conjPentRnB_slotPassSq {y₁ y₂ R R' T : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S : unitObj B ⟶ y₁ ⊗ y₂) (G : R ⟶ R')
    (rest : y₁ ⊗ (y₂ ⊗ R') ⟶ T) :
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (slotPast (F ≫ S) G).symm rest ≪≫ α_ _ _ _) ≪≫
        whiskerLeftIso (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ G)) (whiskerRightIso (slotSinkSrc F S R') rest ≪≫ α_ _ _ _) =
      (whiskerRightIso (slotSinkSrc F S R) ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ G)) ≫ rest) ≪≫ α_ _ _ _) ≪≫
        (whiskerLeftIso (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R)
            ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast S G).symm rest ≪≫ α_ _ _ _) ≪≫
          ((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast F G).symm ((lunitInv R' ≫ (S ⊗ₘ 𝟙 R') ≫ assoc y₁ y₂ R') ≫ rest) ≪≫
            α_ _ _ _)) := by
  have h := congrArg Iso.hom (rcR_conjPentRnB_slotPass_symm F S G)
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at h
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp]
  rw [← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc, h]
  simp only [comp_whiskerRight, Category.assoc]
  bicategory

variable (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- Square 1 (passive; the slot at letter 2). -/
theorem rcR_conjPentRnBSq_1 : pentRnBStep1 d M N P (d.coevDual ≫ d.coev) ≪≫ rcR_conjPentRnBOpen_1 d M N P =
    rcR_conjPentRnBOpen_0 d M N P ≪≫ rcRpentRnBOpStep1 d M N P := by
  unfold pentRnBStep1 rcRpentRnBOpStep1 rcR_conjPentRnBOpen_1 rcR_conjPentRnBOpen_0
  exact (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore12 _ _))).symm

/-- Square 2 (passive; the slot at letter 2). -/
theorem rcR_conjPentRnBSq_2 : pentRnBStep2 d M N P (d.coevDual ≫ d.coev) ≪≫ rcR_conjPentRnBOpen_2 d M N P =
    rcR_conjPentRnBOpen_1 d M N P ≪≫ rcRpentRnBOpStep2 d M N P := by
  unfold pentRnBStep2 rcRpentRnBOpStep2 rcR_conjPentRnBOpen_2 rcR_conjPentRnBOpen_1
  exact (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore12 _ _))).symm

/-- Square 3 (passive; the slot at letter 2). -/
theorem rcR_conjPentRnBSq_3 : pentRnBStep3 d M N P (d.coevDual ≫ d.coev) ≪≫ rcR_conjPentRnBOpen_3 d M N P =
    rcR_conjPentRnBOpen_2 d M N P ≪≫ rcRpentRnBOpStep3 d M N P := by
  unfold pentRnBStep3 rcRpentRnBOpStep3 rcR_conjPentRnBOpen_3 rcR_conjPentRnBOpen_2
  exact (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore12 _ _))).symm

/-- Square 4 (passive; the slot at letter 2). -/
theorem rcR_conjPentRnBSq_4 : pentRnBStep4 d M N P (d.coevDual ≫ d.coev) ≪≫ rcR_conjPentRnBOpen_4 d M N P =
    rcR_conjPentRnBOpen_3 d M N P ≪≫ rcRpentRnBOpStep4 d M N P := by
  unfold pentRnBStep4 rcRpentRnBOpStep4 rcR_conjPentRnBOpen_4 rcR_conjPentRnBOpen_3
  exact (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore12 _ _))).symm

/-- Square 5 (passive; the slot at letter 2). -/
theorem rcR_conjPentRnBSq_5 : pentRnBStep5 d M N P (d.coevDual ≫ d.coev) ≪≫ rcR_conjPentRnBOpen_5 d M N P =
    rcR_conjPentRnBOpen_4 d M N P ≪≫ rcRpentRnBOpStep5 d M N P := by
  unfold pentRnBStep5 rcRpentRnBOpStep5 rcR_conjPentRnBOpen_5 rcR_conjPentRnBOpen_4
  exact (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore12 _ _))).symm

/-- Square 6 (passive; the slot at letter 2). -/
theorem rcR_conjPentRnBSq_6 : pentRnBStep6 d M N P (d.coevDual ≫ d.coev) ≪≫ rcR_conjPentRnBOpen_6 d M N P =
    rcR_conjPentRnBOpen_5 d M N P ≪≫ rcRpentRnBOpStep6 d M N P := by
  unfold pentRnBStep6 rcRpentRnBOpStep6 rcR_conjPentRnBOpen_6 rcR_conjPentRnBOpen_5
  exact (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore12 _ _))).symm

/-- Square 7 (passive; the slot at letter 2). -/
theorem rcR_conjPentRnBSq_7 : pentRnBStep7 d M N P (d.coevDual ≫ d.coev) ≪≫ rcR_conjPentRnBOpen_7 d M N P =
    rcR_conjPentRnBOpen_6 d M N P ≪≫ rcRpentRnBOpStep7 d M N P := by
  unfold pentRnBStep7 rcRpentRnBOpStep7 rcR_conjPentRnBOpen_7 rcR_conjPentRnBOpen_6
  exact (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore12 _ _))).symm

/-- Square 8 (slot pass: `E*_y` past `Z₀` against the opened steps 8, 9: the two inverse passes). -/
theorem rcR_conjPentRnBSq_8 : pentRnBStep8 d M N P (d.coevDual ≫ d.coev) ≪≫ rcR_conjPentRnBOpen_8 d M N P =
    rcR_conjPentRnBOpen_7 d M N P ≪≫ (rcRpentRnBOpStep8 d M N P ≪≫ rcRpentRnBOpStep9 d M N P) := by
  unfold pentRnBStep8 rcRpentRnBOpStep8 rcRpentRnBOpStep9 rcR_conjPentRnBOpen_8 rcR_conjPentRnBOpen_7
  conv_rhs => arg 2; rw [← whiskerLeftIso_trans', ← whiskerLeftIso_trans']
  exact xlc_wl_sq _ (xlc_wl_sq _ (rcR_conjPentRnB_slotPassSq (B := B) d.coevDual d.coev _ _))

/-- Square 9 (passive; the slot at letter 3). -/
theorem rcR_conjPentRnBSq_9 : pentRnBStep9 d M N P (d.coevDual ≫ d.coev) ≪≫ rcR_conjPentRnBOpen_9 d M N P =
    rcR_conjPentRnBOpen_8 d M N P ≪≫ rcRpentRnBOpStep10 d M N P := by
  unfold pentRnBStep9 rcRpentRnBOpStep10 rcR_conjPentRnBOpen_9 rcR_conjPentRnBOpen_8
  exact (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore12 _ _)))).symm

/-- Square 10 (slot pass: `E*_b` past `Z₀` against the opened steps 11, 12: the two inverse passes). -/
theorem rcR_conjPentRnBSq_10 : pentRnBStep10 d M N P (d.coevDual ≫ d.coev) ≪≫ rcR_conjPentRnBOpen_10 d M N P =
    rcR_conjPentRnBOpen_9 d M N P ≪≫ (rcRpentRnBOpStep11 d M N P ≪≫ rcRpentRnBOpStep12 d M N P) := by
  unfold pentRnBStep10 rcRpentRnBOpStep11 rcRpentRnBOpStep12 rcR_conjPentRnBOpen_10 rcR_conjPentRnBOpen_9
  conv_rhs => arg 2; rw [← whiskerLeftIso_trans', ← whiskerLeftIso_trans', ← whiskerLeftIso_trans']
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (rcR_conjPentRnB_slotPassSq (B := B) d.coevDual d.coev _ _)))

/-- Square 11 (passive; the slot at letter 4). -/
theorem rcR_conjPentRnBSq_11 : pentRnBStep11 d M N P (d.coevDual ≫ d.coev) ≪≫ rcR_conjPentRnBOpen_11 d M N P =
    rcR_conjPentRnBOpen_10 d M N P ≪≫ rcRpentRnBOpStep13 d M N P := by
  unfold pentRnBStep11 rcRpentRnBOpStep13 rcR_conjPentRnBOpen_11 rcR_conjPentRnBOpen_10
  exact (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore12 _ _))))).symm

/-- Square 12 (passive; the slot at letter 4). -/
theorem rcR_conjPentRnBSq_12 : pentRnBStep12 d M N P (d.coevDual ≫ d.coev) ≪≫ rcR_conjPentRnBOpen_12 d M N P =
    rcR_conjPentRnBOpen_11 d M N P ≪≫ rcRpentRnBOpStep14 d M N P := by
  unfold pentRnBStep12 rcRpentRnBOpStep14 rcR_conjPentRnBOpen_12 rcR_conjPentRnBOpen_11
  exact (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore12 _ _))))).symm

/-- Square 13 (passive; the slot at letter 4). -/
theorem rcR_conjPentRnBSq_13 : pentRnBStep13 d M N P (d.coevDual ≫ d.coev) ≪≫ rcR_conjPentRnBOpen_13 d M N P =
    rcR_conjPentRnBOpen_12 d M N P ≪≫ rcRpentRnBOpStep15 d M N P := by
  unfold pentRnBStep13 rcRpentRnBOpStep15 rcR_conjPentRnBOpen_13 rcR_conjPentRnBOpen_12
  exact (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore12 _ _))))).symm

/-- Square 14 (passive; the slot at letter 4). -/
theorem rcR_conjPentRnBSq_14 : pentRnBStep14 d M N P (d.coevDual ≫ d.coev) ≪≫ rcR_conjPentRnBOpen_14 d M N P =
    rcR_conjPentRnBOpen_13 d M N P ≪≫ rcRpentRnBOpStep16 d M N P := by
  unfold pentRnBStep14 rcRpentRnBOpStep16 rcR_conjPentRnBOpen_14 rcR_conjPentRnBOpen_13
  exact (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore12 _ _))))).symm

/-- Square 15 (passive; the slot at letter 4). -/
theorem rcR_conjPentRnBSq_15 : pentRnBStep15 d M N P (d.coevDual ≫ d.coev) ≪≫ rcR_conjPentRnBOpen_15 d M N P =
    rcR_conjPentRnBOpen_14 d M N P ≪≫ rcRpentRnBOpStep17 d M N P := by
  unfold pentRnBStep15 rcRpentRnBOpStep17 rcR_conjPentRnBOpen_15 rcR_conjPentRnBOpen_14
  exact (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore12 _ _))))).symm


end

end TwoDualizableData

end Cattrace
