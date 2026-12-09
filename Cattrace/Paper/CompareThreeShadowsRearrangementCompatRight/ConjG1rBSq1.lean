import Cattrace.Paper.ThreeFoldTwistingGamma1SlotR.StageB2
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rBSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.OpenF
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.RhoBOpen
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjShapesR
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# `ConjG1rBSq1`: the passive squares of `rcR_conjG1rB` (G3 RESIDUE_R, 2026-10-31; SCOPE_CONJ.md §3–4)

Each square: the landed step `g1rBStep k d M N P (pentRZ0 d)` is conjugate (by casts) to the replayed step on the opened words — the same
brick, the content `pentRZ0 d = b ≫ E_6 ≫ E*_y ≫ b'` written as one letter on the left and as four on the right (`rcR_cjB_Zeq1/3`: the
F-form letter equals its four opened events, by `openSlotFour`'s 1-cell equation). Steps 1–9 and 11–14 (10 is the slot pass, `ConjG1rBSq3`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The content's F-form letter under the strand `A` (words 0–9) equals its four opened events. -/
theorem rcR_cjB_Zeq1 (d : TwoDualizableData A) :
    (𝟙 A ⊗ₘ (assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A)) ≫ (pentRZ0 d ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ assoc A d.dual (d.dual ⊗ (d.dual ⊗ A)))) =
    ((𝟙 A ⊗ₘ (((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ assoc d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A)))))))) := by
  have h := (rcR_cj_isCast_openSlotFour (braid A d.dual) d.ev d.evDual (braid d.dual A) (d.dual ⊗ (d.dual ⊗ A))).choose
  simp only [pentRZ0]; refine (congrArg (fun x => 𝟙 A ⊗ₘ x) h).trans ?_; simp only [id_tensorHom_comp, Category.assoc]

/-- The content's F-form letter under the strands `A, d*, A` (words 10–22) equals its four opened events. -/
theorem rcR_cjB_Zeq3 (d : TwoDualizableData A) :
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A)) ≫ (pentRZ0 d ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ assoc A d.dual (d.dual ⊗ (d.dual ⊗ A)))))) =
    ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A))))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ assoc d.dual A (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A)))))))))) := by
  have h := (rcR_cj_isCast_openSlotFour (braid A d.dual) d.ev d.evDual (braid d.dual A) (d.dual ⊗ (d.dual ⊗ A))).choose
  simp only [pentRZ0]; refine (congrArg (fun x => 𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ x))) h).trans ?_; simp only [id_tensorHom_comp, Category.assoc]

set_option maxHeartbeats 2000000 in
/-- The opening of the start word is a cast. -/
theorem rcR_cjB_isCast_openB0 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcR_openB0 d M N P) := by
  unfold rcR_openB0; kit_closure

set_option maxHeartbeats 2000000 in
/-- The opening of the normal form is a cast. -/
theorem rcR_cjB_isCast_openBSlot (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcR_openBSlot d M N P) := by
  unfold rcR_openBSlot; kit_closure

/-- Step 1 of `g1rB` against step 1 of the replay (passive: the same brick; the content in the rest). -/
theorem rcR_cjB_sq1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rBStep1 d M N P (pentRZ0 d)).hom (rcRg1rBOpStep1 d M N P).hom := by
  unfold g1rBStep1 rcRg1rBOpStep1
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_))))
  exact rcR_cj_splice _ (by rw [rcR_cjB_Zeq1 d]; simp only [Category.assoc])

/-- Step 2 of `g1rB` against step 2 of the replay (passive: the same brick; the content in the rest). -/
theorem rcR_cjB_sq2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rBStep2 d M N P (pentRZ0 d)).hom (rcRg1rBOpStep2 d M N P).hom := by
  unfold g1rBStep2 rcRg1rBOpStep2
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_))
  exact rcR_cj_splice _ (by rw [rcR_cjB_Zeq1 d]; simp only [Category.assoc])

/-- Step 3 of `g1rB` against step 3 of the replay (passive: the same brick; the content in the rest). -/
theorem rcR_cjB_sq3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rBStep3 d M N P (pentRZ0 d)).hom (rcRg1rBOpStep3 d M N P).hom := by
  unfold g1rBStep3 rcRg1rBOpStep3
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_)))
  exact rcR_cj_splice _ (by rw [rcR_cjB_Zeq1 d]; simp only [Category.assoc])

/-- Step 4 of `g1rB` against step 4 of the replay (passive: the same brick; the content in the rest). -/
theorem rcR_cjB_sq4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rBStep4 d M N P (pentRZ0 d)).hom (rcRg1rBOpStep4 d M N P).hom := by
  unfold g1rBStep4 rcRg1rBOpStep4
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_))))
  exact rcR_cj_splice _ (by rw [rcR_cjB_Zeq1 d]; simp only [Category.assoc])

/-- Step 5 of `g1rB` against step 5 of the replay (passive: the same brick; the content in the rest). -/
theorem rcR_cjB_sq5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rBStep5 d M N P (pentRZ0 d)).hom (rcRg1rBOpStep5 d M N P).hom := by
  unfold g1rBStep5 rcRg1rBOpStep5
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_)))))
  exact rcR_cj_splice _ (by rw [rcR_cjB_Zeq1 d]; simp only [Category.assoc])

/-- Step 6 of `g1rB` against step 6 of the replay (passive: the same brick; the content in the rest). -/
theorem rcR_cjB_sq6 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rBStep6 d M N P (pentRZ0 d)).hom (rcRg1rBOpStep6 d M N P).hom := by
  unfold g1rBStep6 rcRg1rBOpStep6
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_))))))
  exact rcR_cj_splice _ (by rw [rcR_cjB_Zeq1 d]; simp only [Category.assoc])

/-- Step 7 of `g1rB` against step 7 of the replay (passive: the same brick; the content in the rest). -/
theorem rcR_cjB_sq7 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rBStep7 d M N P (pentRZ0 d)).hom (rcRg1rBOpStep7 d M N P).hom := by
  unfold g1rBStep7 rcRg1rBOpStep7
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_)))))))
  exact rcR_cj_splice _ (by rw [rcR_cjB_Zeq1 d]; simp only [Category.assoc])

/-- Step 8 of `g1rB` against step 8 of the replay (passive: the same brick; the content in the rest). -/
theorem rcR_cjB_sq8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rBStep8 d M N P (pentRZ0 d)).hom (rcRg1rBOpStep8 d M N P).hom := by
  unfold g1rBStep8 rcRg1rBOpStep8
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_))))))))
  exact rcR_cj_splice _ (by rw [rcR_cjB_Zeq1 d]; simp only [Category.assoc])

/-- Step 9 of `g1rB` against step 9 of the replay (passive: the same brick; the content in the rest). -/
theorem rcR_cjB_sq9 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rBStep9 d M N P (pentRZ0 d)).hom (rcRg1rBOpStep9 d M N P).hom := by
  unfold g1rBStep9 rcRg1rBOpStep9
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_)))))))))
  exact rcR_cj_splice _ (by rw [rcR_cjB_Zeq1 d]; simp only [Category.assoc])

/-- Step 11 of `g1rB` against step 14 of the replay (passive: the same brick; the content in the prefix, whisker 11). -/
theorem rcR_cjB_sq11 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rBStep11 d M N P (pentRZ0 d)).hom (rcRg1rBOpStep14 d M N P).hom := by
  unfold g1rBStep11 rcRg1rBOpStep14
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_))))))))))
  refine (rcR_cj_nest₄ _ _ _ _ _).trans (CastConj.whiskerLeft_congr (rcR_cjB_Zeq3 d) ?_)
  refine ?_
  exact rcR_cj_splice _ rfl

/-- Step 12 of `g1rB` against step 15 of the replay (passive: the same brick; the content in the prefix, whisker 11). -/
theorem rcR_cjB_sq12 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rBStep12 d M N P (pentRZ0 d)).hom (rcRg1rBOpStep15 d M N P).hom := by
  unfold g1rBStep12 rcRg1rBOpStep15
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_))))))))))
  refine (rcR_cj_nest₄ _ _ _ _ _).trans (CastConj.whiskerLeft_congr (rcR_cjB_Zeq3 d) ?_)
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_))
  exact rcR_cj_splice _ rfl

/-- Step 13 of `g1rB` against step 16 of the replay (passive: the same brick; the content in the prefix, whisker 11). -/
theorem rcR_cjB_sq13 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rBStep13 d M N P (pentRZ0 d)).hom (rcRg1rBOpStep16 d M N P).hom := by
  unfold g1rBStep13 rcRg1rBOpStep16
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_))))))))))
  refine (rcR_cj_nest₄ _ _ _ _ _).trans (CastConj.whiskerLeft_congr (rcR_cjB_Zeq3 d) ?_)
  refine CastConj.whiskerLeft _ (?_)
  exact rcR_cj_splice _ rfl

/-- Step 14 of `g1rB` against step 17 of the replay (passive: the same brick; the content in the prefix, whisker 11). -/
theorem rcR_cjB_sq14 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rBStep14 d M N P (pentRZ0 d)).hom (rcRg1rBOpStep17 d M N P).hom := by
  unfold g1rBStep14 rcRg1rBOpStep17
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_))))))))))
  refine (rcR_cj_nest₄ _ _ _ _ _).trans (CastConj.whiskerLeft_congr (rcR_cjB_Zeq3 d) ?_)
  refine ?_
  exact rcR_cj_splice _ rfl

end TwoDualizableData

end Cattrace
