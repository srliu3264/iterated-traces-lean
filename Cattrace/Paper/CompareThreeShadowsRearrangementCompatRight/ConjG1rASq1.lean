import Cattrace.Paper.ThreeFoldTwistingGamma1SlotR.StageA3
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rASteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.OpenF
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BetaSwap
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjShapesR2
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rBSq1
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# `ConjG1rASq1`: the passive squares of `rcR_conjG1rA` (G3 RESIDUE_R, 2026-10-31; SCOPE_CONJ.md §3–4)

Each square: the landed step `g1rAStep k d M N P (pentRZ0 d)` is conjugate (by casts) to the replayed step on the opened words — the same
brick, the content `pentRZ0 d = b ≫ E_6 ≫ E*_y ≫ b'` written as one letter on the left and as four on the right (bare, under strands with
the unit forms — `rcR_cjA_Zeq2/Zeq4` —, or in F-form — `rcR_cjA_ZeqF4`, `rcR_cjB_Zeq3`). Steps 1–3, 5–10, 12–21 (4, 11 are slot passes).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The content under the strands `A, d*` (words 4–10) equals its four opened events (the unit forms of the sink and the source cancel). -/
theorem rcR_cjA_Zeq2 (d : TwoDualizableData A) :
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ pentRZ0 d)) =
    ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ≫ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) ≫ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A)))))) := by
  simp only [pentRZ0, id_tensorHom_comp, Category.assoc, runit_eqToHom, runitInv_eqToHom, id_tensorHom_eqToHom, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The content under the strands `A, d*, A, d*` (words 11–21) equals its four opened events. -/
theorem rcR_cjA_Zeq4 (d : TwoDualizableData A) :
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ pentRZ0 d)))) =
    ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A)))))))) := by
  simp only [pentRZ0, id_tensorHom_comp, Category.assoc, runit_eqToHom, runitInv_eqToHom, id_tensorHom_eqToHom, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The content's F-form letter (rest `d* ⊗ A`) under the strands `A, d*, A, d*` (words 22–36) equals its four opened events. -/
theorem rcR_cjA_ZeqF4 (d : TwoDualizableData A) :
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A) ≫ (pentRZ0 d ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A)))))) =
    ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A))))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A)))))))))) := by
  have h := (rcR_cj_isCast_openSlotFour (braid A d.dual) d.ev d.evDual (braid d.dual A) (d.dual ⊗ A)).choose
  simp only [pentRZ0]; refine (congrArg (fun x => 𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ x)))) h).trans ?_; simp only [id_tensorHom_comp, Category.assoc]

/-- The opening of the start word is a cast (associators). -/
theorem rcR_cjA_isCast_openA0 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcR_openA0 d M N P) := by
  unfold rcR_openA0; kit_closure

set_option maxHeartbeats 2000000 in
/-- The opening of the normal form is a cast. -/
theorem rcR_cjA_isCast_openASlot (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcR_openASlot d M N P) := by
  unfold rcR_openASlot; kit_closure

/-- Step 1 of `g1rA` against step 1 of the replay (passive: the same brick; the content in the prefix, whisker 3). -/
theorem rcR_cjA_sq1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep1 d M N P (pentRZ0 d)).hom (rcRg1rAOpStep1 d M N P).hom := by
  unfold g1rAStep1 rcRg1rAOpStep1
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_))
  refine (rcR_cj_nest₄ _ _ _ _ _).trans (CastConj.whiskerLeft_congr rfl ?_)
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_))
  exact rcR_cj_splice _ rfl

/-- Step 2 of `g1rA` against step 2 of the replay (passive: the same brick; the content in the prefix, whisker 3). -/
theorem rcR_cjA_sq2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep2 d M N P (pentRZ0 d)).hom (rcRg1rAOpStep2 d M N P).hom := by
  unfold g1rAStep2 rcRg1rAOpStep2
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_))
  refine (rcR_cj_nest₄ _ _ _ _ _).trans (CastConj.whiskerLeft_congr rfl ?_)
  refine CastConj.whiskerLeft _ (?_)
  exact rcR_cj_splice _ rfl

/-- Step 3 of `g1rA` against step 3 of the replay (passive: the same brick; the content in the prefix, whisker 3). -/
theorem rcR_cjA_sq3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep3 d M N P (pentRZ0 d)).hom (rcRg1rAOpStep3 d M N P).hom := by
  unfold g1rAStep3 rcRg1rAOpStep3
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_))
  refine (rcR_cj_nest₄ _ _ _ _ _).trans (CastConj.whiskerLeft_congr rfl ?_)
  refine ?_
  exact rcR_cj_splice _ rfl

/-- Step 5 of `g1rA` against step 8 of the replay (passive: the same brick; the content in the rest). -/
theorem rcR_cjA_sq5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep5 d M N P (pentRZ0 d)).hom (rcRg1rAOpStep8 d M N P).hom := by
  unfold g1rAStep5 rcRg1rAOpStep8
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (?_)
  exact rcR_cj_splice _ (by rw [rcR_cjA_Zeq2 d]; simp only [Category.assoc])

/-- Step 6 of `g1rA` against step 9 of the replay (passive: the same brick; the content in the rest). -/
theorem rcR_cjA_sq6 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep6 d M N P (pentRZ0 d)).hom (rcRg1rAOpStep9 d M N P).hom := by
  unfold g1rAStep6 rcRg1rAOpStep9
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine ?_
  exact rcR_cj_splice _ (by rw [rcR_cjA_Zeq2 d]; simp only [Category.assoc])

/-- Step 7 of `g1rA` against step 10 of the replay (passive: the same brick; the content in the prefix, whisker 4). -/
theorem rcR_cjA_sq7 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep7 d M N P (pentRZ0 d)).hom (rcRg1rAOpStep10 d M N P).hom := by
  unfold g1rAStep7 rcRg1rAOpStep10
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_)))
  refine (rcR_cj_nest₄ _ _ _ _ _).trans (CastConj.whiskerLeft_congr (rcR_cjA_Zeq2 d) ?_)
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_)))
  exact rcR_cj_splice _ rfl

/-- Step 8 of `g1rA` against step 11 of the replay (passive: the same brick; the content in the prefix, whisker 4). -/
theorem rcR_cjA_sq8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep8 d M N P (pentRZ0 d)).hom (rcRg1rAOpStep11 d M N P).hom := by
  unfold g1rAStep8 rcRg1rAOpStep11
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_)))
  refine (rcR_cj_nest₄ _ _ _ _ _).trans (CastConj.whiskerLeft_congr (rcR_cjA_Zeq2 d) ?_)
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_))
  exact rcR_cj_splice _ rfl

/-- Step 9 of `g1rA` against step 12 of the replay (passive: the same brick; the content in the prefix, whisker 4). -/
theorem rcR_cjA_sq9 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep9 d M N P (pentRZ0 d)).hom (rcRg1rAOpStep12 d M N P).hom := by
  unfold g1rAStep9 rcRg1rAOpStep12
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_)))
  refine (rcR_cj_nest₄ _ _ _ _ _).trans (CastConj.whiskerLeft_congr (rcR_cjA_Zeq2 d) ?_)
  refine CastConj.whiskerLeft _ (?_)
  exact rcR_cj_splice _ rfl

/-- Step 10 of `g1rA` against step 13 of the replay (passive: the same brick; the content in the prefix, whisker 4). -/
theorem rcR_cjA_sq10 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep10 d M N P (pentRZ0 d)).hom (rcRg1rAOpStep13 d M N P).hom := by
  unfold g1rAStep10 rcRg1rAOpStep13
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_)))
  refine (rcR_cj_nest₄ _ _ _ _ _).trans (CastConj.whiskerLeft_congr (rcR_cjA_Zeq2 d) ?_)
  refine ?_
  exact rcR_cj_splice _ rfl

/-- Step 12 of `g1rA` against step 18 of the replay (passive: the same brick; the content in the rest). -/
theorem rcR_cjA_sq12 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep12 d M N P (pentRZ0 d)).hom (rcRg1rAOpStep18 d M N P).hom := by
  unfold g1rAStep12 rcRg1rAOpStep18
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_))
  exact rcR_cj_splice _ (by rw [rcR_cjA_Zeq4 d]; simp only [Category.assoc])

/-- Step 13 of `g1rA` against step 19 of the replay (passive: the same brick; the content in the rest). -/
theorem rcR_cjA_sq13 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep13 d M N P (pentRZ0 d)).hom (rcRg1rAOpStep19 d M N P).hom := by
  unfold g1rAStep13 rcRg1rAOpStep19
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (?_)
  exact rcR_cj_splice _ (by rw [rcR_cjA_Zeq4 d]; simp only [Category.assoc])

/-- Step 14 of `g1rA` against step 20 of the replay (passive: the same brick; the content in the rest). -/
theorem rcR_cjA_sq14 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep14 d M N P (pentRZ0 d)).hom (rcRg1rAOpStep20 d M N P).hom := by
  unfold g1rAStep14 rcRg1rAOpStep20
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_))
  exact rcR_cj_splice12 _ (by rw [rcR_cjA_Zeq4 d]; simp only [Category.assoc])

/-- Step 15 of `g1rA` against step 21 of the replay (passive: the same brick; the content in the rest). -/
theorem rcR_cjA_sq15 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep15 d M N P (pentRZ0 d)).hom (rcRg1rAOpStep21 d M N P).hom := by
  unfold g1rAStep15 rcRg1rAOpStep21
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_))
  exact rcR_cj_splice12 _ (by rw [rcR_cjA_Zeq4 d]; simp only [Category.assoc])

/-- Step 16 of `g1rA` against step 22 of the replay (passive: the same brick; the content in the rest). -/
theorem rcR_cjA_sq16 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep16 d M N P (pentRZ0 d)).hom (rcRg1rAOpStep22 d M N P).hom := by
  unfold g1rAStep16 rcRg1rAOpStep22
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_))
  exact rcR_cj_splice12 _ (by rw [rcR_cjA_Zeq4 d]; simp only [Category.assoc])

/-- Step 17 of `g1rA` against step 23 of the replay (passive: the same brick; the content in the rest). -/
theorem rcR_cjA_sq17 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep17 d M N P (pentRZ0 d)).hom (rcRg1rAOpStep23 d M N P).hom := by
  unfold g1rAStep17 rcRg1rAOpStep23
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_))
  exact rcR_cj_splice12 _ (by rw [rcR_cjA_Zeq4 d]; simp only [Category.assoc])

/-- Step 18 of `g1rA` against step 24 of the replay (passive: the same brick; the content in the rest). -/
theorem rcR_cjA_sq18 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep18 d M N P (pentRZ0 d)).hom (rcRg1rAOpStep24 d M N P).hom := by
  unfold g1rAStep18 rcRg1rAOpStep24 g1rAAux1 rcRg1rAOpAux1
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_)))))
  exact rcR_cj_splice21 _ (by rw [rcR_cjA_Zeq4 d]; simp only [Category.assoc])

/-- Step 19 of `g1rA` against step 25 of the replay (passive: the same brick; the content in the rest). -/
theorem rcR_cjA_sq19 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep19 d M N P (pentRZ0 d)).hom (rcRg1rAOpStep25 d M N P).hom := by
  unfold g1rAStep19 rcRg1rAOpStep25 g1rAAux2 rcRg1rAOpAux2
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_))))
  exact rcR_cj_splice21 _ (by rw [rcR_cjA_Zeq4 d]; simp only [Category.assoc])

/-- Step 20 of `g1rA` against step 26 of the replay (passive: the same brick; the content in the rest). -/
theorem rcR_cjA_sq20 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep20 d M N P (pentRZ0 d)).hom (rcRg1rAOpStep26 d M N P).hom := by
  unfold g1rAStep20 rcRg1rAOpStep26 g1rAAux3 rcRg1rAOpAux3
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_)))
  exact rcR_cj_splice21 _ (by rw [rcR_cjA_Zeq4 d]; simp only [Category.assoc])

/-- Step 21 of `g1rA` against step 27 of the replay (passive: the same brick; the content in the prefix, whisker 6). -/
theorem rcR_cjA_sq21 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep21 d M N P (pentRZ0 d)).hom (rcRg1rAOpStep27 d M N P).hom := by
  unfold g1rAStep21 rcRg1rAOpStep27
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_)))))
  refine (rcR_cj_nest₄ _ _ _ _ _).trans (CastConj.whiskerLeft_congr (rcR_cjA_Zeq4 d) ?_)
  refine ?_
  exact rcR_cj_splice12 _ rfl

end TwoDualizableData

end Cattrace
