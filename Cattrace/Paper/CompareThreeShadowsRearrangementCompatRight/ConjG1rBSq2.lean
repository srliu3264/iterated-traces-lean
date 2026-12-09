import Cattrace.Paper.ThreeFoldTwistingGamma1SlotR.StageB2
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rBSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.OpenF
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.RhoBOpen
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjShapesR
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rBSq1
/-!
# `ConjG1rBSq2`: the passive squares of `rcR_conjG1rB` (G3 RESIDUE_R, 2026-10-31; SCOPE_CONJ.md §3–4)

Each square: the landed step `g1rBStep k d M N P (pentRZ0 d)` is conjugate (by casts) to the replayed step on the opened words — the same
brick, the content `pentRZ0 d = b ≫ E_6 ≫ E*_y ≫ b'` written as one letter on the left and as four on the right (`rcR_cjB_Zeq1/3`: the
F-form letter equals its four opened events, by `openSlotFour`'s 1-cell equation). Steps 16–20 and 22 (15 and 21 are slot passes, `ConjG1rBSq4`, `ConjG1rBSq5`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- Step 16 of `g1rB` against step 22 of the replay (passive: the same brick; the content in the rest). -/
theorem rcR_cjB_sq16 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rBStep16 d M N P (pentRZ0 d)).hom (rcRg1rBOpStep22 d M N P).hom := by
  unfold g1rBStep16 rcRg1rBOpStep22
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_)))))))))
  exact rcR_cj_splice _ (by rw [rcR_cjB_Zeq3 d]; simp only [Category.assoc])

/-- Step 17 of `g1rB` against step 23 of the replay (passive: the same brick; the content in the rest). -/
theorem rcR_cjB_sq17 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rBStep17 d M N P (pentRZ0 d)).hom (rcRg1rBOpStep23 d M N P).hom := by
  unfold g1rBStep17 rcRg1rBOpStep23
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_))))))))
  exact rcR_cj_splice _ (by rw [rcR_cjB_Zeq3 d]; simp only [Category.assoc])

/-- Step 18 of `g1rB` against step 24 of the replay (passive: the same brick; the content in the rest). -/
theorem rcR_cjB_sq18 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rBStep18 d M N P (pentRZ0 d)).hom (rcRg1rBOpStep24 d M N P).hom := by
  unfold g1rBStep18 rcRg1rBOpStep24 g1rBAux1 rcRg1rBOpAux1
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_)))))))
  exact rcR_cj_splice _ (by rw [rcR_cjB_Zeq3 d]; simp only [Category.assoc])

/-- Step 19 of `g1rB` against step 25 of the replay (passive: the same brick; the content in the rest). -/
theorem rcR_cjB_sq19 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rBStep19 d M N P (pentRZ0 d)).hom (rcRg1rBOpStep25 d M N P).hom := by
  unfold g1rBStep19 rcRg1rBOpStep25 g1rBAux2 rcRg1rBOpAux2
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_))))))
  exact rcR_cj_splice _ (by rw [rcR_cjB_Zeq3 d]; simp only [Category.assoc])

/-- Step 20 of `g1rB` against step 26 of the replay (passive: the same brick; the content in the rest). -/
theorem rcR_cjB_sq20 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rBStep20 d M N P (pentRZ0 d)).hom (rcRg1rBOpStep26 d M N P).hom := by
  unfold g1rBStep20 rcRg1rBOpStep26 g1rBAux3 rcRg1rBOpAux3
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_)))))))))
  exact rcR_cj_splice _ (by rw [rcR_cjB_Zeq3 d]; simp only [Category.assoc])

/-- Step 22 of `g1rB` against step 31 of the replay (passive: the same brick; the content in the prefix, whisker 11). -/
theorem rcR_cjB_sq22 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rBStep22 d M N P (pentRZ0 d)).hom (rcRg1rBOpStep31 d M N P).hom := by
  unfold g1rBStep22 rcRg1rBOpStep31 g1rBAux4 rcRg1rBOpAux6
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_))))))))))
  refine (rcR_cj_nest₄ _ _ _ _ _).trans (CastConj.whiskerLeft_congr (rcR_cjB_Zeq3 d) ?_)
  refine ?_
  exact rcR_cj_splice _ rfl

end TwoDualizableData

end Cattrace
