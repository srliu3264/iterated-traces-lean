import Cattrace.Paper.ThreeFoldTwistingGamma1SlotR.StageA3
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rASteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.OpenF
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BetaSwap
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjShapesR2
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rBSq1
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rASq1
/-!
# `ConjG1rASq2`: the passive squares of `rcR_conjG1rA` (G3 RESIDUE_R, 2026-10-31; SCOPE_CONJ.md §3–4)

Each square: the landed step `g1rAStep k d M N P (pentRZ0 d)` is conjugate (by casts) to the replayed step on the opened words — the same
brick, the content `pentRZ0 d = b ≫ E_6 ≫ E*_y ≫ b'` written as one letter on the left and as four on the right (bare, under strands with
the unit forms — `rcR_cjA_Zeq2/Zeq4` —, or in F-form — `rcR_cjA_ZeqF4`, `rcR_cjB_Zeq3`). Steps 23–27, 29–33, 35, 39–46 (22, 28, 34, 36–38 are slot passes or the slot's own moves).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- Step 23 of `g1rA` against step 32 of the replay (passive: the same brick; the content in the rest). -/
theorem rcR_cjA_sq23 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep23 d M N P (pentRZ0 d)).hom (rcRg1rAOpStep32 d M N P).hom := by
  unfold g1rAStep23 rcRg1rAOpStep32
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_))))
  exact rcR_cj_splice _ (by rw [rcR_cjA_ZeqF4 d]; simp only [Category.assoc])

/-- Step 24 of `g1rA` against step 33 of the replay (passive: the same brick; the content in the rest). -/
theorem rcR_cjA_sq24 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep24 d M N P (pentRZ0 d)).hom (rcRg1rAOpStep33 d M N P).hom := by
  unfold g1rAStep24 rcRg1rAOpStep33 g1rAAux4 rcRg1rAOpAux6
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_)))
  exact rcR_cj_splice _ (by rw [rcR_cjA_ZeqF4 d]; simp only [Category.assoc])

/-- Step 25 of `g1rA` against step 34 of the replay (passive: the same brick; the content in the rest). -/
theorem rcR_cjA_sq25 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep25 d M N P (pentRZ0 d)).hom (rcRg1rAOpStep34 d M N P).hom := by
  unfold g1rAStep25 rcRg1rAOpStep34 g1rAAux5 rcRg1rAOpAux7
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_))))
  exact rcR_cj_splice _ (by rw [rcR_cjA_ZeqF4 d]; simp only [Category.assoc])

/-- Step 26 of `g1rA` against step 35 of the replay (passive: the same brick; the content in the prefix, whisker 7). -/
theorem rcR_cjA_sq26 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep26 d M N P (pentRZ0 d)).hom (rcRg1rAOpStep35 d M N P).hom := by
  unfold g1rAStep26 rcRg1rAOpStep35
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_))))))
  refine (rcR_cj_nest₄ _ _ _ _ _).trans (CastConj.whiskerLeft_congr (rcR_cjA_ZeqF4 d) ?_)
  refine CastConj.whiskerLeft _ (?_)
  exact rcR_cj_splice _ rfl

/-- Step 27 of `g1rA` against step 36 of the replay (passive: the same brick; the content in the prefix, whisker 7). -/
theorem rcR_cjA_sq27 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep27 d M N P (pentRZ0 d)).hom (rcRg1rAOpStep36 d M N P).hom := by
  unfold g1rAStep27 rcRg1rAOpStep36 g1rAAux6 rcRg1rAOpAux8
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_))))))
  refine (rcR_cj_nest₄ _ _ _ _ _).trans (CastConj.whiskerLeft_congr (rcR_cjA_ZeqF4 d) ?_)
  refine ?_
  exact rcR_cj_splice _ rfl

/-- Step 29 of `g1rA` against step 41 of the replay (passive: the same brick; the content in the rest). -/
theorem rcR_cjA_sq29 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep29 d M N P (pentRZ0 d)).hom (rcRg1rAOpStep41 d M N P).hom := by
  unfold g1rAStep29 rcRg1rAOpStep41 g1rAAux7 rcRg1rAOpAux11
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_)))))
  exact rcR_cj_splice _ (by rw [rcR_cjA_ZeqF4 d]; simp only [Category.assoc])

/-- Step 30 of `g1rA` against step 42 of the replay (passive: the same brick; the content in the prefix, whisker 8). -/
theorem rcR_cjA_sq30 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep30 d M N P (pentRZ0 d)).hom (rcRg1rAOpStep42 d M N P).hom := by
  unfold g1rAStep30 rcRg1rAOpStep42
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_)))))))
  refine (rcR_cj_nest₄ _ _ _ _ _).trans (CastConj.whiskerLeft_congr (rcR_cjA_ZeqF4 d) ?_)
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_)))
  exact rcR_cj_splice _ rfl

/-- Step 31 of `g1rA` against step 43 of the replay (passive: the same brick; the content in the prefix, whisker 8). -/
theorem rcR_cjA_sq31 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep31 d M N P (pentRZ0 d)).hom (rcRg1rAOpStep43 d M N P).hom := by
  unfold g1rAStep31 rcRg1rAOpStep43
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_)))))))
  refine (rcR_cj_nest₄ _ _ _ _ _).trans (CastConj.whiskerLeft_congr (rcR_cjA_ZeqF4 d) ?_)
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_))
  exact rcR_cj_splice _ rfl

/-- Step 32 of `g1rA` against step 44 of the replay (passive: the same brick; the content in the prefix, whisker 8). -/
theorem rcR_cjA_sq32 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep32 d M N P (pentRZ0 d)).hom (rcRg1rAOpStep44 d M N P).hom := by
  unfold g1rAStep32 rcRg1rAOpStep44
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_)))))))
  refine (rcR_cj_nest₄ _ _ _ _ _).trans (CastConj.whiskerLeft_congr (rcR_cjA_ZeqF4 d) ?_)
  refine CastConj.whiskerLeft _ (?_)
  exact rcR_cj_splice _ rfl

/-- Step 33 of `g1rA` against step 45 of the replay (passive: the same brick; the content in the prefix, whisker 8). -/
theorem rcR_cjA_sq33 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep33 d M N P (pentRZ0 d)).hom (rcRg1rAOpStep45 d M N P).hom := by
  unfold g1rAStep33 rcRg1rAOpStep45
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_)))))))
  refine (rcR_cj_nest₄ _ _ _ _ _).trans (CastConj.whiskerLeft_congr (rcR_cjA_ZeqF4 d) ?_)
  refine ?_
  exact rcR_cj_splice _ rfl

/-- Step 35 of `g1rA` against step 50 of the replay (passive: the same brick; the content in the rest). -/
theorem rcR_cjA_sq35 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep35 d M N P (pentRZ0 d)).hom (rcRg1rAOpStep50 d M N P).hom := by
  unfold g1rAStep35 rcRg1rAOpStep50 g1rAAux8 rcRg1rAOpAux12
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_))))))
  exact rcR_cj_splice _ (by rw [rcR_cjA_ZeqF4 d]; simp only [Category.assoc])

/-- Step 39 of `g1rA` against step 56 of the replay (passive: the same brick; the content in the prefix, whisker 10). -/
theorem rcR_cjA_sq39 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep39 d M N P (pentRZ0 d)).hom (rcRg1rAOpStep56 d M N P).hom := by
  unfold g1rAStep39 rcRg1rAOpStep56
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_)))))))))
  refine (rcR_cj_nest₄ _ _ _ _ _).trans (CastConj.whiskerLeft_congr (rcR_cjB_Zeq3 d) ?_)
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_)))
  exact rcR_cj_splice _ rfl

/-- Step 40 of `g1rA` against step 57 of the replay (passive: the same brick; the content in the prefix, whisker 10). -/
theorem rcR_cjA_sq40 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep40 d M N P (pentRZ0 d)).hom (rcRg1rAOpStep57 d M N P).hom := by
  unfold g1rAStep40 rcRg1rAOpStep57
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_)))))))))
  refine (rcR_cj_nest₄ _ _ _ _ _).trans (CastConj.whiskerLeft_congr (rcR_cjB_Zeq3 d) ?_)
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_)))
  exact rcR_cj_splice12 _ rfl

/-- Step 41 of `g1rA` against step 58 of the replay (passive: the same brick; the content in the prefix, whisker 10). -/
theorem rcR_cjA_sq41 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep41 d M N P (pentRZ0 d)).hom (rcRg1rAOpStep58 d M N P).hom := by
  unfold g1rAStep41 rcRg1rAOpStep58
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_)))))))))
  refine (rcR_cj_nest₄ _ _ _ _ _).trans (CastConj.whiskerLeft_congr (rcR_cjB_Zeq3 d) ?_)
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_))))
  exact rcR_cj_splice _ rfl

/-- Step 42 of `g1rA` against step 59 of the replay (passive: the same brick; the content in the prefix, whisker 10). -/
theorem rcR_cjA_sq42 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep42 d M N P (pentRZ0 d)).hom (rcRg1rAOpStep59 d M N P).hom := by
  unfold g1rAStep42 rcRg1rAOpStep59
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_)))))))))
  refine (rcR_cj_nest₄ _ _ _ _ _).trans (CastConj.whiskerLeft_congr (rcR_cjB_Zeq3 d) ?_)
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_))))
  exact rcR_cj_splice12 _ rfl

/-- Step 43 of `g1rA` against step 60 of the replay (passive: the same brick; the content in the prefix, whisker 10). -/
theorem rcR_cjA_sq43 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep43 d M N P (pentRZ0 d)).hom (rcRg1rAOpStep60 d M N P).hom := by
  unfold g1rAStep43 rcRg1rAOpStep60
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_)))))))))
  refine (rcR_cj_nest₄ _ _ _ _ _).trans (CastConj.whiskerLeft_congr (rcR_cjB_Zeq3 d) ?_)
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_))))))
  exact rcR_cj_splice _ rfl

/-- Step 44 of `g1rA` against step 61 of the replay (passive: the same brick; the content in the prefix, whisker 10). -/
theorem rcR_cjA_sq44 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep44 d M N P (pentRZ0 d)).hom (rcRg1rAOpStep61 d M N P).hom := by
  unfold g1rAStep44 rcRg1rAOpStep61
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_)))))))))
  refine (rcR_cj_nest₄ _ _ _ _ _).trans (CastConj.whiskerLeft_congr (rcR_cjB_Zeq3 d) ?_)
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_)))))
  exact rcR_cj_splice _ rfl

/-- Step 45 of `g1rA` against step 62 of the replay (passive: the same brick; the content in the prefix, whisker 10). -/
theorem rcR_cjA_sq45 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep45 d M N P (pentRZ0 d)).hom (rcRg1rAOpStep62 d M N P).hom := by
  unfold g1rAStep45 rcRg1rAOpStep62
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_)))))))))
  refine (rcR_cj_nest₄ _ _ _ _ _).trans (CastConj.whiskerLeft_congr (rcR_cjB_Zeq3 d) ?_)
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_))))))
  exact rcR_cj_splice _ rfl

/-- Step 46 of `g1rA` against step 63 of the replay (passive: the same brick; the content in the prefix, whisker 10). -/
theorem rcR_cjA_sq46 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep46 d M N P (pentRZ0 d)).hom (rcRg1rAOpStep63 d M N P).hom := by
  unfold g1rAStep46 rcRg1rAOpStep63
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_)))))))))
  refine (rcR_cj_nest₄ _ _ _ _ _).trans (CastConj.whiskerLeft_congr (rcR_cjB_Zeq3 d) ?_)
  refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_)))))))
  exact CastConj.refl _

end TwoDualizableData

end Cattrace
