import Cattrace.Paper.ThreeFoldTwistingGamma1Slot
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sASteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenStart
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenF
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sAOpens1
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sAOpens2
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sAOpens3
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiConjShapes
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegLTools

/-!
# The conjugation ladder of `rcL_conjG1sA`: the pass squares, part 1 of 3

Every step of the landed route against the same step of the replay, across the content's opening (whisker exchange: shape Q). SCOPE_CONJ.md §2–3.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory Cattrace.EndMonoidal CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedVariables false

noncomputable section

/-- Pass square 1 (step kind 22, window at 1, 6 events between it and the content): the step commutes with the opening. -/
theorem rcL_conjG1sASq_1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1sAStep1 d M N P (pentLZ0 d) ≪≫ rcL_conjG1sAOpen_1 d M N P = rcL_conjG1sAOpen_0 d M N P ≪≫ rcLg1sAOpStep1 d M N P := by
  unfold g1sAStep1 rcLg1sAOpStep1 rcL_conjG1sAOpen_1 rcL_conjG1sAOpen_0
  exact xlc_wl_sq _ (xlc_passBefore _ _)

/-- Pass square 2 (step kind 22, window at 3, 4 events between it and the content): the step commutes with the opening. -/
theorem rcL_conjG1sASq_2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1sAStep2 d M N P (pentLZ0 d) ≪≫ rcL_conjG1sAOpen_2 d M N P = rcL_conjG1sAOpen_1 d M N P ≪≫ rcLg1sAOpStep2 d M N P := by
  unfold g1sAStep2 rcLg1sAOpStep2 rcL_conjG1sAOpen_2 rcL_conjG1sAOpen_1
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _)))

/-- Pass square 3 (step kind 22, window at 2, 5 events between it and the content): the step commutes with the opening. -/
theorem rcL_conjG1sASq_3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1sAStep3 d M N P (pentLZ0 d) ≪≫ rcL_conjG1sAOpen_3 d M N P = rcL_conjG1sAOpen_2 d M N P ≪≫ rcLg1sAOpStep3 d M N P := by
  unfold g1sAStep3 rcLg1sAOpStep3 rcL_conjG1sAOpen_3 rcL_conjG1sAOpen_2
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _))

/-- Pass square 4 (step kind 22, window at 5, 2 events between it and the content): the step commutes with the opening. -/
theorem rcL_conjG1sASq_4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1sAStep4 d M N P (pentLZ0 d) ≪≫ rcL_conjG1sAOpen_4 d M N P = rcL_conjG1sAOpen_3 d M N P ≪≫ rcLg1sAOpStep4 d M N P := by
  unfold g1sAStep4 rcLg1sAOpStep4 rcL_conjG1sAOpen_4 rcL_conjG1sAOpen_3
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _)))))

/-- Pass square 5 (step kind 22, window at 4, 3 events between it and the content): the step commutes with the opening. -/
theorem rcL_conjG1sASq_5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1sAStep5 d M N P (pentLZ0 d) ≪≫ rcL_conjG1sAOpen_5 d M N P = rcL_conjG1sAOpen_4 d M N P ≪≫ rcLg1sAOpStep5 d M N P := by
  unfold g1sAStep5 rcLg1sAOpStep5 rcL_conjG1sAOpen_5 rcL_conjG1sAOpen_4
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _))))

/-- Pass square 6 (step kind 22, window at 6, 1 events between it and the content): the step commutes with the opening. -/
theorem rcL_conjG1sASq_6 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1sAStep6 d M N P (pentLZ0 d) ≪≫ rcL_conjG1sAOpen_6 d M N P = rcL_conjG1sAOpen_5 d M N P ≪≫ rcLg1sAOpStep6 d M N P := by
  unfold g1sAStep6 rcLg1sAOpStep6 rcL_conjG1sAOpen_6 rcL_conjG1sAOpen_5
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _))))))

/-- Pass square 7 (step kind 22, window at 5, 2 events between it and the content): the step commutes with the opening. -/
theorem rcL_conjG1sASq_7 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1sAStep7 d M N P (pentLZ0 d) ≪≫ rcL_conjG1sAOpen_7 d M N P = rcL_conjG1sAOpen_6 d M N P ≪≫ rcLg1sAOpStep7 d M N P := by
  unfold g1sAStep7 rcLg1sAOpStep7 rcL_conjG1sAOpen_7 rcL_conjG1sAOpen_6
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _)))))

/-- Pass square 8 (step kind 22, window at 4, 3 events between it and the content): the step commutes with the opening. -/
theorem rcL_conjG1sASq_8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1sAStep8 d M N P (pentLZ0 d) ≪≫ rcL_conjG1sAOpen_8 d M N P = rcL_conjG1sAOpen_7 d M N P ≪≫ rcLg1sAOpStep8 d M N P := by
  unfold g1sAStep8 rcLg1sAOpStep8 rcL_conjG1sAOpen_8 rcL_conjG1sAOpen_7
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _))))

/-- Pass square 9 (step kind 22, window at 3, 4 events between it and the content): the step commutes with the opening. -/
theorem rcL_conjG1sASq_9 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1sAStep9 d M N P (pentLZ0 d) ≪≫ rcL_conjG1sAOpen_9 d M N P = rcL_conjG1sAOpen_8 d M N P ≪≫ rcLg1sAOpStep9 d M N P := by
  unfold g1sAStep9 rcLg1sAOpStep9 rcL_conjG1sAOpen_9 rcL_conjG1sAOpen_8
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _)))

/-- Pass square 10 (step kind 22, window at 2, 5 events between it and the content): the step commutes with the opening. -/
theorem rcL_conjG1sASq_10 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1sAStep10 d M N P (pentLZ0 d) ≪≫ rcL_conjG1sAOpen_10 d M N P = rcL_conjG1sAOpen_9 d M N P ≪≫ rcLg1sAOpStep10 d M N P := by
  unfold g1sAStep10 rcLg1sAOpStep10 rcL_conjG1sAOpen_10 rcL_conjG1sAOpen_9
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _))

/-- Pass square 11 (step kind 22, window at 1, 6 events between it and the content): the step commutes with the opening. -/
theorem rcL_conjG1sASq_11 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1sAStep11 d M N P (pentLZ0 d) ≪≫ rcL_conjG1sAOpen_11 d M N P = rcL_conjG1sAOpen_10 d M N P ≪≫ rcLg1sAOpStep11 d M N P := by
  unfold g1sAStep11 rcLg1sAOpStep11 rcL_conjG1sAOpen_11 rcL_conjG1sAOpen_10
  exact xlc_wl_sq _ (xlc_passBefore _ _)

/-- Pass square 12 (step kind 22, window at 0, 7 events between it and the content): the step commutes with the opening. -/
theorem rcL_conjG1sASq_12 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1sAStep12 d M N P (pentLZ0 d) ≪≫ rcL_conjG1sAOpen_12 d M N P = rcL_conjG1sAOpen_11 d M N P ≪≫ rcLg1sAOpStep12 d M N P := by
  unfold g1sAStep12 rcLg1sAOpStep12 rcL_conjG1sAOpen_12 rcL_conjG1sAOpen_11
  exact xlc_passBefore _ _

end

end TwoDualizableData

end Cattrace
