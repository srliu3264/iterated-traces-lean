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
# The conjugation ladder of `rcL_conjG1sA`: the pass squares, part 2 of 3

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

/-- Pass square 13 (step kind 12, window at 1, 7 events between it and the content): the step commutes with the opening. -/
theorem rcL_conjG1sASq_13 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1sAStep13 d M N P (pentLZ0 d) ≪≫ rcL_conjG1sAOpen_13 d M N P = rcL_conjG1sAOpen_12 d M N P ≪≫ rcLg1sAOpStep13 d M N P := by
  unfold g1sAStep13 rcLg1sAOpStep13 rcL_conjG1sAOpen_13 rcL_conjG1sAOpen_12
  exact xlc_wl_sq _ (xlc_passBefore12 _ _)

/-- Pass square 14 (step kind 12, window at 1, 8 events between it and the content): the step commutes with the opening. -/
theorem rcL_conjG1sASq_14 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1sAStep14 d M N P (pentLZ0 d) ≪≫ rcL_conjG1sAOpen_14 d M N P = rcL_conjG1sAOpen_13 d M N P ≪≫ rcLg1sAOpStep14 d M N P := by
  unfold g1sAStep14 rcLg1sAOpStep14 rcL_conjG1sAOpen_14 rcL_conjG1sAOpen_13
  exact xlc_wl_sq _ (xlc_passBefore12 _ _)

/-- Pass square 15 (step kind 21, window at 2, 7 events between it and the content): the step commutes with the opening. -/
theorem rcL_conjG1sASq_15 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1sAStep15 d M N P (pentLZ0 d) ≪≫ rcL_conjG1sAOpen_15 d M N P = rcL_conjG1sAOpen_14 d M N P ≪≫ rcLg1sAOpStep15 d M N P := by
  unfold g1sAStep15 rcLg1sAOpStep15 rcL_conjG1sAOpen_15 rcL_conjG1sAOpen_14
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore21 _ _))

/-- Pass square 16 (step kind 12, window at 3, 6 events between it and the content): the step commutes with the opening. -/
theorem rcL_conjG1sASq_16 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1sAStep16 d M N P (pentLZ0 d) ≪≫ rcL_conjG1sAOpen_16 d M N P = rcL_conjG1sAOpen_15 d M N P ≪≫ rcLg1sAOpStep16 d M N P := by
  unfold g1sAStep16 rcLg1sAOpStep16 rcL_conjG1sAOpen_16 rcL_conjG1sAOpen_15
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore12 _ _)))

/-- Pass square 17 (step kind 12, window at 3, 7 events between it and the content): the step commutes with the opening. -/
theorem rcL_conjG1sASq_17 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1sAStep17 d M N P (pentLZ0 d) ≪≫ rcL_conjG1sAOpen_17 d M N P = rcL_conjG1sAOpen_16 d M N P ≪≫ rcLg1sAOpStep17 d M N P := by
  unfold g1sAStep17 rcLg1sAOpStep17 rcL_conjG1sAOpen_17 rcL_conjG1sAOpen_16
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore12 _ _)))

/-- Pass square 18 (step kind 21, window at 4, 6 events between it and the content): the step commutes with the opening. -/
theorem rcL_conjG1sASq_18 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1sAStep18 d M N P (pentLZ0 d) ≪≫ rcL_conjG1sAOpen_18 d M N P = rcL_conjG1sAOpen_17 d M N P ≪≫ rcLg1sAOpStep18 d M N P := by
  unfold g1sAStep18 rcLg1sAOpStep18 rcL_conjG1sAOpen_18 rcL_conjG1sAOpen_17
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore21 _ _))))

/-- Pass square 19 (step kind 22, window at 2, 7 events between it and the content): the step commutes with the opening. -/
theorem rcL_conjG1sASq_19 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1sAStep19 d M N P (pentLZ0 d) ≪≫ rcL_conjG1sAOpen_19 d M N P = rcL_conjG1sAOpen_18 d M N P ≪≫ rcLg1sAOpStep19 d M N P := by
  unfold g1sAStep19 rcLg1sAOpStep19 rcL_conjG1sAOpen_19 rcL_conjG1sAOpen_18
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _))

/-- Pass square 20 (step kind 12, window at 5, 5 events between it and the content): the step commutes with the opening. -/
theorem rcL_conjG1sASq_20 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1sAStep20 d M N P (pentLZ0 d) ≪≫ rcL_conjG1sAOpen_20 d M N P = rcL_conjG1sAOpen_19 d M N P ≪≫ rcLg1sAOpStep20 d M N P := by
  unfold g1sAStep20 rcLg1sAOpStep20 rcL_conjG1sAOpen_20 rcL_conjG1sAOpen_19
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore12 _ _)))))

/-- Pass square 21 (step kind 12, window at 5, 6 events between it and the content): the step commutes with the opening. -/
theorem rcL_conjG1sASq_21 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1sAStep21 d M N P (pentLZ0 d) ≪≫ rcL_conjG1sAOpen_21 d M N P = rcL_conjG1sAOpen_20 d M N P ≪≫ rcLg1sAOpStep21 d M N P := by
  unfold g1sAStep21 rcLg1sAOpStep21 rcL_conjG1sAOpen_21 rcL_conjG1sAOpen_20
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore12 _ _)))))

/-- Pass square 22 (step kind 12, window at 5, 7 events between it and the content): the step commutes with the opening. -/
theorem rcL_conjG1sASq_22 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1sAStep22 d M N P (pentLZ0 d) ≪≫ rcL_conjG1sAOpen_22 d M N P = rcL_conjG1sAOpen_21 d M N P ≪≫ rcLg1sAOpStep22 d M N P := by
  unfold g1sAStep22 rcLg1sAOpStep22 rcL_conjG1sAOpen_22 rcL_conjG1sAOpen_21
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore12 _ _)))))

/-- Pass square 23 (step kind 21, window at 6, 6 events between it and the content): the step commutes with the opening. -/
theorem rcL_conjG1sASq_23 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1sAStep23 d M N P (pentLZ0 d) ≪≫ rcL_conjG1sAOpen_23 d M N P = rcL_conjG1sAOpen_22 d M N P ≪≫ rcLg1sAOpStep23 d M N P := by
  unfold g1sAStep23 rcLg1sAOpStep23 rcL_conjG1sAOpen_23 rcL_conjG1sAOpen_22
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore21 _ _))))))

/-- Pass square 24 (step kind 22, window at 4, 7 events between it and the content): the step commutes with the opening. -/
theorem rcL_conjG1sASq_24 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1sAStep24 d M N P (pentLZ0 d) ≪≫ rcL_conjG1sAOpen_24 d M N P = rcL_conjG1sAOpen_23 d M N P ≪≫ rcLg1sAOpStep24 d M N P := by
  unfold g1sAStep24 rcLg1sAOpStep24 rcL_conjG1sAOpen_24 rcL_conjG1sAOpen_23
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _))))

end

end TwoDualizableData

end Cattrace
