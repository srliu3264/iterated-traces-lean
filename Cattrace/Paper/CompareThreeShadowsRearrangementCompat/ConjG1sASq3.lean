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
# The conjugation ladder of `rcL_conjG1sA`: the pass squares, part 3 of 3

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

/-- Pass square 25 (step kind 22, window at 3, 8 events between it and the content): the step commutes with the opening. -/
theorem rcL_conjG1sASq_25 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1sAStep25 d M N P (pentLZ0 d) ≪≫ rcL_conjG1sAOpen_25 d M N P = rcL_conjG1sAOpen_24 d M N P ≪≫ rcLg1sAOpStep25 d M N P := by
  unfold g1sAStep25 rcLg1sAOpStep25 rcL_conjG1sAOpen_25 rcL_conjG1sAOpen_24
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _)))

/-- Pass square 26 (step kind 22, window at 2, 9 events between it and the content): the step commutes with the opening. -/
theorem rcL_conjG1sASq_26 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1sAStep26 d M N P (pentLZ0 d) ≪≫ rcL_conjG1sAOpen_26 d M N P = rcL_conjG1sAOpen_25 d M N P ≪≫ rcLg1sAOpStep26 d M N P := by
  unfold g1sAStep26 rcLg1sAOpStep26 rcL_conjG1sAOpen_26 rcL_conjG1sAOpen_25
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _))

/-- Pass square 27 (step kind 22, window at 5, 6 events between it and the content): the step commutes with the opening. -/
theorem rcL_conjG1sASq_27 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1sAStep27 d M N P (pentLZ0 d) ≪≫ rcL_conjG1sAOpen_27 d M N P = rcL_conjG1sAOpen_26 d M N P ≪≫ rcLg1sAOpStep27 d M N P := by
  unfold g1sAStep27 rcLg1sAOpStep27 rcL_conjG1sAOpen_27 rcL_conjG1sAOpen_26
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _)))))

/-- Pass square 28 (step kind 22, window at 7, 4 events between it and the content): the step commutes with the opening. -/
theorem rcL_conjG1sASq_28 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1sAStep28 d M N P (pentLZ0 d) ≪≫ rcL_conjG1sAOpen_28 d M N P = rcL_conjG1sAOpen_27 d M N P ≪≫ rcLg1sAOpStep28 d M N P := by
  unfold g1sAStep28 rcLg1sAOpStep28 rcL_conjG1sAOpen_28 rcL_conjG1sAOpen_27
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _)))))))

/-- Pass square 29 (step kind 22, window at 6, 5 events between it and the content): the step commutes with the opening. -/
theorem rcL_conjG1sASq_29 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1sAStep29 d M N P (pentLZ0 d) ≪≫ rcL_conjG1sAOpen_29 d M N P = rcL_conjG1sAOpen_28 d M N P ≪≫ rcLg1sAOpStep29 d M N P := by
  unfold g1sAStep29 rcLg1sAOpStep29 rcL_conjG1sAOpen_29 rcL_conjG1sAOpen_28
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _))))))

/-- Pass square 30 (step kind 22, window at 5, 6 events between it and the content): the step commutes with the opening. -/
theorem rcL_conjG1sASq_30 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1sAStep30 d M N P (pentLZ0 d) ≪≫ rcL_conjG1sAOpen_30 d M N P = rcL_conjG1sAOpen_29 d M N P ≪≫ rcLg1sAOpStep30 d M N P := by
  unfold g1sAStep30 rcLg1sAOpStep30 rcL_conjG1sAOpen_30 rcL_conjG1sAOpen_29
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _)))))

/-- Pass square 31 (step kind 22, window at 4, 7 events between it and the content): the step commutes with the opening. -/
theorem rcL_conjG1sASq_31 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1sAStep31 d M N P (pentLZ0 d) ≪≫ rcL_conjG1sAOpen_31 d M N P = rcL_conjG1sAOpen_30 d M N P ≪≫ rcLg1sAOpStep31 d M N P := by
  unfold g1sAStep31 rcLg1sAOpStep31 rcL_conjG1sAOpen_31 rcL_conjG1sAOpen_30
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _))))

/-- Pass square 32 (step kind 22, window at 8, 3 events between it and the content): the step commutes with the opening. -/
theorem rcL_conjG1sASq_32 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1sAStep32 d M N P (pentLZ0 d) ≪≫ rcL_conjG1sAOpen_32 d M N P = rcL_conjG1sAOpen_31 d M N P ≪≫ rcLg1sAOpStep32 d M N P := by
  unfold g1sAStep32 rcLg1sAOpStep32 rcL_conjG1sAOpen_32 rcL_conjG1sAOpen_31
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _))))))))

/-- Pass square 33 (step kind 22, window at 7, 4 events between it and the content): the step commutes with the opening. -/
theorem rcL_conjG1sASq_33 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1sAStep33 d M N P (pentLZ0 d) ≪≫ rcL_conjG1sAOpen_33 d M N P = rcL_conjG1sAOpen_32 d M N P ≪≫ rcLg1sAOpStep33 d M N P := by
  unfold g1sAStep33 rcLg1sAOpStep33 rcL_conjG1sAOpen_33 rcL_conjG1sAOpen_32
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _)))))))

/-- Pass square 34 (step kind 22, window at 6, 5 events between it and the content): the step commutes with the opening. -/
theorem rcL_conjG1sASq_34 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1sAStep34 d M N P (pentLZ0 d) ≪≫ rcL_conjG1sAOpen_34 d M N P = rcL_conjG1sAOpen_33 d M N P ≪≫ rcLg1sAOpStep34 d M N P := by
  unfold g1sAStep34 rcLg1sAOpStep34 rcL_conjG1sAOpen_34 rcL_conjG1sAOpen_33
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _))))))

/-- Pass square 35 (step kind 22, window at 5, 6 events between it and the content): the step commutes with the opening. -/
theorem rcL_conjG1sASq_35 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1sAStep35 d M N P (pentLZ0 d) ≪≫ rcL_conjG1sAOpen_35 d M N P = rcL_conjG1sAOpen_34 d M N P ≪≫ rcLg1sAOpStep35 d M N P := by
  unfold g1sAStep35 rcLg1sAOpStep35 rcL_conjG1sAOpen_35 rcL_conjG1sAOpen_34
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _)))))

end

end TwoDualizableData

end Cattrace
