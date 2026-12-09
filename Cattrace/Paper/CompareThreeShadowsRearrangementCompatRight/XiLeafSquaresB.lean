import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafRungCastsB
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafSquaresTools

/-! # The right xi leaf: the whisker-exchange squares of the pentagon stage (9, 10, 11, 12)

`lean/.sandbox/G3/residues/R/SCOPE_XI_R_DIRECT.md` §7.3; G3 worker K5B_T35, 2026-10-31. The pentagon stage is read backwards in the
leaf, so §7.3 states these squares with the passes inverted: `(rcRbrApentStepK).inv ≫ (rcRxl_p(K-1)).hom = (rcRxl_pK).hom ≫
(rcRbrBpentStepK).inv`. Each is proved forwards (`rcRxl_sq*_iso`: the pass `C7/P`, `C7/N`, `C7/M`, `C7/C1` under 7, 6, 5, 4 letters
before Ξ_pent's chain, `xlc_passBefore`) and inverted by `xlc_sq_inv_hom`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedVariables false
/-- Square 9 (`(C7/P)⁻¹`), the pentagon stage read forwards: the pass under seven letters before Ξ_pent's chain. -/
theorem rcRxl_sq9_iso (d : TwoDualizableData A) (M N P : A ⟶ A) :
    rcRbrApentStep4 d M N P ≪≫ rcRxl_p4 d M N P = rcRxl_p3 d M N P ≪≫ rcRbrBpentStep4 d M N P := by
  unfold rcRxl_p4 rcRxl_p3 rcRxl_p4Step1 rcRxl_p3Step1 rcRbrApentStep4 rcRbrBpentStep4
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _)))))))

/-- **Square 9** of §7.3. -/
theorem rcRxl_sq9 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRbrApentStep4 d M N P).inv ≫ (rcRxl_p3 d M N P).hom = (rcRxl_p4 d M N P).hom ≫ (rcRbrBpentStep4 d M N P).inv :=
  xlc_sq_inv_hom (rcRxl_sq9_iso d M N P)

/-- Square 10 (`(C7/N)⁻¹`), read forwards. -/
theorem rcRxl_sq10_iso (d : TwoDualizableData A) (M N P : A ⟶ A) :
    rcRbrApentStep3 d M N P ≪≫ rcRxl_p3 d M N P = rcRxl_p2 d M N P ≪≫ rcRbrBpentStep3 d M N P := by
  unfold rcRxl_p3 rcRxl_p2 rcRxl_p3Step1 rcRxl_p2Step1 rcRbrApentStep3 rcRbrBpentStep3
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _))))))

/-- **Square 10** of §7.3. -/
theorem rcRxl_sq10 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRbrApentStep3 d M N P).inv ≫ (rcRxl_p2 d M N P).hom = (rcRxl_p3 d M N P).hom ≫ (rcRbrBpentStep3 d M N P).inv :=
  xlc_sq_inv_hom (rcRxl_sq10_iso d M N P)

/-- Square 11 (`(C7/M)⁻¹`), read forwards. -/
theorem rcRxl_sq11_iso (d : TwoDualizableData A) (M N P : A ⟶ A) :
    rcRbrApentStep2 d M N P ≪≫ rcRxl_p2 d M N P = rcRxl_p1 d M N P ≪≫ rcRbrBpentStep2 d M N P := by
  unfold rcRxl_p2 rcRxl_p1 rcRxl_p2Step1 rcRxl_p1Step1 rcRbrApentStep2 rcRbrBpentStep2
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _)))))

/-- **Square 11** of §7.3. -/
theorem rcRxl_sq11 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRbrApentStep2 d M N P).inv ≫ (rcRxl_p1 d M N P).hom = (rcRxl_p2 d M N P).hom ≫ (rcRbrBpentStep2 d M N P).inv :=
  xlc_sq_inv_hom (rcRxl_sq11_iso d M N P)

/-- Square 12 (`(C7/C1)⁻¹`), read forwards: the pass under four letters before Ξ_pent itself. -/
theorem rcRxl_sq12_iso (d : TwoDualizableData A) (M N P : A ⟶ A) :
    rcRbrApentStep1 d M N P ≪≫ rcRxl_p1 d M N P = rcRxl_p0 d M N P ≪≫ rcRbrBpentStep1 d M N P := by
  unfold rcRxl_p1 rcRxl_p0 rcR_XiPentOpen rcRxl_p1Step1 rcRbrApentStep1 rcRbrBpentStep1
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _))))

/-- **Square 12** of §7.3. -/
theorem rcRxl_sq12 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRbrApentStep1 d M N P).inv ≫ (rcRxl_p0 d M N P).hom = (rcRxl_p1 d M N P).hom ≫ (rcRbrBpentStep1 d M N P).inv :=
  xlc_sq_inv_hom (rcRxl_sq12_iso d M N P)

end TwoDualizableData
end Cattrace
