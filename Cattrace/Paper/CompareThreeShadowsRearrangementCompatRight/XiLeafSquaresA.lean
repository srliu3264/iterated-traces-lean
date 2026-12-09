import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafRungCastsB
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafSquaresTools

/-! # The right xi leaf: the whisker-exchange squares of the slot stage (1, 5, 6, 7)

`lean/.sandbox/G3/residues/R/SCOPE_XI_R_DIRECT.md` §7.3; G3 worker K5B_T35, 2026-10-31. Each square `S ≫ c' = c ≫ T` pairs the Σ pass
of the A side (`S`) and of the B side (`T`) with the rung casts before (`c`) and after (`c'`) it. In these four the pass and the rung
cast act on disjoint letters: square 1 (`E6s/Ey`, letters 11–12) against Ξ_slot's two chains, Π₁ before it (`xlc_blk2_3`) and Π₂
after it (`xlc_passBefore`); squares 5–7 (`Eb/Ey`, `C1/Ey`, `C1/Eb`, letters 4–5, 3–4, 4–5) before the five connector/splice steps of
the rung casts `rcRxl_s10 … s13` (`xlc_passBefore` under the pass's letters, glued by `xlc_sq_comp`). The iso forms `rcRxl_sq*_iso`
carry the proofs; the hom forms are the statements of §7.3. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedVariables false

/-- Square 1 (`E6s/Ey`), iso form: the pass under ten letters against Ξ_slot's two chains (Π₁ before it, Π₂ after it). -/
theorem rcRxl_sq1_iso (d : TwoDualizableData A) (M N P : A ⟶ A) :
    rcRbrAslotStep1 d M N P ≪≫ rcRxl_s1 d M N P = rcRxl_s0 d M N P ≪≫ rcRbrBslotStep1 d M N P := by
  unfold rcRxl_s1 rcRxl_s0 rcR_XiSlotOpen rcRbrAslotStep1 rcRbrBslotStep1 rcRxl_s1Step1 rcRxl_s1Step2
  exact xlc_sq_comp
    (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_blk2_3 _ _))))))))
    (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _
      (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _))))))))))))

/-- **Square 1** of §7.3. -/
theorem rcRxl_sq1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRbrAslotStep1 d M N P).hom ≫ (rcRxl_s1 d M N P).hom = (rcRxl_s0 d M N P).hom ≫ (rcRbrBslotStep1 d M N P).hom :=
  xlc_sq_hom (rcRxl_sq1_iso d M N P)
/-- Square 5 (`Eb/Ey`), iso form: the pass under three letters before the five steps of the rung casts. -/
theorem rcRxl_sq5_iso (d : TwoDualizableData A) (M N P : A ⟶ A) :
    rcRbrAslotStep11 d M N P ≪≫ rcRxl_s11 d M N P = rcRxl_s10 d M N P ≪≫ rcRbrBslotStep9 d M N P := by
  unfold rcRxl_s11 rcRxl_s10 rcRbrAslotStep11 rcRbrBslotStep9
    rcRxl_s10Step1 rcRxl_s10Step2 rcRxl_s10Step3 rcRxl_s10Step4 rcRxl_s10Step5
    rcRxl_s11Step1 rcRxl_s11Step2 rcRxl_s11Step3 rcRxl_s11Step4 rcRxl_s11Step5
  exact xlc_sq_comp (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _)))) (xlc_sq_comp (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _)))) (xlc_sq_comp (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _)))) (xlc_sq_comp (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _)))) (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _)))))))

/-- **Square 5** of §7.3. -/
theorem rcRxl_sq5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRbrAslotStep11 d M N P).hom ≫ (rcRxl_s11 d M N P).hom = (rcRxl_s10 d M N P).hom ≫ (rcRbrBslotStep9 d M N P).hom :=
  xlc_sq_hom (rcRxl_sq5_iso d M N P)

/-- Square 6 (`C1/Ey`), iso form. -/
theorem rcRxl_sq6_iso (d : TwoDualizableData A) (M N P : A ⟶ A) :
    rcRbrAslotStep12 d M N P ≪≫ rcRxl_s12 d M N P = rcRxl_s11 d M N P ≪≫ rcRbrBslotStep10 d M N P := by
  unfold rcRxl_s12 rcRxl_s11 rcRbrAslotStep12 rcRbrBslotStep10
    rcRxl_s11Step1 rcRxl_s11Step2 rcRxl_s11Step3 rcRxl_s11Step4 rcRxl_s11Step5
    rcRxl_s12Step1 rcRxl_s12Step2 rcRxl_s12Step3 rcRxl_s12Step4 rcRxl_s12Step5
  exact xlc_sq_comp (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _))) (xlc_sq_comp (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _))) (xlc_sq_comp (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _))) (xlc_sq_comp (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _))) (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _))))))

/-- **Square 6** of §7.3. -/
theorem rcRxl_sq6 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRbrAslotStep12 d M N P).hom ≫ (rcRxl_s12 d M N P).hom = (rcRxl_s11 d M N P).hom ≫ (rcRbrBslotStep10 d M N P).hom :=
  xlc_sq_hom (rcRxl_sq6_iso d M N P)

/-- Square 7 (`C1/Eb`), iso form. -/
theorem rcRxl_sq7_iso (d : TwoDualizableData A) (M N P : A ⟶ A) :
    rcRbrAslotStep13 d M N P ≪≫ rcRxl_s13 d M N P = rcRxl_s12 d M N P ≪≫ rcRbrBslotStep11 d M N P := by
  unfold rcRxl_s13 rcRxl_s12 rcRbrAslotStep13 rcRbrBslotStep11
    rcRxl_s12Step1 rcRxl_s12Step2 rcRxl_s12Step3 rcRxl_s12Step4 rcRxl_s12Step5
    rcRxl_s13Step1 rcRxl_s13Step2 rcRxl_s13Step3 rcRxl_s13Step4 rcRxl_s13Step5
  exact xlc_sq_comp (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _)))) (xlc_sq_comp (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _)))) (xlc_sq_comp (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _)))) (xlc_sq_comp (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _)))) (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _)))))))

/-- **Square 7** of §7.3. -/
theorem rcRxl_sq7 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRbrAslotStep13 d M N P).hom ≫ (rcRxl_s13 d M N P).hom = (rcRxl_s12 d M N P).hom ≫ (rcRbrBslotStep11 d M N P).hom :=
  xlc_sq_hom (rcRxl_sq7_iso d M N P)

end TwoDualizableData
end Cattrace
