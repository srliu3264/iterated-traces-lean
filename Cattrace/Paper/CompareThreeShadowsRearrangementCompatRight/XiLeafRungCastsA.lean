import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafRungs1
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafRungp4
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafRungp3
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafRungp2
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafRungp1

/-!
# The right xi leaf: the rung casts that do not depend on the chain g4

`SCOPE_XI_R_DIRECT.md` §7.1: `rcRxl_s0 = rcR_XiSlotOpen` (rung 1, before the pass `E6s/Ey`), `rcRxl_s1` (`XiLeafRungs1`, after it), the DERIVED cast
`rcRxl_s6 := (rcRbrAslotStep2 ≪≫ … ≪≫ Step6).symm ≪≫ rcRxl_s1 ≪≫ (rcRbrBslotStep2 ≪≫ … ≪≫ Step5)` (before the pass `P/Ey`; its rung identity is
definitional), the pent rung casts `rcRxl_p4, p3, p2, p1` (`XiLeafRungp*`: Ξ_pent's chain whiskered), `rcRxl_p0 = rcR_XiPentOpen`, and the derived
`rcRxl_p12 := (rcRbrApentStep5 ≪≫ … ≪≫ Step12) ≪≫ rcRxl_p4 ≪≫ (rcRbrBpentStep5 ≪≫ Step6 ≪≫ Step7).symm` (after the pass `(C7/E6)⁻¹`). Every factor is a cast
(`XiLeafCasts*`, `XiLeafChainCasts*`), so each is a cast between its two rung words. The g4-dependent ones (`rcRxl_s7, s8, s9, s10, s11, s12, s13, p13`) are in
`XiLeafRungCastsB`. G3, right residue worker, 2026-10-31.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedVariables false

noncomputable section

/-- The rung cast before the pass `E6s/Ey`: Ξ_slot itself. -/
abbrev rcRxl_s0 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcRbrAslotWord0 d M N P ≅ rcRbrBslotWord0 d M N P := rcR_XiSlotOpen d M N P

/-- The cast segment of the A side between the passes `E6s/Ey` and `P/Ey`: steps 2–6 of `rcRbrAslot`. -/
def rcRxl_LA1 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcRbrAslotWord1 d M N P ≅ rcRbrAslotWord6 d M N P :=
  rcRbrAslotStep2 d M N P ≪≫ rcRbrAslotStep3 d M N P ≪≫ rcRbrAslotStep4 d M N P ≪≫ rcRbrAslotStep5 d M N P ≪≫ rcRbrAslotStep6 d M N P

/-- The cast segment of the B side between the same passes: steps 2–5 of `rcRbrBslot`. -/
def rcRxl_RB1 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcRbrBslotWord1 d M N P ≅ rcRbrBslotWord5 d M N P :=
  rcRbrBslotStep2 d M N P ≪≫ rcRbrBslotStep3 d M N P ≪≫ rcRbrBslotStep4 d M N P ≪≫ rcRbrBslotStep5 d M N P

/-- The derived rung cast before the pass `P/Ey`: the A segment backwards, `rcRxl_s1`, the B segment forwards. -/
def rcRxl_s6 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcRbrAslotWord6 d M N P ≅ rcRbrBslotWord5 d M N P :=
  (rcRxl_LA1 d M N P).symm ≪≫ rcRxl_s1 d M N P ≪≫ rcRxl_RB1 d M N P

/-- Its rung identity, definitional. -/
theorem rcRxl_rung1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRxl_LA1 d M N P).hom ≫ (rcRxl_s6 d M N P).hom = (rcRxl_s1 d M N P).hom ≫ (rcRxl_RB1 d M N P).hom := by
  simp only [rcRxl_s6, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]

/-- The rung cast after the last pass `(C7/C1)⁻¹`: Ξ_pent itself. -/
abbrev rcRxl_p0 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcRbrApentWord0 d M N P ≅ rcRbrBpentWord0 d M N P := rcR_XiPentOpen d M N P

/-- The cast segment of the A side between the passes `(C7/E6)⁻¹` and `(C7/P)⁻¹`, read forwards: steps 5–12 of `rcRbrApent`. -/
def rcRxl_LA8 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcRbrApentWord4 d M N P ≅ rcRbrApentWord12 d M N P :=
  rcRbrApentStep5 d M N P ≪≫ rcRbrApentStep6 d M N P ≪≫ rcRbrApentStep7 d M N P ≪≫ rcRbrApentStep8 d M N P ≪≫
    rcRbrApentStep9 d M N P ≪≫ rcRbrApentStep10 d M N P ≪≫ rcRbrApentStep11 d M N P ≪≫ rcRbrApentStep12 d M N P

/-- The cast segment of the B side between the same passes, read forwards: steps 5–7 of `rcRbrBpent`. -/
def rcRxl_RB8 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcRbrBpentWord4 d M N P ≅ rcRbrBpentWord7 d M N P :=
  rcRbrBpentStep5 d M N P ≪≫ rcRbrBpentStep6 d M N P ≪≫ rcRbrBpentStep7 d M N P

/-- The derived rung cast after the pass `(C7/E6)⁻¹`: the A segment, `rcRxl_p4`, the B segment backwards. -/
def rcRxl_p12 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcRbrApentWord12 d M N P ≅ rcRbrBpentWord7 d M N P :=
  (rcRxl_LA8 d M N P).symm ≪≫ rcRxl_p4 d M N P ≪≫ rcRxl_RB8 d M N P

/-- Its rung identity (the segments read backwards in the leaf), definitional. -/
theorem rcRxl_rung8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRxl_LA8 d M N P).inv ≫ (rcRxl_p4 d M N P).hom = (rcRxl_p12 d M N P).hom ≫ (rcRxl_RB8 d M N P).inv := by
  simp only [rcRxl_p12, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end

end TwoDualizableData

end Cattrace
