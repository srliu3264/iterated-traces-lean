import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafRungCastsA
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafRungs7
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafRungs8
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafRungs10
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafRungs11
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafRungs12
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafRungs13
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeA.Bridge
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeB.Bridge

/-!
# The right xi leaf: the rung casts that depend on the chain g4, and the four rung identities in the ladder's form

`SCOPE_XI_R_DIRECT.md` §7.1: the block-form casts `rcRxl_s7, s8, s10, s11, s12, s13` (`XiLeafRungs*`: connectors, G2's chain `rcRg4Cmp`, Ξ_slot's second
chain), the derived `rcRxl_s9 := rcRbrAslotStep10 ≪≫ rcRxl_s10` (the jump, then the cast at Word10) and `rcRxl_p13 := (rcRbrAslotStep14 ≪≫ … ≪≫ Step23 ≪≫
rcR_betaA).symm ≪≫ rcRxl_s13 ≪≫ (rcRbrBslotStep12 ≪≫ Step13 ≪≫ Step14 ≪≫ rcR_RBbraid)` (the slot/pent junction), and the rung identities `rcRxl_r1, r4, r7, r8`
written with the cast segments as explicit composites of the landed steps — the hypotheses `r₁, r₄, r₇, r₈` of `rcRxl_ladderXi` (`XiLeafLadder`); all four hold
by the definitions. G3, right residue worker, 2026-10-31.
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

/-- The derived rung cast after the pass `M/Ey`: the jump of `E*_y` (step 10), then the cast at Word10. -/
def rcRxl_s9 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcRbrAslotWord9 d M N P ≅ rcRbrBslotWord8 d M N P :=
  rcRbrAslotStep10 d M N P ≪≫ rcRxl_s10 d M N P

/-- The A cast segment after the last slot pass: steps 14–23 of `rcRbrAslot` and the braid-block cast `rcR_betaA`. -/
def rcRxl_LA7 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcRbrAslotWord13 d M N P ≅ rcRbrApentWord13 d M N P :=
  rcRbrAslotStep14 d M N P ≪≫ rcRbrAslotStep15 d M N P ≪≫ rcRbrAslotStep16 d M N P ≪≫ rcRbrAslotStep17 d M N P ≪≫ rcRbrAslotStep18 d M N P ≪≫
    rcRbrAslotStep19 d M N P ≪≫ rcRbrAslotStep20 d M N P ≪≫ rcRbrAslotStep21 d M N P ≪≫ rcRbrAslotStep22 d M N P ≪≫ rcRbrAslotStep23 d M N P ≪≫
    rcR_betaA d M N P

/-- The B cast segment after the last slot pass: steps 12–14 of `rcRbrBslot` and the two cancellations `rcR_RBbraid`. -/
def rcRxl_RB7 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcRbrBslotWord11 d M N P ≅ rcRbrBpentWord8 d M N P :=
  rcRbrBslotStep12 d M N P ≪≫ rcRbrBslotStep13 d M N P ≪≫ rcRbrBslotStep14 d M N P ≪≫ rcR_RBbraid d M N P

/-- The derived rung cast at the slot/pent junction (before the pass `(C7/E6)⁻¹`). -/
def rcRxl_p13 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcRbrApentWord13 d M N P ≅ rcRbrBpentWord8 d M N P :=
  (rcRxl_LA7 d M N P).symm ≪≫ rcRxl_s13 d M N P ≪≫ rcRxl_RB7 d M N P

/-- Rung identity 1 in the ladder's form (`r₁`). -/
theorem rcRxl_r1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    ((rcRbrAslotStep2 d M N P).hom ≫ (rcRbrAslotStep3 d M N P).hom ≫ (rcRbrAslotStep4 d M N P).hom ≫ (rcRbrAslotStep5 d M N P).hom ≫
        (rcRbrAslotStep6 d M N P).hom) ≫ (rcRxl_s6 d M N P).hom =
      (rcRxl_s1 d M N P).hom ≫ ((rcRbrBslotStep2 d M N P).hom ≫ (rcRbrBslotStep3 d M N P).hom ≫ (rcRbrBslotStep4 d M N P).hom ≫
        (rcRbrBslotStep5 d M N P).hom) := by
  simp only [rcRxl_s6, rcRxl_LA1, rcRxl_RB1, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]

/-- Rung identity 4 (`r₄`): the jump is the only cast between the passes `M/Ey` and `Eb/Ey`, and the B side has none. -/
theorem rcRxl_r4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRbrAslotStep10 d M N P).hom ≫ (rcRxl_s10 d M N P).hom = (rcRxl_s9 d M N P).hom := by
  simp only [rcRxl_s9, Iso.trans_hom]

/-- Rung identity 7 (`r₇`): the slot/pent junction. -/
theorem rcRxl_r7 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    ((rcRbrAslotStep14 d M N P).hom ≫ (rcRbrAslotStep15 d M N P).hom ≫ (rcRbrAslotStep16 d M N P).hom ≫ (rcRbrAslotStep17 d M N P).hom ≫
        (rcRbrAslotStep18 d M N P).hom ≫ (rcRbrAslotStep19 d M N P).hom ≫ (rcRbrAslotStep20 d M N P).hom ≫ (rcRbrAslotStep21 d M N P).hom ≫
        (rcRbrAslotStep22 d M N P).hom ≫ (rcRbrAslotStep23 d M N P).hom ≫ (rcR_betaA d M N P).hom) ≫ (rcRxl_p13 d M N P).hom =
      (rcRxl_s13 d M N P).hom ≫ ((rcRbrBslotStep12 d M N P).hom ≫ (rcRbrBslotStep13 d M N P).hom ≫ (rcRbrBslotStep14 d M N P).hom ≫
        (rcR_RBbraid d M N P).hom) := by
  simp only [rcRxl_p13, rcRxl_LA7, rcRxl_RB7, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]

/-- Rung identity 8 (`r₈`): the pentagon stages' casts, read backwards. -/
theorem rcRxl_r8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    ((rcRbrApentStep12 d M N P).inv ≫ (rcRbrApentStep11 d M N P).inv ≫ (rcRbrApentStep10 d M N P).inv ≫ (rcRbrApentStep9 d M N P).inv ≫
        (rcRbrApentStep8 d M N P).inv ≫ (rcRbrApentStep7 d M N P).inv ≫ (rcRbrApentStep6 d M N P).inv ≫ (rcRbrApentStep5 d M N P).inv) ≫
        (rcRxl_p4 d M N P).hom =
      (rcRxl_p12 d M N P).hom ≫ ((rcRbrBpentStep7 d M N P).inv ≫ (rcRbrBpentStep6 d M N P).inv ≫ (rcRbrBpentStep5 d M N P).inv) := by
  simp only [rcRxl_p12, rcRxl_LA8, rcRxl_RB8, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Iso.hom_inv_id_assoc]

end

end TwoDualizableData

end Cattrace
