import Cattrace.Paper.ThreeFoldTwistingGamma1Slot
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_SlotLift
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplA1Eq
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplA2Eq
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplA3Eq
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplB1Eq
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplB2Eq
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplB3Eq
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplB4Eq
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblySlotXiProof1
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblySlotXiProof2

/-! # `XiLAssemblySlotXi`: the slot's cell is the hole-template chain at the slot's filling (glue of the seven `XiCoreL_Tmpl<P>Eq`)

FROZEN statement file (G3 left holder of `gamma1Slot_xi`, 2026-10-27 04:46Z; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblySlotXi`); one `sorry` (`xla_slotXi_eq`); helpers
`xla_slotA*`. Profile: glue — `slotBraidCompat d = rebr ≪≫ (g1sCmpA1 ≪≫ g1sCmpA2 ≪≫ g1sCmpA3) ≪≫ (g1sCmpB1 ≪≫ … ≪≫ g1sCmpB4)⁻¹ ≪≫ rebr`
(ThreeFoldTwistingGamma1Slot l.71) with each `g1sCmp<P> d` replaced by `rebr ≪≫ xL_tmpl<P> d A ≪≫ rebr` (`xL_tmpl<P>_eq`, XiCoreL_Tmpl<P>Eq),
the inner `rebr` pairs cancelling (`rebr_trans`, `rebr_symm`, `rebr_refl`), `Iso.trans_symm`. Part of the F7 assembly skeleton `XiLAssembly`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- The slot's `Ξ^Z` through the seven hole-template chains at the slot's own filling `A`: `A1 ≪≫ A2 ≪≫ A3 ≪≫ B4⁻¹ ≪≫ B3⁻¹ ≪≫ B2⁻¹ ≪≫ B1⁻¹`
(`xL_slotLift` is the same composite at `Zb = A ⊗ (d.dual ⊗ A)`). -/
def xla_slotA (d : TwoDualizableData A) :
    (Word.fill A (xL_A1W0 d)).eval ≅ (Word.fill A (xL_B1W0 d)).eval :=
  xL_tmplA1 d A ≪≫ xL_tmplA2 d A ≪≫ xL_tmplA3 d A ≪≫
    (xL_tmplB4 d A).symm ≪≫ (xL_tmplB3 d A).symm ≪≫ (xL_tmplB2 d A).symm ≪≫ (xL_tmplB1 d A).symm

theorem xla_slotA_br1 (d : TwoDualizableData A) :
    (gamma1SlotPiJWord d).braids = (Word.fill A (xL_A1W0 d)).braids := by
  simp only [Word.fill, Obj.fill, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xla_slotA_br2 (d : TwoDualizableData A) :
    (Word.fill A (xL_B1W0 d)).braids = (gamma1SlotPiPrimeWord d).braids := by
  simp only [Word.fill, Obj.fill, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

set_option maxHeartbeats 4000000 in
/-- **The slot's cell is the template chain at `A`** (glue of the seven `xL_tmpl<P>_eq`): `slotBraidCompat = rebr ≪≫ g1sCmpA1 ≪≫ … ≪≫ (g1sCmpB1 …)⁻¹
≪≫ rebr` with each `g1sCmp<P>` replaced by `rebr ≪≫ xL_tmpl<P> d A ≪≫ rebr`, the inner `rebr` pairs cancelling. -/
theorem xla_slotXi_eq (d : TwoDualizableData A) :
    slotBraidCompat d =
      (rebr (gamma1SlotPiJWord d) (Word.fill A (xL_A1W0 d)) (xla_slotA_br1 d) : _ ≅ _) ≪≫ xla_slotA d ≪≫
        (rebr (Word.fill A (xL_B1W0 d)) (gamma1SlotPiPrimeWord d) (xla_slotA_br2 d) : _ ≅ _) := by
  unfold slotBraidCompat
  refine Eq.trans ?_ (xla_slotXi_rhs_plain d (xla_slotA_br1 d) (xla_slotA_br2 d)).symm
  exact xla_glue_law_cells ((xL_tmplA1_eq d).symm.trans (xL_tmplA1_eq_lhs d)) ((xL_tmplA2_eq d).symm.trans (xL_tmplA2_lhs_plain d)) ((xL_tmplA3_eq d).symm.trans
    (xL_tmplA3_lhs_plain d)) ((xL_tmplB1_eq d).symm.trans (xL_tmplB1_lhs_plain d)) ((xL_tmplB2_eq d).symm.trans (xL_tmplB2_lhs_plain d)) ((xL_tmplB3_eq
    d).symm.trans (xL_tmplB3_lhs_plain d)) ((xL_tmplB4_eq d).symm.trans (xL_tmplB4_lhs_plain d))

end

end TwoDualizableData

end Cattrace
