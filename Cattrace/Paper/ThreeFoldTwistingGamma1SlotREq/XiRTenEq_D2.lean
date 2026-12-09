import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenF_D2_1
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenF_D2_2
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenF_D2_3
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenF_D2_4
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenF_D2_5
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenF_D2_6
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenF_D2_7
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenF_D2_8
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenF_D2_9
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenF_D2_10
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenF_D2_11
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenG_D2_1
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenG_D2_2
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenG_D2_3
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenG_D2_4
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenG_D2_5
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenG_D2_6
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenG_D2_7

/-! G3 a0426 (xi_ten_land.py): part D2 of `tenStrandBraidCompatInv` equals its `rebrConj` chain `xtg_D2_nf` at the atoms: the landed
definition is the word-typed groups (`xtg_D2_glue`, congrArg₂ of the per-factor rfl lemmas — no big defeq), each group is its normal-form
factor (XiRTenG_D2_*), hence the chain. The factors `xtg_D2_rc_i` are the inputs of the segment identities (STATIONS_PLAN §6). -/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
set_option linter.unusedSimpArgs false

/-- The landed part is the chain of its word-typed groups (right-nested as the definition). -/
theorem xtg_D2_glue (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) : tenStrandBraidCompatD2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ = xtg_D2_grpA1 (Obj.atom X₁) (Obj.atom X₂) (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₅) (Obj.atom X₆) (Obj.atom X₇) (Obj.atom X₈) (Obj.atom X₉) (Obj.atom X₁₀) (xtg_D2_grpA2 (Obj.atom X₁) (Obj.atom X₂) (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₅) (Obj.atom X₆) (Obj.atom X₇) (Obj.atom X₈) (Obj.atom X₉) (Obj.atom X₁₀) (xtg_D2_grpA3 (Obj.atom X₁) (Obj.atom X₂) (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₅) (Obj.atom X₆) (Obj.atom X₇) (Obj.atom X₈) (Obj.atom X₉) (Obj.atom X₁₀) (xtg_D2_grpA4 (Obj.atom X₁) (Obj.atom X₂) (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₅) (Obj.atom X₆) (Obj.atom X₇) (Obj.atom X₈) (Obj.atom X₉) (Obj.atom X₁₀) (xtg_D2_grpA5 (Obj.atom X₁) (Obj.atom X₂) (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₅) (Obj.atom X₆) (Obj.atom X₇) (Obj.atom X₈) (Obj.atom X₉) (Obj.atom X₁₀) (xtg_D2_grpA6 (Obj.atom X₁) (Obj.atom X₂) (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₅) (Obj.atom X₆) (Obj.atom X₇) (Obj.atom X₈) (Obj.atom X₉) (Obj.atom X₁₀) (xtg_D2_grp7 (Obj.atom X₁) (Obj.atom X₂) (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₅) (Obj.atom X₆) (Obj.atom X₇) (Obj.atom X₈) (Obj.atom X₉) (Obj.atom X₁₀))))))) := by
  unfold tenStrandBraidCompatD2 xtg_D2_grpA1 xtg_D2_grpA2 xtg_D2_grpA3 xtg_D2_grpA4 xtg_D2_grpA5 xtg_D2_grpA6 xtg_D2_grp7
  exact (congrArg₂ Iso.trans (xtg_D2_f1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D2_f2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D2_f3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D2_f4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D2_f5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D2_f6 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D2_f7 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D2_f8 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D2_f9 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D2_f10 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D2_f11 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D2_f12 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D2_f13 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D2_f14 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D2_f15 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D2_f16 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D2_f17 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D2_f18 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D2_f19 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D2_f20 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D2_f21 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D2_f22 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D2_f23 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D2_f24 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D2_f25 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D2_f26 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D2_f27 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D2_f28 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D2_f29 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D2_f30 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xtg_D2_f31 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))))))))))))))))))))))))))))))

/-- Part D2 as the `rebrConj` chain of its atoms. -/
noncomputable def xtg_D2_nf (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (xtg_D2_rc1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ (xtg_D2_rc2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ (xtg_D2_rc3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ (xtg_D2_rc4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ (xtg_D2_rc5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ (xtg_D2_rc6 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ xtg_D2_rc7 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))))))

/-- **Part D2 of `tenStrandBraidCompatInv` is its `rebrConj` chain** at the atoms. -/
theorem xtg_D2_eq_nf (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) : tenStrandBraidCompatD2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ = xtg_D2_nf (Obj.atom X₁) (Obj.atom X₂) (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₅) (Obj.atom X₆) (Obj.atom X₇) (Obj.atom X₈) (Obj.atom X₉) (Obj.atom X₁₀) := by
  rw [xtg_D2_glue, xtg_D2_g1_eq, xtg_D2_g2_eq, xtg_D2_g3_eq, xtg_D2_g4_eq, xtg_D2_g5_eq, xtg_D2_g6_eq, xtg_D2_g7_eq]
  rfl

end TwoDualizableData
end Cattrace
