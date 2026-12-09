import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenF_E2_1
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenF_E2_2
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenF_E2_3
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenF_E2_4
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenF_E2_5
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenF_E2_6
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenF_E2_7
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenF_E2_8
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenF_E2_9
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenF_E2_10
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenF_E2_11
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenG_E2_1
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenG_E2_2
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenG_E2_3
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenG_E2_4
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenG_E2_5
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenG_E2_6
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenG_E2_7

/-! G3 a0426 (xi_ten_land.py): part E2 of `tenStrandBraidCompatInv` equals its `rebrConj` chain `xtg_E2_nf` at the atoms: the landed
definition is the word-typed groups (`xtg_E2_glue`, congrArg₂ of the per-factor rfl lemmas — no big defeq), each group is its normal-form
factor (XiRTenG_E2_*), hence the chain. The factors `xtg_E2_rc_i` are the inputs of the segment identities (STATIONS_PLAN §6). -/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
set_option linter.unusedSimpArgs false

/-- The landed part is the chain of its word-typed groups (right-nested as the definition). -/
theorem xtg_E2_glue (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) : tenStrandBraidCompatE2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ = xtg_E2_grpA1 (Obj.atom X₁) (Obj.atom X₂) (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₅) (Obj.atom X₆) (Obj.atom X₇) (Obj.atom X₈) (Obj.atom X₉) (Obj.atom X₁₀) (xtg_E2_grpA2 (Obj.atom X₁) (Obj.atom X₂) (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₅) (Obj.atom X₆) (Obj.atom X₇) (Obj.atom X₈) (Obj.atom X₉) (Obj.atom X₁₀) (xtg_E2_grpA3 (Obj.atom X₁) (Obj.atom X₂) (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₅) (Obj.atom X₆) (Obj.atom X₇) (Obj.atom X₈) (Obj.atom X₉) (Obj.atom X₁₀) (xtg_E2_grpA4 (Obj.atom X₁) (Obj.atom X₂) (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₅) (Obj.atom X₆) (Obj.atom X₇) (Obj.atom X₈) (Obj.atom X₉) (Obj.atom X₁₀) (xtg_E2_grpA5 (Obj.atom X₁) (Obj.atom X₂) (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₅) (Obj.atom X₆) (Obj.atom X₇) (Obj.atom X₈) (Obj.atom X₉) (Obj.atom X₁₀) (xtg_E2_grpA6 (Obj.atom X₁) (Obj.atom X₂) (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₅) (Obj.atom X₆) (Obj.atom X₇) (Obj.atom X₈) (Obj.atom X₉) (Obj.atom X₁₀) (xtg_E2_grp7 (Obj.atom X₁) (Obj.atom X₂) (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₅) (Obj.atom X₆) (Obj.atom X₇) (Obj.atom X₈) (Obj.atom X₉) (Obj.atom X₁₀))))))) := by
  unfold tenStrandBraidCompatE2 xtg_E2_grpA1 xtg_E2_grpA2 xtg_E2_grpA3 xtg_E2_grpA4 xtg_E2_grpA5 xtg_E2_grpA6 xtg_E2_grp7
  exact (congrArg₂ Iso.trans (xtg_E2_f1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_E2_f2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_E2_f3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_E2_f4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_E2_f5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_E2_f6 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_E2_f7 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_E2_f8 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_E2_f9 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_E2_f10 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_E2_f11 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_E2_f12 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_E2_f13 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_E2_f14 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_E2_f15 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_E2_f16 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_E2_f17 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_E2_f18 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_E2_f19 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_E2_f20 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_E2_f21 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_E2_f22 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_E2_f23 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_E2_f24 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_E2_f25 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_E2_f26 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_E2_f27 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_E2_f28 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_E2_f29 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_E2_f30 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xtg_E2_f31 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))))))))))))))))))))))))))))))

/-- Part E2 as the `rebrConj` chain of its atoms. -/
noncomputable def xtg_E2_nf (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (xtg_E2_rc1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ (xtg_E2_rc2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ (xtg_E2_rc3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ (xtg_E2_rc4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ (xtg_E2_rc5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ (xtg_E2_rc6 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ xtg_E2_rc7 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))))))

/-- **Part E2 of `tenStrandBraidCompatInv` is its `rebrConj` chain** at the atoms. -/
theorem xtg_E2_eq_nf (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) : tenStrandBraidCompatE2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ = xtg_E2_nf (Obj.atom X₁) (Obj.atom X₂) (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₅) (Obj.atom X₆) (Obj.atom X₇) (Obj.atom X₈) (Obj.atom X₉) (Obj.atom X₁₀) := by
  rw [xtg_E2_glue, xtg_E2_g1_eq, xtg_E2_g2_eq, xtg_E2_g3_eq, xtg_E2_g4_eq, xtg_E2_g5_eq, xtg_E2_g6_eq, xtg_E2_g7_eq]
  rfl

end TwoDualizableData
end Cattrace
