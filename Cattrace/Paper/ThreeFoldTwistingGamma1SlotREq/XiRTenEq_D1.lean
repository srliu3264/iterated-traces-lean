import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenF_D1_1
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenF_D1_2
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenF_D1_3
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenF_D1_4
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenF_D1_5
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenF_D1_6
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenF_D1_7
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenF_D1_8
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenF_D1_9
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenF_D1_10
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenF_D1_11
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenG_D1_1
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenG_D1_2
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenG_D1_3
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenG_D1_4
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenG_D1_5
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenG_D1_6
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenG_D1_7
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenG_D1_8

/-! G3 a0426 (xi_ten_land.py): part D1 of `tenStrandBraidCompatInv` equals its `rebrConj` chain `xtg_D1_nf` at the atoms: the landed
definition is the word-typed groups (`xtg_D1_glue`, congrArg₂ of the per-factor rfl lemmas — no big defeq), each group is its normal-form
factor (XiRTenG_D1_*), hence the chain. The factors `xtg_D1_rc_i` are the inputs of the segment identities (STATIONS_PLAN §6). -/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
set_option linter.unusedSimpArgs false

/-- The landed part is the chain of its word-typed groups (right-nested as the definition). -/
theorem xtg_D1_glue (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) : tenStrandBraidCompatD1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ = xtg_D1_grpA1 (Obj.atom X₁) (Obj.atom X₂) (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₅) (Obj.atom X₆) (Obj.atom X₇) (Obj.atom X₈) (Obj.atom X₉) (Obj.atom X₁₀) (xtg_D1_grpA2 (Obj.atom X₁) (Obj.atom X₂) (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₅) (Obj.atom X₆) (Obj.atom X₇) (Obj.atom X₈) (Obj.atom X₉) (Obj.atom X₁₀) (xtg_D1_grpA3 (Obj.atom X₁) (Obj.atom X₂) (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₅) (Obj.atom X₆) (Obj.atom X₇) (Obj.atom X₈) (Obj.atom X₉) (Obj.atom X₁₀) (xtg_D1_grpA4 (Obj.atom X₁) (Obj.atom X₂) (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₅) (Obj.atom X₆) (Obj.atom X₇) (Obj.atom X₈) (Obj.atom X₉) (Obj.atom X₁₀) (xtg_D1_grpA5 (Obj.atom X₁) (Obj.atom X₂) (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₅) (Obj.atom X₆) (Obj.atom X₇) (Obj.atom X₈) (Obj.atom X₉) (Obj.atom X₁₀) (xtg_D1_grpA6 (Obj.atom X₁) (Obj.atom X₂) (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₅) (Obj.atom X₆) (Obj.atom X₇) (Obj.atom X₈) (Obj.atom X₉) (Obj.atom X₁₀) (xtg_D1_grpA7 (Obj.atom X₁) (Obj.atom X₂) (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₅) (Obj.atom X₆) (Obj.atom X₇) (Obj.atom X₈) (Obj.atom X₉) (Obj.atom X₁₀) (xtg_D1_grp8 (Obj.atom X₁) (Obj.atom X₂) (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₅) (Obj.atom X₆) (Obj.atom X₇) (Obj.atom X₈) (Obj.atom X₉) (Obj.atom X₁₀)))))))) := by
  unfold tenStrandBraidCompatD1 xtg_D1_grpA1 xtg_D1_grpA2 xtg_D1_grpA3 xtg_D1_grpA4 xtg_D1_grpA5 xtg_D1_grpA6 xtg_D1_grpA7 xtg_D1_grp8
  exact (congrArg₂ Iso.trans (xtg_D1_f1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D1_f2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D1_f3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D1_f4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D1_f5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D1_f6 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D1_f7 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D1_f8 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D1_f9 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D1_f10 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D1_f11 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D1_f12 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D1_f13 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D1_f14 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D1_f15 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D1_f16 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D1_f17 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D1_f18 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D1_f19 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D1_f20 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D1_f21 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D1_f22 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D1_f23 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D1_f24 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D1_f25 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D1_f26 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D1_f27 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D1_f28 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D1_f29 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D1_f30 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D1_f31 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_D1_f32 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xtg_D1_f33 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))))))))))))))))))))))))))))))))

/-- Part D1 as the `rebrConj` chain of its atoms. -/
noncomputable def xtg_D1_nf (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (xtg_D1_rc1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ (xtg_D1_rc2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ (xtg_D1_rc3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ (xtg_D1_rc4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ (xtg_D1_rc5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ (xtg_D1_rc6 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ (xtg_D1_rc7 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ xtg_D1_rc8 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))))))

/-- **Part D1 of `tenStrandBraidCompatInv` is its `rebrConj` chain** at the atoms. -/
theorem xtg_D1_eq_nf (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) : tenStrandBraidCompatD1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ = xtg_D1_nf (Obj.atom X₁) (Obj.atom X₂) (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₅) (Obj.atom X₆) (Obj.atom X₇) (Obj.atom X₈) (Obj.atom X₉) (Obj.atom X₁₀) := by
  rw [xtg_D1_glue, xtg_D1_g1_eq, xtg_D1_g2_eq, xtg_D1_g3_eq, xtg_D1_g4_eq, xtg_D1_g5_eq, xtg_D1_g6_eq, xtg_D1_g7_eq, xtg_D1_g8_eq]
  rfl

end TwoDualizableData
end Cattrace
