import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenF_C_1
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenF_C_2
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenF_C_3
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenF_C_4
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenF_C_5
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenF_C_6
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenG_C_1
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenG_C_2
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenG_C_3
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenG_C_4

/-! G3 a0426 (xi_ten_land.py): part C of `tenStrandBraidCompatInv` equals its `rebrConj` chain `xtg_C_nf` at the atoms: the landed
definition is the word-typed groups (`xtg_C_glue`, congrArg₂ of the per-factor rfl lemmas — no big defeq), each group is its normal-form
factor (XiRTenG_C_*), hence the chain. The factors `xtg_C_rc_i` are the inputs of the segment identities (STATIONS_PLAN §6). -/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
set_option linter.unusedSimpArgs false

/-- The landed part is the chain of its word-typed groups (right-nested as the definition). -/
theorem xtg_C_glue (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) : tenStrandBraidCompatC X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ = xtg_C_grpA1 (Obj.atom X₁) (Obj.atom X₂) (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₅) (Obj.atom X₆) (Obj.atom X₇) (Obj.atom X₈) (Obj.atom X₉) (Obj.atom X₁₀) (xtg_C_grpA2 (Obj.atom X₁) (Obj.atom X₂) (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₅) (Obj.atom X₆) (Obj.atom X₇) (Obj.atom X₈) (Obj.atom X₉) (Obj.atom X₁₀) (xtg_C_grpA3 (Obj.atom X₁) (Obj.atom X₂) (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₅) (Obj.atom X₆) (Obj.atom X₇) (Obj.atom X₈) (Obj.atom X₉) (Obj.atom X₁₀) (xtg_C_grp4 (Obj.atom X₁) (Obj.atom X₂) (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₅) (Obj.atom X₆) (Obj.atom X₇) (Obj.atom X₈) (Obj.atom X₉) (Obj.atom X₁₀)))) := by
  unfold tenStrandBraidCompatC xtg_C_grpA1 xtg_C_grpA2 xtg_C_grpA3 xtg_C_grp4
  exact (congrArg₂ Iso.trans (xtg_C_f1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_C_f2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_C_f3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_C_f4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_C_f5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_C_f6 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_C_f7 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_C_f8 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_C_f9 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_C_f10 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_C_f11 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_C_f12 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_C_f13 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_C_f14 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_C_f15 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xtg_C_f16 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))))))))))))))))

/-- Part C as the `rebrConj` chain of its atoms. -/
noncomputable def xtg_C_nf (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (xtg_C_rc1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ (xtg_C_rc2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ (xtg_C_rc3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ xtg_C_rc4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- **Part C of `tenStrandBraidCompatInv` is its `rebrConj` chain** at the atoms. -/
theorem xtg_C_eq_nf (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) : tenStrandBraidCompatC X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ = xtg_C_nf (Obj.atom X₁) (Obj.atom X₂) (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₅) (Obj.atom X₆) (Obj.atom X₇) (Obj.atom X₈) (Obj.atom X₉) (Obj.atom X₁₀) := by
  rw [xtg_C_glue, xtg_C_g1_eq, xtg_C_g2_eq, xtg_C_g3_eq, xtg_C_g4_eq]
  rfl

end TwoDualizableData
end Cattrace
