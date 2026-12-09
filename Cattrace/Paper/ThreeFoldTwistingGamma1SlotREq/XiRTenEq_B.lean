import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenF_B_1
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenF_B_2
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenF_B_3
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenG_B_1
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenG_B_2

/-! G3 a0426 (xi_ten_land.py): part B of `tenStrandBraidCompatInv` equals its `rebrConj` chain `xtg_B_nf` at the atoms: the landed
definition is the word-typed groups (`xtg_B_glue`, congrArg₂ of the per-factor rfl lemmas — no big defeq), each group is its normal-form
factor (XiRTenG_B_*), hence the chain. The factors `xtg_B_rc_i` are the inputs of the segment identities (STATIONS_PLAN §6). -/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
set_option linter.unusedSimpArgs false

/-- The landed part is the chain of its word-typed groups (right-nested as the definition). -/
theorem xtg_B_glue (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) : tenStrandBraidCompatB X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ = xtg_B_grpA1 (Obj.atom X₁) (Obj.atom X₂) (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₅) (Obj.atom X₆) (Obj.atom X₇) (Obj.atom X₈) (Obj.atom X₉) (Obj.atom X₁₀) (xtg_B_grp2 (Obj.atom X₁) (Obj.atom X₂) (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₅) (Obj.atom X₆) (Obj.atom X₇) (Obj.atom X₈) (Obj.atom X₉) (Obj.atom X₁₀)) := by
  unfold tenStrandBraidCompatB xtg_B_grpA1 xtg_B_grp2
  exact (congrArg₂ Iso.trans (xtg_B_f1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_B_f2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_B_f3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_B_f4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_B_f5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_B_f6 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (congrArg₂ Iso.trans (xtg_B_f7 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xtg_B_f8 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))))))))

/-- Part B as the `rebrConj` chain of its atoms. -/
noncomputable def xtg_B_nf (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (xtg_B_rc1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ xtg_B_rc2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)

/-- **Part B of `tenStrandBraidCompatInv` is its `rebrConj` chain** at the atoms. -/
theorem xtg_B_eq_nf (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) : tenStrandBraidCompatB X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ = xtg_B_nf (Obj.atom X₁) (Obj.atom X₂) (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₅) (Obj.atom X₆) (Obj.atom X₇) (Obj.atom X₈) (Obj.atom X₉) (Obj.atom X₁₀) := by
  rw [xtg_B_glue, xtg_B_g1_eq, xtg_B_g2_eq]
  rfl

end TwoDualizableData
end Cattrace
