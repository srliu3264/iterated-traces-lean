import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_S1CellB2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenPi
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_Cores
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenZ_ConvE2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenZ_SqE3_1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenZ_SqE3_2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenZ_SqE3_3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenZ_SqE3_4
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenZ_SqE3_5
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenZ_SqE3_67

/-! # `XiCoreL_TenZ_SqE3`: the TenZ square of part E3 — the frame conversion commutes with γ₁'s part E3

G2 (acfe) for `XiCoreL_TenZ`, 2026-10-27 05:53Z; module `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenZ_SqE3`. One `sorry` (`xL_tenZ_sqE3`); helpers `xL_tenZ_E3_`; any landed module may be
imported. `K_P` = `xL_tenZ_K<P>` (XiCoreL_TenZ_Conv*), the s1-extraction at the frame-Z station after part P (`xcLS1_cell` before part A,
the identity after E3). Chaining the eight squares gives `xL_tenZ` (XiCoreL_TenZ). Route: hom level (`ext; simp only [Iso.trans_hom, rebrConj_hom,
Category.assoc, rebr_hom_trans_assoc]`), `exchange_free` for atoms on disjoint letters, `icW'_natural_right_rebrConj` + `rebrConj_tlW_rebrConj_ctx`
for part atoms inside the conversion's block, `icW_comp_*`/`icW_natural_*`/`cancel_free` at the s1 and ⟦1▷7⟧ boundaries, `hexS3`/`shuffle22`/
`syllepsis_tensor_rebrConj` (lifted through the strand whiskers) where a u|7 split meets γ₁'s split or ν; see xiL/tenz/notes/PLAN.md. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

noncomputable section

set_option maxHeartbeats 4000000 in
/-- The square of part E3: converting the frame and then running γ₁'s part E3 is running it in frame Z and converting after. -/
theorem xL_tenZ_sqE3 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) :
    xL_tenZ_KE2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ xL_tenPiE3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ = xcLE3_ten X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ := by
  have h1 := congrArg Iso.hom (xL_tenZ_E3_sq1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)
  have h2 := congrArg Iso.hom (xL_tenZ_E3_sq2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)
  have h3 := congrArg Iso.hom (xL_tenZ_E3_sq3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)
  have h4 := congrArg Iso.hom (xL_tenZ_E3_sq4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)
  have h5 := congrArg Iso.hom (xL_tenZ_E3_sq5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)
  have h67 := congrArg Iso.hom (xL_tenZ_E3_sq67 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)
  simp only [Iso.trans_hom] at h1 h2 h3 h4 h5 h67
  unfold xL_tenPiE3 xL_tenPiE3_1 xL_tenPiE3_2 xL_tenPiE3_3 xcLE3_ten
  ext
  simp only [Iso.trans_hom, Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, reassoc_of% h4, reassoc_of% h5, reassoc_of% h67]

end

end TwoDualizableData

end Cattrace
