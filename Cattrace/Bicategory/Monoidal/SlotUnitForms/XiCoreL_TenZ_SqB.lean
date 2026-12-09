import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_S1CellB2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenPi
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_Cores
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenZ_ConvB_2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenZ_ConvA_3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenZ_SqB_M27
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCastEq

/-! # `XiCoreL_TenZ_SqB`: the TenZ square of part B — the frame conversion commutes with γ₁'s part B

G2 (acfe) for `XiCoreL_TenZ`, 2026-10-27 05:53Z; module `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenZ_SqB`. One `sorry` (`xL_tenZ_sqB`); helpers `xL_tenZ_B_`; any landed module may be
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
/-- The square of part B: converting the frame and then running γ₁'s part B is running it in frame Z and converting after. -/
theorem xL_tenZ_sqB (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) :
    xL_tenZ_KA X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ xL_tenPiB X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ = xcLB_ten X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ xL_tenZ_KB X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ := by
  rw [← Iso.trans_refl (xL_tenZ_KA X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ xL_tenPiB X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀), ← Iso.trans_refl (xcLB_ten X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ xL_tenZ_KB X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)]
  unfold xL_tenZ_KA xL_tenPiB xL_tenPiB_1
  simp only [Iso.trans_assoc]
  rw [xL_tenZ_B_m1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀, xL_tenZ_B_m2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀, xL_tenZ_B_m3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀, xL_tenZ_B_m4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀, xL_tenZ_B_m5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀, xL_tenZ_B_m6 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀, xL_tenZ_B_m7 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀, xL_tenZ_B_m8 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀, xL_tenZ_B_m9 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀, xL_tenZ_B_m10 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀, xL_tenZ_B_m11 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀, xL_tenZ_B_m12 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀, xL_tenZ_B_m13 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀]
  erw [rebrConj_trans_rebr_assoc]
  rw [xL_tenZ_B_m14 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀, xL_tenZ_B_m15 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀, xL_tenZ_B_m16 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀, xL_tenZ_B_m17 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀, xL_tenZ_B_m18 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀, xL_tenZ_B_m19 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀, xL_tenZ_B_m20 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀, xL_tenZ_B_m21 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀, xL_tenZ_B_m22 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀, xL_tenZ_B_m23 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀, xL_tenZ_B_m24 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀, xL_tenZ_B_m25 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀, xL_tenZ_B_m26 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀, xL_tenZ_B_m27 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀]
  unfold xcLB_ten xL_tenZ_KB xL_tenZ_KB_1 xL_tenZ_KB_2
  simp only [Iso.trans_assoc]
  -- ct0 · K_A.1' · hR3 · K_A.4'' · kill' · K_B.1' · K_A.5''' · IC · K_A.7''' · K_A.8''' · K_A.9''' · IC · merge' = ct0 · ct1 · K_B.1 … K_B.8:
  -- every atom but the two interchangers is a cast (drop them on either side), the two interchangers pair (same `icW'`, contexts
  -- and stations with the same braids), the ends are `Iso.refl`.
  apply CastEqIso.ext
  refine CastEqIso.drop_left ?_
  refine CastEqIso.drop_left ?_
  refine CastEqIso.drop_left ?_
  refine CastEqIso.drop_left ?_
  refine CastEqIso.drop_left ?_
  refine CastEqIso.drop_left ?_
  refine CastEqIso.drop_left ?_
  refine CastEqIso.drop_right ?_
  refine CastEqIso.drop_right ?_
  refine CastEqIso.drop_right ?_
  refine CastEqIso.drop_right ?_
  refine CastEqIso.trans_trans (CastEqIso.rebrConj_ctx (CastEqIso.refl _)) ?_
  refine CastEqIso.drop_left ?_
  refine CastEqIso.drop_left ?_
  refine CastEqIso.drop_left ?_
  refine CastEqIso.drop_right ?_
  refine CastEqIso.drop_right ?_
  refine CastEqIso.drop_right ?_
  refine CastEqIso.trans_trans (CastEqIso.rebrConj_ctx (CastEqIso.refl _)) ?_
  refine CastEqIso.drop_left ?_
  refine CastEqIso.drop_right ?_
  exact CastEqIso.refl _

end

end TwoDualizableData

end Cattrace
