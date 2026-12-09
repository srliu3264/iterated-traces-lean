import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailThetaRegroup
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiNormalForm

/-! # `XiCoreL_S1Id_TailThetaMain`: the braid-level cell under three letters, generically (G2, for `xcLS1_tail_theta`)

For words `g₁ g₂ g₃` (the letters), `s₁ … s₆`, `t₁ … t₇` (the segments), `Zw`, `tAIn`, `Qw` and stations `HZ`, `HPi` with a cell `c`
between them, the cell `rebr W39 WZ ≪≫ χ ≪≫ rebr WPi W52` with `χ = rebr WZ (P ⊙ (HZ ⊙ Qw)) ≪≫ wlIso P (wrIso c Qw) ≪≫ rebr (P ⊙ (HPi ⊙ Qw)) WPi`
(`P = g₁ ⊙ g₂ ⊙ g₃ ⊙ tAIn`, the shape of `xcLS1_tail_chainLHS_eq'`) is `wlIso g₁ (wlIso g₂ (wlIso g₃ (tReg₆ ≪≫ rebrConj (s ⊙ Zw) (t ⊙ Zw)
(ctxIso tAIn c Qw) ≪≫ tReg₇.symm)))`: the outer `rebr`s are absorbed (`rebr_trans_rebrConj_assoc`, `rebrConj_trans_rebr`), the letters
stripped (`rebrConj_wlIso`, `rebrConj_wl_ctx` three times), the regroupings are `rebr`s (`XiCoreL_S1Id_TailThetaRegroup`), and the two
`rebrConj`s agree by `ext` on the `hom`s (`rebr_hom_trans`). Design: G2 worker ad5f (2026-10-27), restructured into a public module 2026-10-30. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedVariables false

noncomputable section

section Main
variable {a₀ a₁ a₂ a₃ q₁ q₂ q₃ q₄ q₅ q₆ r₁ r₂ r₃ r₄ r₅ r₆ z m n : Obj B}

/-- **The braid-level cell under the three letters, generically**: for words `g₁ g₂ g₃` (the letters), `s₁ … s₆`, `t₁ … t₇`
(the segments), `Zw` (`s8^Z`), `tAIn`, `Qw` and the stations `HZ`, `HPi` with a cell `c` between them, the cell
`rebr W39 WZ ≪≫ χ ≪≫ rebr WPi W52` with `χ` the identification's chain is `rebrConj (s ⊙ Zw) (t ⊙ Zw) (ctxIso tAIn c Qw)` between the
regroupings `xcLS1_tReg₆/₇`, under the three letters. -/
theorem xcLS1_tailT_main (g₁ : Word a₀ a₁) (g₂ : Word a₁ a₂) (g₃ : Word a₂ a₃)
    (s₁ : Word a₃ q₁) (s₂ : Word q₁ q₂) (s₃ : Word q₂ q₃) (s₄ : Word q₃ q₄) (s₅ : Word q₄ q₅) (s₆ : Word q₅ q₆)
    (t₁ : Word a₃ r₁) (t₂ : Word r₁ r₂) (t₃ : Word r₂ r₃) (t₄ : Word r₃ r₄) (t₅ : Word r₄ r₅) (t₆ : Word r₅ r₆) (t₇ : Word r₆ q₆)
    (Zw : Word q₆ z) (tAIn : Word a₃ m) (HZ HPi : Word m n) (Qw : Word n z) (WZ WPi : Word a₀ z)
    (c : HZ.eval ≅ HPi.eval) (χ : WZ.eval ≅ WPi.eval)
    (h₁ : (g₁.comp (g₂.comp (g₃.comp (s₁.comp (s₂.comp (s₃.comp (s₄.comp (s₅.comp (s₆.comp Zw))))))))).braids = WZ.braids) (h₂ : WZ.braids = ((g₁.comp (g₂.comp (g₃.comp tAIn))).comp (HZ.comp Qw)).braids)
    (h₃ : ((g₁.comp (g₂.comp (g₃.comp tAIn))).comp (HPi.comp Qw)).braids = WPi.braids) (h₄ : WPi.braids = (g₁.comp (g₂.comp (g₃.comp (t₁.comp (t₂.comp (t₃.comp (t₄.comp (t₅.comp (t₆.comp (t₇.comp Zw)))))))))).braids)
    (hθ₁ : ((s₁.comp (s₂.comp (s₃.comp (s₄.comp (s₅.comp s₆))))).comp Zw).braids = (tAIn.comp (HZ.comp Qw)).braids) (hθ₂ : (tAIn.comp (HPi.comp Qw)).braids = ((t₁.comp (t₂.comp (t₃.comp (t₄.comp (t₅.comp (t₆.comp t₇)))))).comp Zw).braids)
    (hχ : χ = rebr WZ ((g₁.comp (g₂.comp (g₃.comp tAIn))).comp (HZ.comp Qw)) h₂ ≪≫ (wlIso (g₁.comp (g₂.comp (g₃.comp tAIn))) (wrIso c Qw) ≪≫ rebr ((g₁.comp (g₂.comp (g₃.comp tAIn))).comp (HPi.comp Qw)) WPi h₃)) :
    rebr (g₁.comp (g₂.comp (g₃.comp (s₁.comp (s₂.comp (s₃.comp (s₄.comp (s₅.comp (s₆.comp Zw))))))))) WZ h₁ ≪≫ (χ ≪≫ rebr WPi (g₁.comp (g₂.comp (g₃.comp (t₁.comp (t₂.comp (t₃.comp (t₄.comp (t₅.comp (t₆.comp (t₇.comp Zw)))))))))) h₄) =
      wlIso g₁ (wlIso g₂ (wlIso g₃
        (Iso.trans (X := (s₁.comp (s₂.comp (s₃.comp (s₄.comp (s₅.comp (s₆.comp Zw)))))).eval) (Y := ((s₁.comp (s₂.comp (s₃.comp (s₄.comp (s₅.comp s₆))))).comp Zw).eval) (Z := (t₁.comp (t₂.comp (t₃.comp (t₄.comp (t₅.comp (t₆.comp (t₇.comp Zw))))))).eval)
          (xcLS1_tReg₆ s₁.eval s₂.eval s₃.eval s₄.eval s₅.eval s₆.eval Zw.eval)
          (Iso.trans (X := ((s₁.comp (s₂.comp (s₃.comp (s₄.comp (s₅.comp s₆))))).comp Zw).eval) (Y := ((t₁.comp (t₂.comp (t₃.comp (t₄.comp (t₅.comp (t₆.comp t₇)))))).comp Zw).eval) (Z := (t₁.comp (t₂.comp (t₃.comp (t₄.comp (t₅.comp (t₆.comp (t₇.comp Zw))))))).eval)
            (rebrConj ((s₁.comp (s₂.comp (s₃.comp (s₄.comp (s₅.comp s₆))))).comp Zw) ((t₁.comp (t₂.comp (t₃.comp (t₄.comp (t₅.comp (t₆.comp t₇)))))).comp Zw) (ctxIso tAIn c Qw) hθ₁ hθ₂)
            (xcLS1_tReg₇ t₁.eval t₂.eval t₃.eval t₄.eval t₅.eval t₆.eval t₇.eval Zw.eval).symm)))) := by
  rw [hχ, xcLS1_tailT_tReg₆_rebr, xcLS1_tailT_tReg₇_rebr', rebr_trans_rebrConj_assoc, rebrConj_trans_rebr,
    rebrConj_wlIso, rebrConj_wl_ctx, rebrConj_wlIso, rebrConj_wl_ctx, rebrConj_wlIso, rebrConj_wl_ctx]
  ext
  simp only [Iso.trans_hom, rebrConj_hom, rebr_hom_trans_assoc, rebr_hom_trans, Category.assoc]

end Main

end

end TwoDualizableData

end Cattrace
