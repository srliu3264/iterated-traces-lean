import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Defs

/-! # `XiCoreL_S1Id_TailThetaRegroup`: the regroupings `xcLS1_tReg₆/₇` of evaluated words are bookkeeping cells (G2, for `xcLS1_tail_theta`)

Generic over words: the re-bracketing `w₁ ⊙ (… ⊙ (w₆ ⊙ R)) ≅ (w₁ ⊙ … ⊙ w₆) ⊙ R` performed by `xcLS1_tReg₆` on the evaluated words is
`rebr` of the two words (`rebr_eq_cell` with the formal cell `Cell.trans (Cell.compL w₁ …) (Cell.symm (Cell.compAssoc …))` nested as
`xcLS1_tReg₆` is; its `Cell.eval` is `xcLS1_tReg₆` by `simp only`), likewise `xcLS1_tReg₇` and its inverse. Used by
`XiCoreL_S1Id_TailThetaMain`. Design: G2 worker ad5f (2026-10-27), restructured into a public module 2026-10-30. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedVariables false

noncomputable section

section Regroup
variable {o₀ o₁ o₂ o₃ o₄ o₅ o₆ o₇ e : Obj B}

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
/-- The braids of the re-bracketing of six words and a rest. -/
theorem xcLS1_tailT_br₆ (w₁ : Word o₀ o₁) (w₂ : Word o₁ o₂) (w₃ : Word o₂ o₃) (w₄ : Word o₃ o₄) (w₅ : Word o₄ o₅)
    (w₆ : Word o₅ o₆) (R : Word o₆ e) : (w₁.comp (w₂.comp (w₃.comp (w₄.comp (w₅.comp (w₆.comp R)))))).braids = (((w₁.comp (w₂.comp (w₃.comp (w₄.comp (w₅.comp w₆)))))).comp R).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
/-- The braids of the re-bracketing of seven words and a rest. -/
theorem xcLS1_tailT_br₇ (w₁ : Word o₀ o₁) (w₂ : Word o₁ o₂) (w₃ : Word o₂ o₃) (w₄ : Word o₃ o₄) (w₅ : Word o₄ o₅)
    (w₆ : Word o₅ o₆) (w₇ : Word o₆ o₇) (R : Word o₇ e) : (w₁.comp (w₂.comp (w₃.comp (w₄.comp (w₅.comp (w₆.comp (w₇.comp R))))))).braids = (((w₁.comp (w₂.comp (w₃.comp (w₄.comp (w₅.comp (w₆.comp w₇))))))).comp R).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc]

/-- The regrouping `xcLS1_tReg₆` of six evaluated words is the bookkeeping cell of the re-bracketing (`Cell.compAssoc`, `Cell.compL`). -/
theorem xcLS1_tailT_tReg₆_rebr (w₁ : Word o₀ o₁) (w₂ : Word o₁ o₂) (w₃ : Word o₂ o₃) (w₄ : Word o₃ o₄) (w₅ : Word o₄ o₅)
    (w₆ : Word o₅ o₆) (R : Word o₆ e) :
    xcLS1_tReg₆ w₁.eval w₂.eval w₃.eval w₄.eval w₅.eval w₆.eval R.eval =
      rebr (w₁.comp (w₂.comp (w₃.comp (w₄.comp (w₅.comp (w₆.comp R)))))) (((w₁.comp (w₂.comp (w₃.comp (w₄.comp (w₅.comp w₆)))))).comp R)
        (xcLS1_tailT_br₆ w₁ w₂ w₃ w₄ w₅ w₆ R) := by
  rw [rebr_eq_cell (Cell.trans (Cell.compL w₁ (Cell.trans (Cell.compL w₂ (Cell.trans (Cell.compL w₃ (Cell.trans (Cell.compL w₄ (Cell.symm (Cell.compAssoc w₅ w₆ R))) (Cell.symm (Cell.compAssoc w₄ (w₅.comp w₆) R)))) (Cell.symm (Cell.compAssoc w₃ (w₄.comp (w₅.comp w₆)) R)))) (Cell.symm (Cell.compAssoc w₂ (w₃.comp (w₄.comp (w₅.comp w₆))) R)))) (Cell.symm (Cell.compAssoc w₁ (w₂.comp (w₃.comp (w₄.comp (w₅.comp w₆)))) R)))]
  simp only [Cell.eval, Word.eval, xcLS1_tReg₆, xcLS1_tReg₅, xcLS1_tReg₄, xcLS1_tReg₃, xcLS1_tReg₂]

/-- The regrouping `xcLS1_tReg₇` of seven evaluated words is the bookkeeping cell of the re-bracketing. -/
theorem xcLS1_tailT_tReg₇_rebr (w₁ : Word o₀ o₁) (w₂ : Word o₁ o₂) (w₃ : Word o₂ o₃) (w₄ : Word o₃ o₄) (w₅ : Word o₄ o₅)
    (w₆ : Word o₅ o₆) (w₇ : Word o₆ o₇) (R : Word o₇ e) :
    xcLS1_tReg₇ w₁.eval w₂.eval w₃.eval w₄.eval w₅.eval w₆.eval w₇.eval R.eval =
      rebr (w₁.comp (w₂.comp (w₃.comp (w₄.comp (w₅.comp (w₆.comp (w₇.comp R))))))) (((w₁.comp (w₂.comp (w₃.comp (w₄.comp (w₅.comp (w₆.comp w₇))))))).comp R)
        (xcLS1_tailT_br₇ w₁ w₂ w₃ w₄ w₅ w₆ w₇ R) := by
  rw [rebr_eq_cell (Cell.trans (Cell.compL w₁ (Cell.trans (Cell.compL w₂ (Cell.trans (Cell.compL w₃ (Cell.trans (Cell.compL w₄ (Cell.trans (Cell.compL w₅ (Cell.symm (Cell.compAssoc w₆ w₇ R))) (Cell.symm (Cell.compAssoc w₅ (w₆.comp w₇) R)))) (Cell.symm (Cell.compAssoc w₄ (w₅.comp (w₆.comp w₇)) R)))) (Cell.symm (Cell.compAssoc w₃ (w₄.comp (w₅.comp (w₆.comp w₇))) R)))) (Cell.symm (Cell.compAssoc w₂ (w₃.comp (w₄.comp (w₅.comp (w₆.comp w₇)))) R)))) (Cell.symm (Cell.compAssoc w₁ (w₂.comp (w₃.comp (w₄.comp (w₅.comp (w₆.comp w₇))))) R)))]
  simp only [Cell.eval, Word.eval, xcLS1_tReg₇, xcLS1_tReg₆, xcLS1_tReg₅, xcLS1_tReg₄, xcLS1_tReg₃, xcLS1_tReg₂]

/-- The inverse of the regrouping `xcLS1_tReg₇` of seven evaluated words is the bookkeeping cell of the re-bracketing back. -/
theorem xcLS1_tailT_tReg₇_rebr' (w₁ : Word o₀ o₁) (w₂ : Word o₁ o₂) (w₃ : Word o₂ o₃) (w₄ : Word o₃ o₄) (w₅ : Word o₄ o₅)
    (w₆ : Word o₅ o₆) (w₇ : Word o₆ o₇) (R : Word o₇ e) :
    (xcLS1_tReg₇ w₁.eval w₂.eval w₃.eval w₄.eval w₅.eval w₆.eval w₇.eval R.eval).symm =
      rebr (((w₁.comp (w₂.comp (w₃.comp (w₄.comp (w₅.comp (w₆.comp w₇))))))).comp R) (w₁.comp (w₂.comp (w₃.comp (w₄.comp (w₅.comp (w₆.comp (w₇.comp R)))))))
        (xcLS1_tailT_br₇ w₁ w₂ w₃ w₄ w₅ w₆ w₇ R).symm := by
  rw [rebr_eq_cell (Cell.symm (Cell.trans (Cell.compL w₁ (Cell.trans (Cell.compL w₂ (Cell.trans (Cell.compL w₃ (Cell.trans (Cell.compL w₄ (Cell.trans (Cell.compL w₅ (Cell.symm (Cell.compAssoc w₆ w₇ R))) (Cell.symm (Cell.compAssoc w₅ (w₆.comp w₇) R)))) (Cell.symm (Cell.compAssoc w₄ (w₅.comp (w₆.comp w₇)) R)))) (Cell.symm (Cell.compAssoc w₃ (w₄.comp (w₅.comp (w₆.comp w₇))) R)))) (Cell.symm (Cell.compAssoc w₂ (w₃.comp (w₄.comp (w₅.comp (w₆.comp w₇)))) R)))) (Cell.symm (Cell.compAssoc w₁ (w₂.comp (w₃.comp (w₄.comp (w₅.comp (w₆.comp w₇))))) R))))]
  simp only [Cell.eval, Word.eval, xcLS1_tReg₇, xcLS1_tReg₆, xcLS1_tReg₅, xcLS1_tReg₄, xcLS1_tReg₃, xcLS1_tReg₂]

end Regroup

end

end TwoDualizableData

end Cattrace
