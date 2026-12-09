import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_Cores

/-! # `XiCoreL_ReorderParts_Words`: the cut of `xcLD1_slot` at the regional boundaries of `XiCoreL_Reorder` (definitions only)

G2 (ad64) for G3's F4 decomposition (CORES_L.md §3.4 F4; `xiL/reorder/DECOMPOSITION_DRAFT.md`, `NOTES.md`), 2026-10-27 05:37Z; module
`Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_ReorderParts_Words`; no `sorry`. `xcLD1_slot = xL_rpD1_f0 ≪≫ xL_rpD1_f1to5 ≪≫ xL_rpD1_tail`: factor 0 (B7, the split of `s5`,
which the slot's literal order performs inside the C block), factors 1–5 (B9 B10 B11 B12 B45, the D1 head, common stations with
the slot) and factors 6–12 (the frame merges and the merged-letter interchanges of D1, the start of the indivisible D1-tail…E3-head block).
The factor texts are copied verbatim from `XiCoreL_D1.Defs`; `xL_rpD1_split` is their reassociation. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

set_option linter.unusedVariables false

section Words

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u}

end Words

section Chain

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

noncomputable section

/-- Factor 0 of `xcLD1_slot`: B7, the hexR split of `s5 = ⟦4▷(8 10)⟧`. -/
def xL_rpD1_f0 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : (xcLD1_W0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).eval ≅ (xcLD1_V1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).eval :=
  (rebrConj (xcLD1_W0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLD1_V1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (((((((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerR (Word.braid X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₄) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR
    (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅
    (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆
    (X₇.tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc
    X₇ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor
    (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor
    (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL
    X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₈ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerR (Word.braid X₈ X₉) X₁₀))))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈
    X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerR
    (Word.braid X₂ (X₅.tensor (X₆.tensor X₇))) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅
    (X₆.tensor X₇) X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂))
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp
    (((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉))
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₂ (X₃.tensor X₄) X₉)
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₂.tensor (X₃.tensor X₄))
    X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₉ (X₂.tensor (X₃.tensor X₄))
    (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₂ (X₃.tensor X₄)
    (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₃ X₄
    (X₈.tensor X₁₀))))))))))) (tlW X₁ (tlW X₅ (tlW X₆ (tlW X₇ (tlW X₉ (tlW X₂ (tlW X₃ (hexRVar₁W X₄ X₈ X₁₀)))))))) ((((Word.whiskerL X₁ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₁₀ X₄)))))))).comp (((((Word.whiskerL X₁
    (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅
    (X₆.tensor X₇) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₉.tensor (X₂.tensor
    (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerR (Word.braid X₁ (X₅.tensor (X₆.tensor X₇))) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor
    (X₁₀.tensor X₄))))))).comp (((((Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₁) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp
    (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor
    (X₇.tensor X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₉.tensor
    (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₉.tensor (X₂.tensor (X₃.tensor
    (X₈.tensor (X₁₀.tensor X₄))))))))))).comp ((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
    (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
    X₉ (Word.assocInv X₂ (X₃.tensor (X₈.tensor X₁₀)) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
    (Word.whiskerR (Word.assocInv X₂ X₃ (X₈.tensor X₁₀)) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
    X₉ (Word.whiskerR (Word.braid (X₂.tensor X₃) (X₈.tensor X₁₀)) X₄))))))).comp ((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.whiskerR (Word.assoc X₈ X₁₀ (X₂.tensor X₃)) X₄)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.assoc X₈ (X₁₀.tensor (X₂.tensor X₃)) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₁₀ (X₂.tensor X₃) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.assocInv X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR
    (Word.assocInv X₁ X₉ X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid
    (X₁.tensor X₉) X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor X₉)
    (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor
    (X₂.tensor (X₃.tensor X₄)))))))))))) (@id ((xcLD1_W0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids = ((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
    X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR
    (Word.braid X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR
    (Word.assoc X₅ (X₆.tensor X₇) X₄) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.whiskerL
    X₅ (Word.assoc X₆ X₇ X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor (X₇.tensor
    X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) (X₈.tensor
    (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ (X₈.tensor
    (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₈.tensor
    (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp
    (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
    X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₈ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerR (Word.braid X₈ X₉) X₁₀))))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈ X₁₀)))))))))).comp
    (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL
    X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂
    (X₅.tensor (X₆.tensor X₇)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ (X₅.tensor
    (X₆.tensor X₇))) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₂)
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂)) (X₃.tensor (X₄.tensor
    (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp
    (((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉))
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₂ (X₃.tensor X₄) X₉)
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₂.tensor (X₃.tensor X₄))
    X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₉ (X₂.tensor (X₃.tensor X₄))
    (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₂ (X₃.tensor X₄)
    (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₃ X₄
    (X₈.tensor X₁₀))))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL
    X₃ (Word.braid X₄ (X₈.tensor X₁₀))))))))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL
    X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₁₀ X₄)))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₉.tensor (X₂.tensor (X₃.tensor
    (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor
    X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerR
    (Word.braid X₁ (X₅.tensor (X₆.tensor X₇))) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (((((Word.whiskerR (Word.assoc X₅
    (X₆.tensor X₇) X₁) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)) (X₉.tensor
    (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor
    (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))))))).comp ((((((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor X₁₀)
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor (X₈.tensor X₁₀))
    X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerR (Word.assocInv X₂ X₃ (X₈.tensor
    X₁₀)) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerR (Word.braid (X₂.tensor X₃)
    (X₈.tensor X₁₀)) X₄))))))).comp ((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerR (Word.assoc X₈
    X₁₀ (X₂.tensor X₃)) X₄)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ (X₁₀.tensor
    (X₂.tensor X₃)) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₁₀
    (X₂.tensor X₃) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerL
    X₁₀ (Word.assoc X₂ X₃ X₄))))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor
    (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor
    (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₁ X₉ X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₁.tensor X₉) X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))))).braids) (by
    simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])) (@id (((((((((((Word.whiskerL X₁ (Word.whiskerL
    X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerR (Word.braid X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₄) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR
    (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅
    (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆
    (X₇.tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc
    X₇ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor
    (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor
    (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL
    X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₈ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerR (Word.braid X₈ X₉) X₁₀))))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈
    X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerR
    (Word.braid X₂ (X₅.tensor (X₆.tensor X₇))) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅
    (X₆.tensor X₇) X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂))
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp
    (((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉))
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₂ (X₃.tensor X₄) X₉)
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₂.tensor (X₃.tensor X₄))
    X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₉ (X₂.tensor (X₃.tensor X₄))
    (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₂ (X₃.tensor X₄)
    (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₃ X₄
    (X₈.tensor X₁₀))))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL
    X₃ (wR₁Tgt X₄ X₈ X₁₀)))))))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assoc X₈ X₁₀ X₄)))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₉.tensor (X₂.tensor (X₃.tensor
    (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor
    X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerR
    (Word.braid X₁ (X₅.tensor (X₆.tensor X₇))) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (((((Word.whiskerR (Word.assoc X₅
    (X₆.tensor X₇) X₁) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)) (X₉.tensor
    (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor
    (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))))))).comp ((((((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor X₁₀)
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor (X₈.tensor X₁₀))
    X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerR (Word.assocInv X₂ X₃ (X₈.tensor
    X₁₀)) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerR (Word.braid (X₂.tensor X₃)
    (X₈.tensor X₁₀)) X₄))))))).comp ((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerR (Word.assoc X₈
    X₁₀ (X₂.tensor X₃)) X₄)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ (X₁₀.tensor
    (X₂.tensor X₃)) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₁₀
    (X₂.tensor X₃) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerL
    X₁₀ (Word.assoc X₂ X₃ X₄))))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor
    (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor
    (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₁ X₉ X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₁.tensor X₉) X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))))).braids =
    (xcLD1_V1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append,
    List.append_nil])))

/-- Factors 1–5 of `xcLD1_slot`: B9 B10 B11 B12 B45 (the D1 head). -/
def xL_rpD1_f1to5 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : (xcLD1_V1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).eval ≅ (xcLD1_V6 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).eval :=
  (rebrConj (xcLD1_V1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLD1_V2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerR (Word.braid X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₄) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR
    (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅
    (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆
    (X₇.tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc
    X₇ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor
    (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor
    (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL
    X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₈ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerR (Word.braid X₈ X₉) X₁₀))))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈
    X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerR
    (Word.braid X₂ (X₅.tensor (X₆.tensor X₇))) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅
    (X₆.tensor X₇) X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂))
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp
    (((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉))
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₂ (X₃.tensor X₄) X₉)
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₂.tensor (X₃.tensor X₄))
    X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₉ (X₂.tensor (X₃.tensor X₄))
    (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₂ (X₃.tensor X₄)
    (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₃ X₄
    (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL
    X₃ (Word.assocInv X₄ X₈ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ X₈) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₄ X₁₀)))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₈ (Word.braid X₄ X₁₀)))))))))).comp (((((Word.whiskerL X₁
    (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅
    (X₆.tensor X₇) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₉.tensor (X₂.tensor
    (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerR (Word.braid X₁ (X₅.tensor (X₆.tensor X₇))) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor
    (X₁₀.tensor X₄))))))).comp (((((Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₁) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp
    (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor
    (X₇.tensor X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₉.tensor
    (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₉.tensor (X₂.tensor (X₃.tensor
    (X₈.tensor (X₁₀.tensor X₄))))))))))).comp ((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
    (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
    X₉ (Word.assocInv X₂ (X₃.tensor (X₈.tensor X₁₀)) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
    (Word.whiskerR (Word.assocInv X₂ X₃ (X₈.tensor X₁₀)) X₄)))))))) (tlW X₅ (tlW X₆ (tlW X₇ (tlW X₁ (tlW X₉ (trW (hexSVar₁W X₂ X₃ (X₈.tensor X₁₀)) X₄))))))
    (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerR (Word.assoc X₈ X₁₀ (X₂.tensor X₃))
    X₄)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ (X₁₀.tensor (X₂.tensor X₃))
    X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₁₀ (X₂.tensor X₃)
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerL X₁₀ (Word.assoc
    X₂ X₃ X₄))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₁ X₉ X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₁.tensor X₉) X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp
    ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))) (@id ((xcLD1_V1 X₁ X₂ X₃ X₄ X₅ X₆
    X₇ X₈ X₉ X₁₀).braids = ((((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇
    (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
    (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₄) (X₈.tensor (X₉.tensor
    X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)) (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL
    X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR
    (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR
    (Word.assoc X₅ (X₆.tensor X₇) X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅
    (Word.assoc X₆ X₇ X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃))
    (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor
    (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄
    (Word.assocInv X₈ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃
    (Word.whiskerL X₄ (Word.whiskerR (Word.braid X₈ X₉) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈ X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.assocInv X₆ X₇ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇)
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₃.tensor (X₄.tensor
    (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ (X₅.tensor (X₆.tensor X₇))) (X₃.tensor (X₄.tensor (X₉.tensor
    (X₈.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp
    (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅
    (Word.assoc X₆ (X₇.tensor X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₂ (X₃.tensor X₄) X₉) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₂.tensor (X₃.tensor X₄)) X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.assoc X₉ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₈ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ X₈) X₁₀))))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₄
    X₁₀)))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerL X₈ (Word.braid X₄ X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₉.tensor (X₂.tensor (X₃.tensor
    (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor
    X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerR
    (Word.braid X₁ (X₅.tensor (X₆.tensor X₇))) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (((((Word.whiskerR (Word.assoc X₅
    (X₆.tensor X₇) X₁) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)) (X₉.tensor
    (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor
    (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))))))).comp ((((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor X₁₀)
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor (X₈.tensor X₁₀))
    X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerR (Word.assocInv X₂ X₃ (X₈.tensor
    X₁₀)) X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerR (Word.braid (X₂.tensor X₃)
    (X₈.tensor X₁₀)) X₄)))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerR (Word.assoc X₈
    X₁₀ (X₂.tensor X₃)) X₄)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ (X₁₀.tensor
    (X₂.tensor X₃)) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₁₀
    (X₂.tensor X₃) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerL
    X₁₀ (Word.assoc X₂ X₃ X₄))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor
    (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor
    (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₁ X₉ X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₁.tensor X₉) X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))))).braids) rfl)
    (@id (((((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))))).comp
    (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₄) (X₈.tensor (X₉.tensor X₁₀)))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
    X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃
    (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ (X₅.tensor
    (X₆.tensor X₇))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₃)
    (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃)) (X₄.tensor
    (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))).comp
    (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₈ X₉
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄
    (Word.whiskerR (Word.braid X₈ X₉) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈ X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₃.tensor (X₄.tensor
    (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ (X₅.tensor (X₆.tensor X₇))) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp
    (((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁
    (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅
    (X₆.tensor (X₇.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂)
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor
    (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv
    X₃ (X₄.tensor X₉) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor
    (X₄.tensor X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂
    (Word.assocInv X₃ X₄ X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv
    X₂ (X₃.tensor X₄) X₉) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid
    (X₂.tensor (X₃.tensor X₄)) X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₉
    (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc
    X₂ (X₃.tensor X₄) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.assoc X₃ X₄ (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL
    X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₈ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉
    (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ X₈) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₄ X₁₀)))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₈ (Word.braid X₄ X₁₀)))))))))).comp
    (((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁
    (Word.assocInv X₅ (X₆.tensor X₇) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇))
    (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerR (Word.braid X₁ (X₅.tensor (X₆.tensor X₇))) (X₉.tensor (X₂.tensor
    (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (((((Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₁) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor
    (X₁₀.tensor X₄)))))).comp (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp
    (Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆
    (X₇.tensor X₁) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₉.tensor
    (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))))))).comp ((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
    X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
    X₁ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor (X₈.tensor X₁₀)) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.whiskerR (Word.assocInv X₂ X₃ (X₈.tensor X₁₀)) X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerR (wS₁Tgt X₂ X₃ (X₈.tensor X₁₀)) X₄)))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerR (Word.assoc X₈ X₁₀ (X₂.tensor X₃)) X₄)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ (X₁₀.tensor (X₂.tensor X₃)) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₁₀ (X₂.tensor X₃) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerR (Word.assocInv X₁ X₉ X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerR (Word.braid (X₁.tensor X₉) X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.assoc X₈ (X₁.tensor X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈
    (Word.assoc X₁ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))))).braids = (xcLD1_V2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids) (by simp only [Word.braids,
    Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]))) ≪≫
  (rebrConj (xcLD1_V2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLD1_V3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerR (Word.braid X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₄) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR
    (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅
    (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆
    (X₇.tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc
    X₇ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor
    (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor
    (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL
    X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₈ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerR (Word.braid X₈ X₉) X₁₀))))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈
    X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerR
    (Word.braid X₂ (X₅.tensor (X₆.tensor X₇))) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅
    (X₆.tensor X₇) X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂))
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp
    (((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉))
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₂ (X₃.tensor X₄) X₉)
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₂.tensor (X₃.tensor X₄))
    X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₉ (X₂.tensor (X₃.tensor X₄))
    (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₂ (X₃.tensor X₄)
    (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₃ X₄
    (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL
    X₃ (Word.assocInv X₄ X₈ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ X₈) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₄ X₁₀)))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₈ (Word.braid X₄ X₁₀)))))))))).comp (((((Word.whiskerL X₁
    (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅
    (X₆.tensor X₇) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₉.tensor (X₂.tensor
    (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerR (Word.braid X₁ (X₅.tensor (X₆.tensor X₇))) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor
    (X₁₀.tensor X₄))))))).comp (((((Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₁) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp
    (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor
    (X₇.tensor X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₉.tensor
    (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₉.tensor (X₂.tensor (X₃.tensor
    (X₈.tensor (X₁₀.tensor X₄))))))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
    (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor X₁₀) X₄))))))))) (tlW X₅ (tlW X₆ (tlW X₇ (tlW X₁ (tlW X₉ (tlW X₂ (trW (hexRVar₁W X₃ X₈ X₁₀) X₄)))))))
    (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₈ X₁₀ X₃)
    X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₈ (X₁₀.tensor X₃)
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₈ (Word.assoc
    X₁₀ X₃ X₄))))))))).comp ((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₈
    X₁₀ (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₂ (X₈.tensor X₁₀)
    (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerR (Word.braid X₂
    (X₈.tensor X₁₀)) (X₃.tensor X₄)))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerR
    (Word.assoc X₈ X₁₀ X₂) (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈
    (X₁₀.tensor X₂) (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈
    (Word.assoc X₁₀ X₂ (X₃.tensor X₄))))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈
    (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor X₈) (X₁₀.tensor
    (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₁ X₉ X₈) (X₁₀.tensor (X₂.tensor
    (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₁.tensor X₉) X₈) (X₁₀.tensor (X₂.tensor
    (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))))
    (@id ((xcLD1_V2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids = ((((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄
    (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄
    (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor
    (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ (X₅.tensor
    (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.assoc X₅ (X₆.tensor
    X₇) X₄) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄))
    (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) (X₈.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ (X₈.tensor (X₉.tensor
    X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅
    (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor
    X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor
    (X₈.tensor (X₉.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃
    (Word.whiskerL X₄ (Word.assocInv X₈ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerR (Word.braid X₈ X₉) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈ X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅
    (X₆.tensor X₇) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₃.tensor
    (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ (X₅.tensor (X₆.tensor X₇))) (X₃.tensor (X₄.tensor
    (X₉.tensor (X₈.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp
    (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅
    (Word.assoc X₆ (X₇.tensor X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₂ (X₃.tensor X₄) X₉) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₂.tensor (X₃.tensor X₄)) X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.assoc X₉ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₈ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ X₈) X₁₀))))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₄
    X₁₀)))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerL X₈ (Word.braid X₄ X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₉.tensor (X₂.tensor (X₃.tensor
    (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor
    X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerR
    (Word.braid X₁ (X₅.tensor (X₆.tensor X₇))) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (((((Word.whiskerR (Word.assoc X₅
    (X₆.tensor X₇) X₁) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)) (X₉.tensor
    (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor
    (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))))))).comp ((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor X₁₀)
    X₄))))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃
    (X₈.tensor X₁₀)) X₄))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.whiskerR (Word.assoc X₈ X₁₀ X₃) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
    (Word.whiskerL X₂ (Word.assoc X₈ (X₁₀.tensor X₃) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
    (Word.whiskerL X₂ (Word.whiskerL X₈ (Word.assoc X₁₀ X₃ X₄))))))))).comp ((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₈ X₁₀ (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
    X₁ (Word.whiskerL X₉ (Word.assocInv X₂ (X₈.tensor X₁₀) (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.whiskerR (Word.braid X₂ (X₈.tensor X₁₀)) (X₃.tensor X₄)))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerR (Word.assoc X₈ X₁₀ X₂) (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ (X₁₀.tensor X₂) (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₁₀ X₂ (X₃.tensor X₄))))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerR (Word.assocInv X₁ X₉ X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerR (Word.braid (X₁.tensor X₉) X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.assoc X₈ (X₁.tensor X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈
    (Word.assoc X₁ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))))).braids) rfl) (@id (((((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR
    (Word.braid X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR
    (Word.assoc X₅ (X₆.tensor X₇) X₄) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.whiskerL
    X₅ (Word.assoc X₆ X₇ X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor (X₇.tensor
    X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) (X₈.tensor
    (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ (X₈.tensor
    (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₈.tensor
    (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp
    (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
    X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₈ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerR (Word.braid X₈ X₉) X₁₀))))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈ X₁₀)))))))))).comp
    (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL
    X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂
    (X₅.tensor (X₆.tensor X₇)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ (X₅.tensor
    (X₆.tensor X₇))) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₂)
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂)) (X₃.tensor (X₄.tensor
    (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp
    (((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉))
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₂ (X₃.tensor X₄) X₉)
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₂.tensor (X₃.tensor X₄))
    X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₉ (X₂.tensor (X₃.tensor X₄))
    (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₂ (X₃.tensor X₄)
    (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₃ X₄
    (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL
    X₃ (Word.assocInv X₄ X₈ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ X₈) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₄ X₁₀)))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₈ (Word.braid X₄ X₁₀)))))))))).comp (((((Word.whiskerL X₁
    (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅
    (X₆.tensor X₇) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₉.tensor (X₂.tensor
    (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerR (Word.braid X₁ (X₅.tensor (X₆.tensor X₇))) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor
    (X₁₀.tensor X₄))))))).comp (((((Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₁) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp
    (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor
    (X₇.tensor X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₉.tensor
    (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₉.tensor (X₂.tensor (X₃.tensor
    (X₈.tensor (X₁₀.tensor X₄))))))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
    (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor X₁₀) X₄))))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerR (wR₁Tgt X₃ X₈ X₁₀) X₄))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₈ X₁₀ X₃) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₈ (X₁₀.tensor X₃) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₈ (Word.assoc X₁₀ X₃ X₄))))))))).comp ((((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₈ X₁₀ (X₃.tensor X₄)))))))).comp (Word.whiskerL
    X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₂ (X₈.tensor X₁₀) (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerR (Word.braid X₂ (X₈.tensor X₁₀)) (X₃.tensor X₄)))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerR (Word.assoc X₈ X₁₀ X₂) (X₃.tensor X₄))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ (X₁₀.tensor X₂) (X₃.tensor X₄)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₁₀ X₂ (X₃.tensor
    X₄))))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₁ X₉ X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₁.tensor X₉) X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp
    ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))))).braids = (xcLD1_V3 X₁ X₂ X₃ X₄ X₅
    X₆ X₇ X₈ X₉ X₁₀).braids) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]))) ≪≫
  (rebrConj (xcLD1_V3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLD1_V4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (((((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerR (Word.braid X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₄) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR
    (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅
    (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆
    (X₇.tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc
    X₇ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor
    (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor
    (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL
    X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₈ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerR (Word.braid X₈ X₉) X₁₀))))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈
    X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerR
    (Word.braid X₂ (X₅.tensor (X₆.tensor X₇))) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅
    (X₆.tensor X₇) X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂))
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp
    (((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉))
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₂ (X₃.tensor X₄) X₉)
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₂.tensor (X₃.tensor X₄))
    X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₉ (X₂.tensor (X₃.tensor X₄))
    (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₂ (X₃.tensor X₄)
    (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₃ X₄
    (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL
    X₃ (Word.assocInv X₄ X₈ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ X₈) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₄ X₁₀)))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₈ (Word.braid X₄ X₁₀)))))))))).comp (((((Word.whiskerL X₁
    (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅
    (X₆.tensor X₇) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₉.tensor (X₂.tensor
    (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerR (Word.braid X₁ (X₅.tensor (X₆.tensor X₇))) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor
    (X₁₀.tensor X₄))))))).comp (((((Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₁) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp
    (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor
    (X₇.tensor X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₉.tensor
    (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₉.tensor (X₂.tensor (X₃.tensor
    (X₈.tensor (X₁₀.tensor X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.assocInv X₃ X₈ (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
    X₂ (Word.whiskerR (Word.braid X₃ X₈) (X₁₀.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
    (Word.whiskerL X₂ (Word.assoc X₈ X₃ (X₁₀.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
    X₉ (Word.whiskerL X₂ (Word.whiskerL X₈ (Word.assocInv X₃ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₈ (Word.whiskerR (Word.braid X₃ X₁₀) X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₈ (Word.assoc X₁₀ X₃ X₄)))))))))).comp ((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₈ X₁₀ (X₃.tensor X₄)))))))).comp (Word.whiskerL
    X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₂ (X₈.tensor X₁₀) (X₃.tensor X₄))))))))) (tlW X₅ (tlW X₆ (tlW X₇
    (tlW X₁ (tlW X₉ (trW (hexRVar₁W X₂ X₈ X₁₀) (X₃.tensor X₄))))))) ((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
    X₉ (Word.whiskerR (Word.assoc X₈ X₁₀ X₂) (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
    X₉ (Word.assoc X₈ (X₁₀.tensor X₂) (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
    (Word.whiskerL X₈ (Word.assoc X₁₀ X₂ (X₃.tensor X₄))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv
    X₉ X₈ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor X₈) (X₁₀.tensor
    (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₁ X₉ X₈) (X₁₀.tensor (X₂.tensor
    (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₁.tensor X₉) X₈) (X₁₀.tensor (X₂.tensor
    (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))))
    (@id ((xcLD1_V3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids = ((((((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄
    (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄
    (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor
    (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ (X₅.tensor
    (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.assoc X₅ (X₆.tensor
    X₇) X₄) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄))
    (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) (X₈.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ (X₈.tensor (X₉.tensor
    X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅
    (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor
    X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor
    (X₈.tensor (X₉.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃
    (Word.whiskerL X₄ (Word.assocInv X₈ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerR (Word.braid X₈ X₉) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈ X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅
    (X₆.tensor X₇) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₃.tensor
    (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ (X₅.tensor (X₆.tensor X₇))) (X₃.tensor (X₄.tensor
    (X₉.tensor (X₈.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp
    (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅
    (Word.assoc X₆ (X₇.tensor X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₂ (X₃.tensor X₄) X₉) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₂.tensor (X₃.tensor X₄)) X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.assoc X₉ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₈ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ X₈) X₁₀))))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₄
    X₁₀)))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerL X₈ (Word.braid X₄ X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₉.tensor (X₂.tensor (X₃.tensor
    (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor
    X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerR
    (Word.braid X₁ (X₅.tensor (X₆.tensor X₇))) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (((((Word.whiskerR (Word.assoc X₅
    (X₆.tensor X₇) X₁) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)) (X₉.tensor
    (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor
    (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))))))).comp (((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₈ (X₁₀.tensor X₄)))))))).comp (Word.whiskerL
    X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ X₈) (X₁₀.tensor X₄))))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₈ X₃ (X₁₀.tensor X₄)))))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₈ (Word.assocInv X₃ X₁₀
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₈
    (Word.whiskerR (Word.braid X₃ X₁₀) X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
    (Word.whiskerL X₂ (Word.whiskerL X₈ (Word.assoc X₁₀ X₃ X₄)))))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₈ X₁₀ (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
    X₁ (Word.whiskerL X₉ (Word.assocInv X₂ (X₈.tensor X₁₀) (X₃.tensor X₄))))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.whiskerR (Word.braid X₂ (X₈.tensor X₁₀)) (X₃.tensor X₄))))))).comp ((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerR (Word.assoc X₈ X₁₀ X₂) (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ (X₁₀.tensor X₂) (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₁₀ X₂ (X₃.tensor X₄))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
    X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.assocInv X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR
    (Word.assocInv X₁ X₉ X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid
    (X₁.tensor X₉) X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor X₉)
    (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor
    (X₂.tensor (X₃.tensor X₄))))))))))))).braids) rfl) (@id (((((((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄
    (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄
    (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor
    (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ (X₅.tensor
    (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.assoc X₅ (X₆.tensor
    X₇) X₄) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄))
    (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) (X₈.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ (X₈.tensor (X₉.tensor
    X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅
    (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor
    X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor
    (X₈.tensor (X₉.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃
    (Word.whiskerL X₄ (Word.assocInv X₈ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerR (Word.braid X₈ X₉) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈ X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅
    (X₆.tensor X₇) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₃.tensor
    (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ (X₅.tensor (X₆.tensor X₇))) (X₃.tensor (X₄.tensor
    (X₉.tensor (X₈.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp
    (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅
    (Word.assoc X₆ (X₇.tensor X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₂ (X₃.tensor X₄) X₉) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₂.tensor (X₃.tensor X₄)) X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.assoc X₉ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₈ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ X₈) X₁₀))))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₄
    X₁₀)))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerL X₈ (Word.braid X₄ X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₉.tensor (X₂.tensor (X₃.tensor
    (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor
    X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerR
    (Word.braid X₁ (X₅.tensor (X₆.tensor X₇))) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (((((Word.whiskerR (Word.assoc X₅
    (X₆.tensor X₇) X₁) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)) (X₉.tensor
    (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor
    (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))))))).comp (((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₈ (X₁₀.tensor X₄)))))))).comp (Word.whiskerL
    X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ X₈) (X₁₀.tensor X₄))))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₈ X₃ (X₁₀.tensor X₄)))))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₈ (Word.assocInv X₃ X₁₀
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₈
    (Word.whiskerR (Word.braid X₃ X₁₀) X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
    (Word.whiskerL X₂ (Word.whiskerL X₈ (Word.assoc X₁₀ X₃ X₄)))))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₈ X₁₀ (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
    X₁ (Word.whiskerL X₉ (Word.assocInv X₂ (X₈.tensor X₁₀) (X₃.tensor X₄))))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.whiskerR (wR₁Tgt X₂ X₈ X₁₀) (X₃.tensor X₄))))))).comp ((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.whiskerR (Word.assoc X₈ X₁₀ X₂) (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.assoc X₈ (X₁₀.tensor X₂) (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₁₀ X₂ (X₃.tensor X₄))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
    X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁
    (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₁ X₉
    X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₁.tensor X₉) X₈)
    (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor X₉) (X₁₀.tensor
    (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor (X₂.tensor
    (X₃.tensor X₄))))))))))))).braids = (xcLD1_V4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids) (by simp only [Word.braids, Word.braidsAux, Obj.strands,
    List.append_assoc, List.nil_append, List.append_nil]))) ≪≫
  (rebrConj (xcLD1_V4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLD1_V5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (((((((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerR (Word.braid X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₄) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR
    (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅
    (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆
    (X₇.tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc
    X₇ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor
    (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor
    (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL
    X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₈ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerR (Word.braid X₈ X₉) X₁₀))))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈
    X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerR
    (Word.braid X₂ (X₅.tensor (X₆.tensor X₇))) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅
    (X₆.tensor X₇) X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂))
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp
    (((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉))
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₂ (X₃.tensor X₄) X₉)
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₂.tensor (X₃.tensor X₄))
    X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₉ (X₂.tensor (X₃.tensor X₄))
    (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₂ (X₃.tensor X₄)
    (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₃ X₄
    (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL
    X₃ (Word.assocInv X₄ X₈ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ X₈) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₄ X₁₀)))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₈ (Word.braid X₄ X₁₀)))))))))).comp (((((Word.whiskerL X₁
    (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅
    (X₆.tensor X₇) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₉.tensor (X₂.tensor
    (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerR (Word.braid X₁ (X₅.tensor (X₆.tensor X₇))) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor
    (X₁₀.tensor X₄))))))).comp (((((Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₁) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp
    (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor
    (X₇.tensor X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₉.tensor
    (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₉.tensor (X₂.tensor (X₃.tensor
    (X₈.tensor (X₁₀.tensor X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.assocInv X₃ X₈ (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
    X₂ (Word.whiskerR (Word.braid X₃ X₈) (X₁₀.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
    (Word.whiskerL X₂ (Word.assoc X₈ X₃ (X₁₀.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
    X₉ (Word.whiskerL X₂ (Word.whiskerL X₈ (Word.assocInv X₃ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₈ (Word.whiskerR (Word.braid X₃ X₁₀) X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₈ (Word.assoc X₁₀ X₃ X₄)))))))))).comp (((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₂ X₈ (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerR (Word.braid X₂ X₈) (X₁₀.tensor (X₃.tensor X₄))))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ X₂ (X₁₀.tensor (X₃.tensor X₄)))))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assocInv X₂ X₁₀ (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerR (Word.braid X₂
    X₁₀) (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc
    X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor (X₂.tensor
    (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₁ X₉ X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))
    (tlW X₅ (tlW X₆ (tlW X₇ (trW (hexSVar₁W X₁ X₉ X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))) ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.assoc X₈ (X₁.tensor X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈
    (Word.assoc X₁ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))) (@id ((xcLD1_V4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids = ((((((((((((((((((Word.whiskerL
    X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₄) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
    X₃ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅
    (Word.assoc X₆ (X₇.tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.assoc X₇ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆
    X₇ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor
    (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL
    X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₈ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerR (Word.braid X₈ X₉) X₁₀))))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈
    X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerR
    (Word.braid X₂ (X₅.tensor (X₆.tensor X₇))) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅
    (X₆.tensor X₇) X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂))
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp
    (((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉))
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₂ (X₃.tensor X₄) X₉)
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₂.tensor (X₃.tensor X₄))
    X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₉ (X₂.tensor (X₃.tensor X₄))
    (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₂ (X₃.tensor X₄)
    (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₃ X₄
    (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL
    X₃ (Word.assocInv X₄ X₈ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ X₈) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₄ X₁₀)))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₈ (Word.braid X₄ X₁₀)))))))))).comp (((((Word.whiskerL X₁
    (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅
    (X₆.tensor X₇) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₉.tensor (X₂.tensor
    (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerR (Word.braid X₁ (X₅.tensor (X₆.tensor X₇))) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor
    (X₁₀.tensor X₄))))))).comp (((((Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₁) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp
    (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor
    (X₇.tensor X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₉.tensor
    (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₉.tensor (X₂.tensor (X₃.tensor
    (X₈.tensor (X₁₀.tensor X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.assocInv X₃ X₈ (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
    X₂ (Word.whiskerR (Word.braid X₃ X₈) (X₁₀.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
    (Word.whiskerL X₂ (Word.assoc X₈ X₃ (X₁₀.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
    X₉ (Word.whiskerL X₂ (Word.whiskerL X₈ (Word.assocInv X₃ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₈ (Word.whiskerR (Word.braid X₃ X₁₀) X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₈ (Word.assoc X₁₀ X₃ X₄)))))))))).comp (((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₂ X₈ (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerR (Word.braid X₂ X₈) (X₁₀.tensor (X₃.tensor X₄))))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ X₂ (X₁₀.tensor (X₃.tensor X₄)))))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assocInv X₂ X₁₀ (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerR (Word.braid X₂
    X₁₀) (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc
    X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor (X₂.tensor
    (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₁ X₉ X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄))))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₁.tensor X₉) X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))).braids) rfl) (@id
    (((((((((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))))).comp
    (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₄) (X₈.tensor (X₉.tensor X₁₀)))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
    X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃
    (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ (X₅.tensor
    (X₆.tensor X₇))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₃)
    (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃)) (X₄.tensor
    (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))).comp
    (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₈ X₉
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄
    (Word.whiskerR (Word.braid X₈ X₉) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈ X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₃.tensor (X₄.tensor
    (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ (X₅.tensor (X₆.tensor X₇))) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp
    (((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁
    (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅
    (X₆.tensor (X₇.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂)
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor
    (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv
    X₃ (X₄.tensor X₉) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor
    (X₄.tensor X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂
    (Word.assocInv X₃ X₄ X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv
    X₂ (X₃.tensor X₄) X₉) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid
    (X₂.tensor (X₃.tensor X₄)) X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₉
    (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc
    X₂ (X₃.tensor X₄) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.assoc X₃ X₄ (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL
    X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₈ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉
    (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ X₈) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₄ X₁₀)))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₈ (Word.braid X₄ X₁₀)))))))))).comp
    (((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁
    (Word.assocInv X₅ (X₆.tensor X₇) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇))
    (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerR (Word.braid X₁ (X₅.tensor (X₆.tensor X₇))) (X₉.tensor (X₂.tensor
    (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (((((Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₁) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor
    (X₁₀.tensor X₄)))))).comp (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp
    (Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆
    (X₇.tensor X₁) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₉.tensor
    (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
    (Word.whiskerL X₂ (Word.assocInv X₃ X₈ (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
    X₉ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ X₈) (X₁₀.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₈ X₃ (X₁₀.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
    X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₈ (Word.assocInv X₃ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₈ (Word.whiskerR (Word.braid X₃ X₁₀) X₄))))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₈ (Word.assoc X₁₀ X₃ X₄)))))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₂ X₈ (X₁₀.tensor (X₃.tensor X₄)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerR (Word.braid X₂ X₈) (X₁₀.tensor (X₃.tensor
    X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ X₂ (X₁₀.tensor (X₃.tensor
    X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assocInv X₂ X₁₀
    (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerR
    (Word.braid X₂ X₁₀) (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈
    (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor
    (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor
    (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₁ X₉ X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄))))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (wS₁Tgt X₁ X₉ X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp
    ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))).braids = (xcLD1_V5 X₁ X₂ X₃ X₄ X₅
    X₆ X₇ X₈ X₉ X₁₀).braids) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]))) ≪≫
  (rebrConj (xcLD1_V5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLD1_V6 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso ((((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerR (Word.braid X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₄) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR
    (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅
    (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆
    (X₇.tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc
    X₇ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor
    (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor
    (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL
    X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₈ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerR (Word.braid X₈ X₉) X₁₀))))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈
    X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerR
    (Word.braid X₂ (X₅.tensor (X₆.tensor X₇))) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅
    (X₆.tensor X₇) X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂))
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp
    (((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉))
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₂ (X₃.tensor X₄) X₉)
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₂.tensor (X₃.tensor X₄))
    X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₉ (X₂.tensor (X₃.tensor X₄))
    (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₂ (X₃.tensor X₄)
    (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₃ X₄
    (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL
    X₃ (Word.assocInv X₄ X₈ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ X₈) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₄ X₁₀)))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₈ (Word.braid X₄ X₁₀)))))))))).comp (((((Word.whiskerL X₁
    (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅
    (X₆.tensor X₇) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₉.tensor (X₂.tensor
    (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerR (Word.braid X₁ (X₅.tensor (X₆.tensor X₇))) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor
    (X₁₀.tensor X₄))))))).comp (((((Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₁) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp
    (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor
    (X₇.tensor X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₉.tensor
    (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₉.tensor (X₂.tensor (X₃.tensor
    (X₈.tensor (X₁₀.tensor X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.assocInv X₃ X₈ (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
    X₂ (Word.whiskerR (Word.braid X₃ X₈) (X₁₀.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
    (Word.whiskerL X₂ (Word.assoc X₈ X₃ (X₁₀.tensor X₄)))))))))).comp ((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.assocInv X₂ X₈ (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.assocInv X₉ (X₂.tensor X₈) (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor
    (X₂.tensor X₈)) (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor (X₂.tensor X₈)))
    (X₃.tensor (X₁₀.tensor X₄)))))).comp (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor X₈)))) (X₃.tensor (X₁₀.tensor
    X₄))))).comp (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor X₈))))) (X₃.tensor (X₁₀.tensor X₄))))) (icW' (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.braid X₂ X₈)))))) (((Word.assocInv X₃ X₁₀ X₄).comp (Word.whiskerR (Word.braid
    X₃ X₁₀) X₄)).comp (Word.assoc X₁₀ X₃ X₄))) (((((((((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor X₂))))) (X₁₀.tensor (X₃.tensor
    X₄))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor X₂)))) (X₁₀.tensor (X₃.tensor X₄))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₉.tensor (X₈.tensor X₂))) (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.assoc X₁ (X₉.tensor (X₈.tensor X₂)) (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.assoc X₉ (X₈.tensor X₂) (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
    X₁ (Word.whiskerL X₉ (Word.assoc X₈ X₂ (X₁₀.tensor (X₃.tensor X₄))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
    X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerR (Word.braid X₂ X₁₀) (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
    X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₉ X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
    X₇ (Word.whiskerL X₁ (Word.assoc X₈ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR
    (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁
    (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))) (@id ((xcLD1_V5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids = (((((((((((((((Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₄) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
    X₃ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅
    (Word.assoc X₆ (X₇.tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.assoc X₇ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆
    X₇ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor
    (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL
    X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₈ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerR (Word.braid X₈ X₉) X₁₀))))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈
    X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerR
    (Word.braid X₂ (X₅.tensor (X₆.tensor X₇))) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅
    (X₆.tensor X₇) X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂))
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp
    (((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉))
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₂ (X₃.tensor X₄) X₉)
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₂.tensor (X₃.tensor X₄))
    X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₉ (X₂.tensor (X₃.tensor X₄))
    (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₂ (X₃.tensor X₄)
    (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₃ X₄
    (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL
    X₃ (Word.assocInv X₄ X₈ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ X₈) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₄ X₁₀)))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₈ (Word.braid X₄ X₁₀)))))))))).comp (((((Word.whiskerL X₁
    (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅
    (X₆.tensor X₇) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₉.tensor (X₂.tensor
    (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerR (Word.braid X₁ (X₅.tensor (X₆.tensor X₇))) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor
    (X₁₀.tensor X₄))))))).comp (((((Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₁) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp
    (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor
    (X₇.tensor X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₉.tensor
    (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₉.tensor (X₂.tensor (X₃.tensor
    (X₈.tensor (X₁₀.tensor X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.assocInv X₃ X₈ (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
    X₂ (Word.whiskerR (Word.braid X₃ X₈) (X₁₀.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
    (Word.whiskerL X₂ (Word.assoc X₈ X₃ (X₁₀.tensor X₄)))))))))).comp ((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.assocInv X₂ X₈ (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.assocInv X₉ (X₂.tensor X₈) (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor
    (X₂.tensor X₈)) (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor (X₂.tensor X₈)))
    (X₃.tensor (X₁₀.tensor X₄)))))).comp (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor X₈)))) (X₃.tensor (X₁₀.tensor
    X₄))))).comp (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor X₈))))) (X₃.tensor (X₁₀.tensor X₄))))).comp ((icSrc (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.braid X₂ X₈)))))) (((Word.assocInv X₃ X₁₀ X₄).comp (Word.whiskerR (Word.braid
    X₃ X₁₀) X₄)).comp (Word.assoc X₁₀ X₃ X₄))).comp (((((((((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor X₂))))) (X₁₀.tensor
    (X₃.tensor X₄))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor X₂)))) (X₁₀.tensor (X₃.tensor X₄))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₉.tensor (X₈.tensor X₂))) (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ (X₉.tensor (X₈.tensor X₂)) (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₉ (X₈.tensor X₂) (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
    X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ X₂ (X₁₀.tensor (X₃.tensor X₄))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
    X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerR (Word.braid X₂ X₁₀) (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₉ X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₈ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))).braids) rfl) (@id ((((((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerR (Word.braid X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₄) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR
    (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅
    (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆
    (X₇.tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc
    X₇ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor
    (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor
    (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL
    X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₈ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerR (Word.braid X₈ X₉) X₁₀))))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈
    X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerR
    (Word.braid X₂ (X₅.tensor (X₆.tensor X₇))) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅
    (X₆.tensor X₇) X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂))
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp
    (((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉))
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₂ (X₃.tensor X₄) X₉)
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₂.tensor (X₃.tensor X₄))
    X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₉ (X₂.tensor (X₃.tensor X₄))
    (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₂ (X₃.tensor X₄)
    (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₃ X₄
    (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL
    X₃ (Word.assocInv X₄ X₈ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ X₈) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₄ X₁₀)))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₈ (Word.braid X₄ X₁₀)))))))))).comp (((((Word.whiskerL X₁
    (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅
    (X₆.tensor X₇) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₉.tensor (X₂.tensor
    (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerR (Word.braid X₁ (X₅.tensor (X₆.tensor X₇))) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor
    (X₁₀.tensor X₄))))))).comp (((((Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₁) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp
    (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor
    (X₇.tensor X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₉.tensor
    (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₉.tensor (X₂.tensor (X₃.tensor
    (X₈.tensor (X₁₀.tensor X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.assocInv X₃ X₈ (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
    X₂ (Word.whiskerR (Word.braid X₃ X₈) (X₁₀.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
    (Word.whiskerL X₂ (Word.assoc X₈ X₃ (X₁₀.tensor X₄)))))))))).comp ((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.assocInv X₂ X₈ (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.assocInv X₉ (X₂.tensor X₈) (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor
    (X₂.tensor X₈)) (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor (X₂.tensor X₈)))
    (X₃.tensor (X₁₀.tensor X₄)))))).comp (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor X₈)))) (X₃.tensor (X₁₀.tensor
    X₄))))).comp (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor X₈))))) (X₃.tensor (X₁₀.tensor X₄))))).comp ((icTgt (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.braid X₂ X₈)))))) (((Word.assocInv X₃ X₁₀ X₄).comp (Word.whiskerR (Word.braid
    X₃ X₁₀) X₄)).comp (Word.assoc X₁₀ X₃ X₄))).comp (((((((((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor X₂))))) (X₁₀.tensor
    (X₃.tensor X₄))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor X₂)))) (X₁₀.tensor (X₃.tensor X₄))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₉.tensor (X₈.tensor X₂))) (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ (X₉.tensor (X₈.tensor X₂)) (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₉ (X₈.tensor X₂) (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
    X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ X₂ (X₁₀.tensor (X₃.tensor X₄))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
    X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerR (Word.braid X₂ X₁₀) (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₉ X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₈ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))).braids = (xcLD1_V6 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids) (by simp only
    [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])))

/-- Factors 6–12 of `xcLD1_slot`: the frame merges `⟦3▷8⟧⟦2▷8⟧ → ⟦(2 3)▷8⟧`, `⟦3▷10⟧⟦2▷10⟧ → ⟦(2 3)▷10⟧` and the merged-letter
interchanges D1.4–D1.8 (the D1 tail). -/
def xL_rpD1_tail (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : (xcLD1_V6 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).eval ≅ (xcLD1_Wend X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).eval :=
  (rebrConj (xcLD1_V6 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLD1_V7 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerR (Word.braid X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₄) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR
    (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅
    (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆
    (X₇.tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc
    X₇ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor
    (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor
    (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL
    X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₈ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerR (Word.braid X₈ X₉) X₁₀))))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈
    X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerR
    (Word.braid X₂ (X₅.tensor (X₆.tensor X₇))) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅
    (X₆.tensor X₇) X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂))
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp
    (((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉))
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₂ (X₃.tensor X₄) X₉)
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₂.tensor (X₃.tensor X₄))
    X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₉ (X₂.tensor (X₃.tensor X₄))
    (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₂ (X₃.tensor X₄)
    (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₃ X₄
    (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL
    X₃ (Word.assocInv X₄ X₈ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ X₈) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₄ X₁₀)))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₈ (Word.braid X₄ X₁₀)))))))))).comp (((((Word.whiskerL X₁
    (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅
    (X₆.tensor X₇) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₉.tensor (X₂.tensor
    (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerR (Word.braid X₁ (X₅.tensor (X₆.tensor X₇))) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor
    (X₁₀.tensor X₄))))))).comp (((((Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₁) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp
    (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor
    (X₇.tensor X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₉.tensor
    (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₉.tensor (X₂.tensor (X₃.tensor
    (X₈.tensor (X₁₀.tensor X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.assocInv X₃ X₈ (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv
    X₂ (X₃.tensor X₈) (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerR
    (Word.assocInv X₂ X₃ X₈) (X₁₀.tensor X₄))))))))) (tlW X₅ (tlW X₆ (tlW X₇ (tlW X₁ (tlW X₉ (trW (hexSVar₁W X₂ X₃ X₈).symm (X₁₀.tensor X₄)))))))
    ((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ (X₂.tensor X₃) (X₁₀.tensor X₄))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₂ X₃ (X₁₀.tensor X₄))))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerL X₂
    (Word.whiskerR (Word.braid X₃ X₁₀) X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
    (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assoc X₁₀ X₃ X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
    X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerR (Word.braid X₂ X₁₀) (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
    X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₉ X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
    X₇ (Word.whiskerL X₁ (Word.assoc X₈ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR
    (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁
    (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))) (@id ((xcLD1_V6 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids = ((((((((((((((Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₄) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
    X₃ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅
    (Word.assoc X₆ (X₇.tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.assoc X₇ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆
    X₇ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor
    (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL
    X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₈ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerR (Word.braid X₈ X₉) X₁₀))))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈
    X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerR
    (Word.braid X₂ (X₅.tensor (X₆.tensor X₇))) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅
    (X₆.tensor X₇) X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂))
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp
    (((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉))
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₂ (X₃.tensor X₄) X₉)
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₂.tensor (X₃.tensor X₄))
    X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₉ (X₂.tensor (X₃.tensor X₄))
    (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₂ (X₃.tensor X₄)
    (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₃ X₄
    (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL
    X₃ (Word.assocInv X₄ X₈ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ X₈) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₄ X₁₀)))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₈ (Word.braid X₄ X₁₀)))))))))).comp (((((Word.whiskerL X₁
    (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅
    (X₆.tensor X₇) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₉.tensor (X₂.tensor
    (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerR (Word.braid X₁ (X₅.tensor (X₆.tensor X₇))) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor
    (X₁₀.tensor X₄))))))).comp (((((Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₁) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp
    (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor
    (X₇.tensor X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₉.tensor
    (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₉.tensor (X₂.tensor (X₃.tensor
    (X₈.tensor (X₁₀.tensor X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.assocInv X₃ X₈ (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv
    X₂ (X₃.tensor X₈) (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerR
    (Word.assocInv X₂ X₃ X₈) (X₁₀.tensor X₄))))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
    (Word.whiskerR (wS₁Tgt X₂ X₃ X₈) (X₁₀.tensor X₄))))))).comp ((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
    (Word.assoc X₈ (X₂.tensor X₃) (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
    (Word.whiskerL X₈ (Word.assoc X₂ X₃ (X₁₀.tensor X₄))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
    X₉ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ X₁₀) X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assoc X₁₀ X₃ X₄)))))))))).comp (((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp (Word.whiskerL
    X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerR (Word.braid X₂ X₁₀) (X₃.tensor X₄))))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₉ X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₈ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))).braids) rfl) (@id
    (((((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))))).comp
    (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₄) (X₈.tensor (X₉.tensor X₁₀)))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
    X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃
    (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ (X₅.tensor
    (X₆.tensor X₇))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₃)
    (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃)) (X₄.tensor
    (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))).comp
    (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₈ X₉
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄
    (Word.whiskerR (Word.braid X₈ X₉) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈ X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₃.tensor (X₄.tensor
    (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ (X₅.tensor (X₆.tensor X₇))) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp
    (((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁
    (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅
    (X₆.tensor (X₇.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂)
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor
    (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv
    X₃ (X₄.tensor X₉) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor
    (X₄.tensor X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂
    (Word.assocInv X₃ X₄ X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv
    X₂ (X₃.tensor X₄) X₉) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid
    (X₂.tensor (X₃.tensor X₄)) X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₉
    (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc
    X₂ (X₃.tensor X₄) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.assoc X₃ X₄ (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL
    X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₈ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉
    (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ X₈) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₄ X₁₀)))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₈ (Word.braid X₄ X₁₀)))))))))).comp
    (((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁
    (Word.assocInv X₅ (X₆.tensor X₇) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇))
    (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerR (Word.braid X₁ (X₅.tensor (X₆.tensor X₇))) (X₉.tensor (X₂.tensor
    (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (((((Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₁) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor
    (X₁₀.tensor X₄)))))).comp (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp
    (Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆
    (X₇.tensor X₁) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₉.tensor
    (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
    (Word.whiskerL X₂ (Word.assocInv X₃ X₈ (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
    X₉ (Word.assocInv X₂ (X₃.tensor X₈) (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
    (Word.whiskerR (Word.assocInv X₂ X₃ X₈) (X₁₀.tensor X₄))))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.whiskerR (Word.braid (X₂.tensor X₃) X₈) (X₁₀.tensor X₄))))))).comp ((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ (X₂.tensor X₃) (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₂ X₃ (X₁₀.tensor X₄))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
    X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ X₁₀) X₄))))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assoc X₁₀ X₃
    X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assocInv X₂ X₁₀
    (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerR
    (Word.braid X₂ X₁₀) (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈
    (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor
    (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₉ X₈) (X₁₀.tensor
    (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₈ X₉ (X₁₀.tensor (X₂.tensor
    (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))).braids
    = (xcLD1_V7 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append,
    List.append_nil]))) ≪≫
  (rebrConj (xcLD1_V7 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLD1_V8 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso ((((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerR (Word.braid X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₄) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR
    (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅
    (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆
    (X₇.tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc
    X₇ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor
    (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor
    (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL
    X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₈ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerR (Word.braid X₈ X₉) X₁₀))))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈
    X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerR
    (Word.braid X₂ (X₅.tensor (X₆.tensor X₇))) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅
    (X₆.tensor X₇) X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂))
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp
    (((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉))
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₂ (X₃.tensor X₄) X₉)
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₂.tensor (X₃.tensor X₄))
    X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₉ (X₂.tensor (X₃.tensor X₄))
    (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₂ (X₃.tensor X₄)
    (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₃ X₄
    (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL
    X₃ (Word.assocInv X₄ X₈ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ X₈) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₄ X₁₀)))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₈ (Word.braid X₄ X₁₀)))))))))).comp (((((Word.whiskerL X₁
    (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅
    (X₆.tensor X₇) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₉.tensor (X₂.tensor
    (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerR (Word.braid X₁ (X₅.tensor (X₆.tensor X₇))) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor
    (X₁₀.tensor X₄))))))).comp (((((Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₁) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp
    (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor
    (X₇.tensor X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₉.tensor
    (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₉.tensor (X₂.tensor (X₃.tensor
    (X₈.tensor (X₁₀.tensor X₄))))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.assocInv X₃ X₈ (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv
    X₂ (X₃.tensor X₈) (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerR
    (Word.assocInv X₂ X₃ X₈) (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
    (Word.whiskerR (Word.braid (X₂.tensor X₃) X₈) (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.assoc X₈ (X₂.tensor X₃) (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₂ X₃ (X₁₀.tensor X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
    X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assocInv X₂ (X₃.tensor X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
    X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerR (Word.assocInv X₂ X₃ X₁₀) X₄))))))))) (tlW X₅ (tlW X₆ (tlW X₇ (tlW X₁ (tlW X₉ (tlW
    X₈ (trW (hexSVar₁W X₂ X₃ X₁₀).symm X₄))))))) ((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈
    (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈
    (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈
    (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₉ X₈)
    (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₈ X₉ (X₁₀.tensor
    (X₂.tensor (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor
    (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor
    (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄))))))))))) (@id ((xcLD1_V7 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids = (((((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL
    X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄
    (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor
    (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ (X₅.tensor
    (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.assoc X₅ (X₆.tensor
    X₇) X₄) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄))
    (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) (X₈.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ (X₈.tensor (X₉.tensor
    X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅
    (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor
    X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor
    (X₈.tensor (X₉.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃
    (Word.whiskerL X₄ (Word.assocInv X₈ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerR (Word.braid X₈ X₉) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈ X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅
    (X₆.tensor X₇) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₃.tensor
    (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ (X₅.tensor (X₆.tensor X₇))) (X₃.tensor (X₄.tensor
    (X₉.tensor (X₈.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp
    (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅
    (Word.assoc X₆ (X₇.tensor X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₂ (X₃.tensor X₄) X₉) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₂.tensor (X₃.tensor X₄)) X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.assoc X₉ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₈ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ X₈) X₁₀))))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₄
    X₁₀)))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerL X₈ (Word.braid X₄ X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₉.tensor (X₂.tensor (X₃.tensor
    (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor
    X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerR
    (Word.braid X₁ (X₅.tensor (X₆.tensor X₇))) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (((((Word.whiskerR (Word.assoc X₅
    (X₆.tensor X₇) X₁) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)) (X₉.tensor
    (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor
    (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))))))).comp (((((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₈ (X₁₀.tensor X₄)))))))).comp (Word.whiskerL
    X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor X₈) (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerR (Word.assocInv X₂ X₃ X₈) (X₁₀.tensor X₄)))))))).comp (Word.whiskerL
    X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerR (Word.braid (X₂.tensor X₃) X₈) (X₁₀.tensor X₄)))))))).comp
    ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ (X₂.tensor X₃) (X₁₀.tensor X₄))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₂ X₃ (X₁₀.tensor
    X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerL X₂
    (Word.assocInv X₃ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈
    (Word.assocInv X₂ (X₃.tensor X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
    X₈ (Word.whiskerR (Word.assocInv X₂ X₃ X₁₀) X₄))))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
    (Word.whiskerL X₈ (Word.whiskerR (wS₁Tgt X₂ X₃ X₁₀) X₄))))))).comp ((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₉ X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
    X₇ (Word.whiskerL X₁ (Word.assoc X₈ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR
    (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁
    (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))).braids) rfl) (@id ((((((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR
    (Word.braid X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR
    (Word.assoc X₅ (X₆.tensor X₇) X₄) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.whiskerL
    X₅ (Word.assoc X₆ X₇ X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor (X₇.tensor
    X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) (X₈.tensor
    (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ (X₈.tensor
    (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₈.tensor
    (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp
    (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
    X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₈ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerR (Word.braid X₈ X₉) X₁₀))))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈ X₁₀)))))))))).comp
    (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL
    X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂
    (X₅.tensor (X₆.tensor X₇)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ (X₅.tensor
    (X₆.tensor X₇))) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₂)
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂)) (X₃.tensor (X₄.tensor
    (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp
    (((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉))
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₂ (X₃.tensor X₄) X₉)
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₂.tensor (X₃.tensor X₄))
    X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₉ (X₂.tensor (X₃.tensor X₄))
    (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₂ (X₃.tensor X₄)
    (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₃ X₄
    (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL
    X₃ (Word.assocInv X₄ X₈ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ X₈) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₄ X₁₀)))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₈ (Word.braid X₄ X₁₀)))))))))).comp (((((Word.whiskerL X₁
    (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅
    (X₆.tensor X₇) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₉.tensor (X₂.tensor
    (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerR (Word.braid X₁ (X₅.tensor (X₆.tensor X₇))) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor
    (X₁₀.tensor X₄))))))).comp (((((Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₁) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp
    (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor
    (X₇.tensor X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₉.tensor
    (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₉.tensor (X₂.tensor (X₃.tensor
    (X₈.tensor (X₁₀.tensor X₄))))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.assocInv X₃ X₈ (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv
    X₂ (X₃.tensor X₈) (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerR
    (Word.assocInv X₂ X₃ X₈) (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
    (Word.whiskerR (Word.braid (X₂.tensor X₃) X₈) (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.assoc X₈ (X₂.tensor X₃) (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₂ X₃ (X₁₀.tensor X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
    X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assocInv X₂ (X₃.tensor X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
    X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerR (Word.assocInv X₂ X₃ X₁₀) X₄))))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerR (Word.braid (X₂.tensor X₃) X₁₀) X₄))))))).comp ((((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₉ X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₈ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))).braids = (xcLD1_V8 X₁
    X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]))) ≪≫
  (rebrConj (xcLD1_V8 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLD1_V9 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso ((((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerR (Word.braid X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₄) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR
    (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅
    (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆
    (X₇.tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc
    X₇ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor
    (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor
    (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL
    X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₈ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerR (Word.braid X₈ X₉) X₁₀))))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈
    X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerR
    (Word.braid X₂ (X₅.tensor (X₆.tensor X₇))) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅
    (X₆.tensor X₇) X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂))
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp
    (((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉))
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₂ (X₃.tensor X₄) X₉)
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₂.tensor (X₃.tensor X₄))
    X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₉ (X₂.tensor (X₃.tensor X₄))
    (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₂ (X₃.tensor X₄)
    (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₃ X₄
    (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL
    X₃ (Word.assocInv X₄ X₈ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ X₈) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₄ X₁₀)))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₈ (Word.braid X₄ X₁₀)))))))))).comp (((((Word.whiskerL X₁
    (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅
    (X₆.tensor X₇) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₉.tensor (X₂.tensor
    (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerR (Word.braid X₁ (X₅.tensor (X₆.tensor X₇))) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor
    (X₁₀.tensor X₄))))))).comp (((((Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₁) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp
    (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor
    (X₇.tensor X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₉.tensor
    (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₉.tensor (X₂.tensor (X₃.tensor
    (X₈.tensor (X₁₀.tensor X₄))))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.assocInv X₃ X₈ (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv
    X₂ (X₃.tensor X₈) (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerR
    (Word.assocInv X₂ X₃ X₈) (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
    (Word.whiskerR (Word.braid (X₂.tensor X₃) X₈) (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.assoc X₈ (X₂.tensor X₃) (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₂ X₃ (X₁₀.tensor X₄))))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.assocInv X₁ (X₉.tensor X₈) (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor
    (X₉.tensor X₈)) (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor X₈))) (X₂.tensor
    (X₃.tensor (X₁₀.tensor X₄)))))).comp (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor X₈)))) (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))) (icW'
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.braid X₉ X₈))))) (((((Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)).comp
    (Word.assocInv X₂ (X₃.tensor X₁₀) X₄)).comp (Word.whiskerR (Word.assocInv X₂ X₃ X₁₀) X₄)).comp (Word.whiskerR (Word.braid (X₂.tensor X₃) X₁₀) X₄)).comp
    ((Word.assoc X₁₀ (X₂.tensor X₃) X₄).comp (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))) ((((((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₈.tensor
    X₉)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₈.tensor X₉))) (X₁₀.tensor (X₂.tensor
    (X₃.tensor X₄)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₈.tensor X₉)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ (X₈.tensor X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₈ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))) (@id ((xcLD1_V8 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids =
    (((((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))))).comp
    (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₄) (X₈.tensor (X₉.tensor X₁₀)))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
    X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃
    (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ (X₅.tensor
    (X₆.tensor X₇))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₃)
    (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃)) (X₄.tensor
    (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))).comp
    (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₈ X₉
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄
    (Word.whiskerR (Word.braid X₈ X₉) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈ X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₃.tensor (X₄.tensor
    (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ (X₅.tensor (X₆.tensor X₇))) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp
    (((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁
    (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅
    (X₆.tensor (X₇.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂)
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor
    (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv
    X₃ (X₄.tensor X₉) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor
    (X₄.tensor X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂
    (Word.assocInv X₃ X₄ X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv
    X₂ (X₃.tensor X₄) X₉) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid
    (X₂.tensor (X₃.tensor X₄)) X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₉
    (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc
    X₂ (X₃.tensor X₄) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.assoc X₃ X₄ (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL
    X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₈ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉
    (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ X₈) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₄ X₁₀)))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₈ (Word.braid X₄ X₁₀)))))))))).comp
    (((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁
    (Word.assocInv X₅ (X₆.tensor X₇) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇))
    (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerR (Word.braid X₁ (X₅.tensor (X₆.tensor X₇))) (X₉.tensor (X₂.tensor
    (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (((((Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₁) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor
    (X₁₀.tensor X₄)))))).comp (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp
    (Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆
    (X₇.tensor X₁) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₉.tensor
    (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
    X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₈ (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor X₈) (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.whiskerR (Word.assocInv X₂ X₃ X₈) (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
    X₁ (Word.whiskerL X₉ (Word.whiskerR (Word.braid (X₂.tensor X₃) X₈) (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ (X₂.tensor X₃) (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₂ X₃ (X₁₀.tensor X₄))))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor X₈) (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇
    (X₁.tensor (X₉.tensor X₈)) (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor X₈)))
    (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))).comp (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor X₈)))) (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄)))))).comp ((icSrc (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.braid X₉ X₈))))) (((((Word.whiskerL X₂ (Word.assocInv
    X₃ X₁₀ X₄)).comp (Word.assocInv X₂ (X₃.tensor X₁₀) X₄)).comp (Word.whiskerR (Word.assocInv X₂ X₃ X₁₀) X₄)).comp (Word.whiskerR (Word.braid (X₂.tensor X₃)
    X₁₀) X₄)).comp ((Word.assoc X₁₀ (X₂.tensor X₃) X₄).comp (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))).comp ((((((Word.assoc X₅ (X₆.tensor (X₇.tensor
    (X₁.tensor (X₈.tensor X₉)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₈.tensor X₉)))
    (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₈.tensor X₉)) (X₁₀.tensor (X₂.tensor
    (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ (X₈.tensor X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₈ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))).braids) rfl) (@id
    ((((((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))))).comp
    (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₄) (X₈.tensor (X₉.tensor X₁₀)))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
    X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃
    (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ (X₅.tensor
    (X₆.tensor X₇))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₃)
    (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃)) (X₄.tensor
    (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))).comp
    (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₈ X₉
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄
    (Word.whiskerR (Word.braid X₈ X₉) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈ X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₃.tensor (X₄.tensor
    (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ (X₅.tensor (X₆.tensor X₇))) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp
    (((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁
    (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅
    (X₆.tensor (X₇.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂)
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor
    (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv
    X₃ (X₄.tensor X₉) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor
    (X₄.tensor X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂
    (Word.assocInv X₃ X₄ X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv
    X₂ (X₃.tensor X₄) X₉) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid
    (X₂.tensor (X₃.tensor X₄)) X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₉
    (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc
    X₂ (X₃.tensor X₄) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.assoc X₃ X₄ (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL
    X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₈ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉
    (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ X₈) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₄ X₁₀)))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₈ (Word.braid X₄ X₁₀)))))))))).comp
    (((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁
    (Word.assocInv X₅ (X₆.tensor X₇) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇))
    (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerR (Word.braid X₁ (X₅.tensor (X₆.tensor X₇))) (X₉.tensor (X₂.tensor
    (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (((((Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₁) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor
    (X₁₀.tensor X₄)))))).comp (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp
    (Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆
    (X₇.tensor X₁) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₉.tensor
    (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
    X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₈ (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor X₈) (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.whiskerR (Word.assocInv X₂ X₃ X₈) (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
    X₁ (Word.whiskerL X₉ (Word.whiskerR (Word.braid (X₂.tensor X₃) X₈) (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ (X₂.tensor X₃) (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₂ X₃ (X₁₀.tensor X₄))))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor X₈) (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇
    (X₁.tensor (X₉.tensor X₈)) (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor X₈)))
    (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))).comp (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor X₈)))) (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄)))))).comp ((icTgt (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.braid X₉ X₈))))) (((((Word.whiskerL X₂ (Word.assocInv
    X₃ X₁₀ X₄)).comp (Word.assocInv X₂ (X₃.tensor X₁₀) X₄)).comp (Word.whiskerR (Word.assocInv X₂ X₃ X₁₀) X₄)).comp (Word.whiskerR (Word.braid (X₂.tensor X₃)
    X₁₀) X₄)).comp ((Word.assoc X₁₀ (X₂.tensor X₃) X₄).comp (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))).comp ((((((Word.assoc X₅ (X₆.tensor (X₇.tensor
    (X₁.tensor (X₈.tensor X₉)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₈.tensor X₉)))
    (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₈.tensor X₉)) (X₁₀.tensor (X₂.tensor
    (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ (X₈.tensor X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₈ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))).braids = (xcLD1_V9 X₁
    X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]))) ≪≫
  (rebrConj (xcLD1_V9 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLD1_V10 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso ((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerR (Word.braid X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₄) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR
    (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅
    (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆
    (X₇.tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc
    X₇ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor
    (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor
    (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL
    X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₈ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerR (Word.braid X₈ X₉) X₁₀))))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈
    X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerR
    (Word.braid X₂ (X₅.tensor (X₆.tensor X₇))) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅
    (X₆.tensor X₇) X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂))
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp
    (((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉))
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₂ (X₃.tensor X₄) X₉)
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₂.tensor (X₃.tensor X₄))
    X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₉ (X₂.tensor (X₃.tensor X₄))
    (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₂ (X₃.tensor X₄)
    (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₃ X₄
    (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL
    X₃ (Word.assocInv X₄ X₈ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ X₈) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₄ X₁₀)))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₈ (Word.braid X₄ X₁₀)))))))))).comp (((Word.whiskerL X₁
    (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅
    (X₆.tensor X₇) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₉.tensor (X₂.tensor
    (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))) (icW' ((Word.braid X₁ (X₅.tensor (X₆.tensor X₇))).comp ((Word.assoc X₅ (X₆.tensor X₇) X₁).comp (Word.whiskerL
    X₅ (Word.assoc X₆ X₇ X₁)))) (((((Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₈ (X₁₀.tensor X₄)))).comp (Word.whiskerL X₉ (Word.assocInv X₂
    (X₃.tensor X₈) (X₁₀.tensor X₄)))).comp (Word.whiskerL X₉ (Word.whiskerR (Word.assocInv X₂ X₃ X₈) (X₁₀.tensor X₄)))).comp (Word.whiskerL X₉ (Word.whiskerR
    (Word.braid (X₂.tensor X₃) X₈) (X₁₀.tensor X₄)))).comp ((Word.whiskerL X₉ (Word.assoc X₈ (X₂.tensor X₃) (X₁₀.tensor X₄))).comp (Word.whiskerL X₉
    (Word.whiskerL X₈ (Word.assoc X₂ X₃ (X₁₀.tensor X₄))))))).symm ((((((Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₉.tensor (X₈.tensor (X₂.tensor (X₃.tensor
    (X₁₀.tensor X₄)))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₉.tensor (X₈.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₉.tensor (X₈.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))))).comp (((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₉ X₈) (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))))).comp (Word.whiskerL
    X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₈ X₉ (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))))).comp (((((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor X₁₀)
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.assocInv
    X₂ X₃ X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR
    (Word.braid (X₂.tensor X₃) X₁₀) X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL
    X₉ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL
    X₉ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor
    (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor
    (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor
    (X₂.tensor (X₃.tensor X₄))))))))))) (@id ((xcLD1_V9 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids = (((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
    X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR
    (Word.braid X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR
    (Word.assoc X₅ (X₆.tensor X₇) X₄) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.whiskerL
    X₅ (Word.assoc X₆ X₇ X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor (X₇.tensor
    X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) (X₈.tensor
    (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ (X₈.tensor
    (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₈.tensor
    (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp
    (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
    X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₈ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerR (Word.braid X₈ X₉) X₁₀))))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈ X₁₀)))))))))).comp
    (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL
    X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂
    (X₅.tensor (X₆.tensor X₇)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ (X₅.tensor
    (X₆.tensor X₇))) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₂)
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂)) (X₃.tensor (X₄.tensor
    (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp
    (((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉))
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₂ (X₃.tensor X₄) X₉)
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₂.tensor (X₃.tensor X₄))
    X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₉ (X₂.tensor (X₃.tensor X₄))
    (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₂ (X₃.tensor X₄)
    (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₃ X₄
    (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL
    X₃ (Word.assocInv X₄ X₈ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ X₈) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₄ X₁₀)))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₈ (Word.braid X₄ X₁₀)))))))))).comp (((Word.whiskerL X₁
    (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅
    (X₆.tensor X₇) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₉.tensor (X₂.tensor
    (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((icTgt ((Word.braid X₁ (X₅.tensor (X₆.tensor X₇))).comp ((Word.assoc X₅ (X₆.tensor X₇) X₁).comp
    (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)))) (((((Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₈ (X₁₀.tensor X₄)))).comp (Word.whiskerL X₉
    (Word.assocInv X₂ (X₃.tensor X₈) (X₁₀.tensor X₄)))).comp (Word.whiskerL X₉ (Word.whiskerR (Word.assocInv X₂ X₃ X₈) (X₁₀.tensor X₄)))).comp (Word.whiskerL
    X₉ (Word.whiskerR (Word.braid (X₂.tensor X₃) X₈) (X₁₀.tensor X₄)))).comp ((Word.whiskerL X₉ (Word.assoc X₈ (X₂.tensor X₃) (X₁₀.tensor X₄))).comp
    (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₂ X₃ (X₁₀.tensor X₄))))))).comp ((((((Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₉.tensor (X₈.tensor
    (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₉.tensor (X₈.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₉.tensor (X₈.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₉ X₈) (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₈ X₉ (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄)))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.assocInv X₃ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉
    (Word.assocInv X₂ (X₃.tensor X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL
    X₉ (Word.whiskerR (Word.assocInv X₂ X₃ X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈
    (Word.whiskerL X₉ (Word.whiskerR (Word.braid (X₂.tensor X₃) X₁₀) X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR
    (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁
    (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))).braids) rfl) (@id ((((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR
    (Word.braid X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR
    (Word.assoc X₅ (X₆.tensor X₇) X₄) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.whiskerL
    X₅ (Word.assoc X₆ X₇ X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor (X₇.tensor
    X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) (X₈.tensor
    (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ (X₈.tensor
    (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₈.tensor
    (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp
    (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
    X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₈ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerR (Word.braid X₈ X₉) X₁₀))))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈ X₁₀)))))))))).comp
    (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL
    X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂
    (X₅.tensor (X₆.tensor X₇)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ (X₅.tensor
    (X₆.tensor X₇))) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₂)
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂)) (X₃.tensor (X₄.tensor
    (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp
    (((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉))
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₂ (X₃.tensor X₄) X₉)
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₂.tensor (X₃.tensor X₄))
    X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₉ (X₂.tensor (X₃.tensor X₄))
    (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₂ (X₃.tensor X₄)
    (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₃ X₄
    (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL
    X₃ (Word.assocInv X₄ X₈ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ X₈) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₄ X₁₀)))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₈ (Word.braid X₄ X₁₀)))))))))).comp (((Word.whiskerL X₁
    (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅
    (X₆.tensor X₇) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₉.tensor (X₂.tensor
    (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((icSrc ((Word.braid X₁ (X₅.tensor (X₆.tensor X₇))).comp ((Word.assoc X₅ (X₆.tensor X₇) X₁).comp
    (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)))) (((((Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₈ (X₁₀.tensor X₄)))).comp (Word.whiskerL X₉
    (Word.assocInv X₂ (X₃.tensor X₈) (X₁₀.tensor X₄)))).comp (Word.whiskerL X₉ (Word.whiskerR (Word.assocInv X₂ X₃ X₈) (X₁₀.tensor X₄)))).comp (Word.whiskerL
    X₉ (Word.whiskerR (Word.braid (X₂.tensor X₃) X₈) (X₁₀.tensor X₄)))).comp ((Word.whiskerL X₉ (Word.assoc X₈ (X₂.tensor X₃) (X₁₀.tensor X₄))).comp
    (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₂ X₃ (X₁₀.tensor X₄))))))).comp ((((((Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₉.tensor (X₈.tensor
    (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₉.tensor (X₈.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₉.tensor (X₈.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₉ X₈) (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₈ X₉ (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄)))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.assocInv X₃ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉
    (Word.assocInv X₂ (X₃.tensor X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL
    X₉ (Word.whiskerR (Word.assocInv X₂ X₃ X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈
    (Word.whiskerL X₉ (Word.whiskerR (Word.braid (X₂.tensor X₃) X₁₀) X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR
    (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁
    (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))).braids = (xcLD1_V10 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids) (by simp only [Word.braids,
    Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]))) ≪≫
  (rebrConj (xcLD1_V10 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLD1_V11 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerR (Word.braid X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₄) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR
    (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅
    (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆
    (X₇.tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc
    X₇ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor
    (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor
    (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL
    X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₈ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerR (Word.braid X₈ X₉) X₁₀))))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈
    X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerR
    (Word.braid X₂ (X₅.tensor (X₆.tensor X₇))) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅
    (X₆.tensor X₇) X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂))
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp
    (((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉))
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₂ (X₃.tensor X₄) X₉)
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₂.tensor (X₃.tensor X₄))
    X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₉ (X₂.tensor (X₃.tensor X₄))
    (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₂ (X₃.tensor X₄)
    (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₃ X₄
    (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL
    X₃ (Word.assocInv X₄ X₈ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ X₈) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₄ X₁₀)))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₈ (Word.braid X₄ X₁₀)))))))))).comp (((((Word.whiskerL X₁
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₈ (X₁₀.tensor X₄)))))))).comp (Word.whiskerL
    X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor X₈) (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerR (Word.assocInv X₂ X₃ X₈) (X₁₀.tensor X₄)))))))).comp (Word.whiskerL
    X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerR (Word.braid (X₂.tensor X₃) X₈) (X₁₀.tensor X₄)))))))).comp
    ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₈ (X₂.tensor X₃) (X₁₀.tensor X₄))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₂ X₃ (X₁₀.tensor
    X₄))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₉.tensor (X₈.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp
    (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₉.tensor (X₈.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor
    (X₆.tensor X₇)) (X₉.tensor (X₈.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))) (icW' ((Word.braid X₁ (X₅.tensor (X₆.tensor X₇))).comp ((Word.assoc X₅
    (X₆.tensor X₇) X₁).comp (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)))) (((Word.assocInv X₉ X₈ (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))).comp (Word.whiskerR
    (Word.braid X₉ X₈) (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))).comp (Word.assoc X₈ X₉ (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))).symm (((((Word.assoc X₅
    (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor
    (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor
    (X₃.tensor (X₁₀.tensor X₄))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉
    (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈
    (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
    X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.assocInv X₂ X₃ X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.braid (X₂.tensor X₃) X₁₀) X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))) (@id ((xcLD1_V10 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids =
    ((((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))))).comp
    (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₄) (X₈.tensor (X₉.tensor X₁₀)))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
    X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃
    (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ (X₅.tensor
    (X₆.tensor X₇))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₃)
    (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃)) (X₄.tensor
    (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))).comp
    (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₈ X₉
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄
    (Word.whiskerR (Word.braid X₈ X₉) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈ X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₃.tensor (X₄.tensor
    (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ (X₅.tensor (X₆.tensor X₇))) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp
    (((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁
    (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅
    (X₆.tensor (X₇.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂)
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor
    (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv
    X₃ (X₄.tensor X₉) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor
    (X₄.tensor X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂
    (Word.assocInv X₃ X₄ X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv
    X₂ (X₃.tensor X₄) X₉) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid
    (X₂.tensor (X₃.tensor X₄)) X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₉
    (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc
    X₂ (X₃.tensor X₄) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.assoc X₃ X₄ (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL
    X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₈ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉
    (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ X₈) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₄ X₁₀)))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₈ (Word.braid X₄ X₁₀)))))))))).comp
    (((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₈ (X₁₀.tensor
    X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor X₈) (X₁₀.tensor
    X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerR (Word.assocInv X₂ X₃ X₈)
    (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerR (Word.braid (X₂.tensor
    X₃) X₈) (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₈ (X₂.tensor
    X₃) (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₂
    X₃ (X₁₀.tensor X₄))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₉.tensor (X₈.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₉.tensor (X₈.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv
    X₁ (X₅.tensor (X₆.tensor X₇)) (X₉.tensor (X₈.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp ((icTgt ((Word.braid X₁ (X₅.tensor (X₆.tensor
    X₇))).comp ((Word.assoc X₅ (X₆.tensor X₇) X₁).comp (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)))) (((Word.assocInv X₉ X₈ (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄)))).comp (Word.whiskerR (Word.braid X₉ X₈) (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))).comp (Word.assoc X₈ X₉ (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄)))))).comp (((((Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))).comp (Word.whiskerL X₅
    (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁
    (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
    X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.assocInv X₂ X₃ X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.braid (X₂.tensor X₃) X₁₀) X₄)))))))).comp ((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))).braids) rfl) (@id
    (((((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))))).comp
    (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₄) (X₈.tensor (X₉.tensor X₁₀)))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
    X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃
    (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ (X₅.tensor
    (X₆.tensor X₇))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₃)
    (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃)) (X₄.tensor
    (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))).comp
    (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₈ X₉
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄
    (Word.whiskerR (Word.braid X₈ X₉) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈ X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₃.tensor (X₄.tensor
    (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ (X₅.tensor (X₆.tensor X₇))) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp
    (((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁
    (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅
    (X₆.tensor (X₇.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂)
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor
    (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv
    X₃ (X₄.tensor X₉) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor
    (X₄.tensor X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂
    (Word.assocInv X₃ X₄ X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv
    X₂ (X₃.tensor X₄) X₉) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid
    (X₂.tensor (X₃.tensor X₄)) X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₉
    (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc
    X₂ (X₃.tensor X₄) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.assoc X₃ X₄ (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL
    X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₈ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉
    (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ X₈) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₄ X₁₀)))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₈ (Word.braid X₄ X₁₀)))))))))).comp
    (((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₈ (X₁₀.tensor
    X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor X₈) (X₁₀.tensor
    X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerR (Word.assocInv X₂ X₃ X₈)
    (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerR (Word.braid (X₂.tensor
    X₃) X₈) (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₈ (X₂.tensor
    X₃) (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₂
    X₃ (X₁₀.tensor X₄))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₉.tensor (X₈.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₉.tensor (X₈.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv
    X₁ (X₅.tensor (X₆.tensor X₇)) (X₉.tensor (X₈.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp ((icSrc ((Word.braid X₁ (X₅.tensor (X₆.tensor
    X₇))).comp ((Word.assoc X₅ (X₆.tensor X₇) X₁).comp (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)))) (((Word.assocInv X₉ X₈ (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄)))).comp (Word.whiskerR (Word.braid X₉ X₈) (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))).comp (Word.assoc X₈ X₉ (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄)))))).comp (((((Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))).comp (Word.whiskerL X₅
    (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁
    (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
    X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.assocInv X₂ X₃ X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.braid (X₂.tensor X₃) X₁₀) X₄)))))))).comp ((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))).braids = (xcLD1_V11 X₁ X₂ X₃ X₄ X₅ X₆ X₇
    X₈ X₉ X₁₀).braids) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]))) ≪≫
  (rebrConj (xcLD1_V11 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLD1_V12 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (((((((((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerR (Word.braid X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₄) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR
    (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅
    (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆
    (X₇.tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc
    X₇ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor
    (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor
    (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL
    X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₈ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerR (Word.braid X₈ X₉) X₁₀))))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈
    X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerR
    (Word.braid X₂ (X₅.tensor (X₆.tensor X₇))) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅
    (X₆.tensor X₇) X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂))
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp
    (((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉))
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₂ (X₃.tensor X₄) X₉)
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₂.tensor (X₃.tensor X₄))
    X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₉ (X₂.tensor (X₃.tensor X₄))
    (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₂ (X₃.tensor X₄)
    (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₃ X₄
    (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL
    X₃ (Word.assocInv X₄ X₈ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ X₈) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₄ X₁₀)))))))))).comp (((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₈ (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor X₈) (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.assocInv X₉ (X₂.tensor (X₃.tensor X₈)) (X₄.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.assocInv X₇ (X₉.tensor (X₂.tensor (X₃.tensor X₈))) (X₄.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor
    (X₉.tensor (X₂.tensor (X₃.tensor X₈)))) (X₄.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₉.tensor (X₂.tensor (X₃.tensor
    X₈))))) (X₄.tensor X₁₀)))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₉.tensor (X₂.tensor (X₃.tensor X₈)))))) (X₄.tensor X₁₀)))) (icW'
    ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assocInv X₂ X₃ X₈)))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.braid (X₂.tensor X₃) X₈))))))) (Word.braid X₄ X₁₀)) (((((((((((Word.assoc X₁
    (X₅.tensor (X₆.tensor (X₇.tensor (X₉.tensor (X₈.tensor (X₂.tensor X₃)))))) (X₁₀.tensor X₄)).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor
    (X₉.tensor (X₈.tensor (X₂.tensor X₃))))) (X₁₀.tensor X₄)))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₉.tensor (X₈.tensor
    (X₂.tensor X₃)))) (X₁₀.tensor X₄))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₉.tensor (X₈.tensor (X₂.tensor X₃)))
    (X₁₀.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₉ (X₈.tensor (X₂.tensor X₃)) (X₁₀.tensor
    X₄))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₈ (X₂.tensor X₃) (X₁₀.tensor
    X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₂ X₃ (X₁₀.tensor
    X₄))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₉ X₈ (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₉ X₈) (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₉ (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp
    (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor
    (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerR (Word.braid X₁ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor
    (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp (((((Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₁) (X₈.tensor (X₉.tensor (X₂.tensor
    (X₃.tensor (X₁₀.tensor X₄)))))).comp (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄))))))).comp (Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅
    (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁
    (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
    X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.assocInv X₂ X₃ X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.braid (X₂.tensor X₃) X₁₀) X₄)))))))).comp ((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))) (@id ((xcLD1_V11 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈
    X₉ X₁₀).braids = ((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor
    (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))))).comp
    (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₄) (X₈.tensor (X₉.tensor X₁₀)))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
    X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃
    (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ (X₅.tensor
    (X₆.tensor X₇))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₃)
    (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃)) (X₄.tensor
    (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))).comp
    (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₈ X₉
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄
    (Word.whiskerR (Word.braid X₈ X₉) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈ X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₃.tensor (X₄.tensor
    (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ (X₅.tensor (X₆.tensor X₇))) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp
    (((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁
    (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅
    (X₆.tensor (X₇.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂)
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor
    (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv
    X₃ (X₄.tensor X₉) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor
    (X₄.tensor X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂
    (Word.assocInv X₃ X₄ X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv
    X₂ (X₃.tensor X₄) X₉) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid
    (X₂.tensor (X₃.tensor X₄)) X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₉
    (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc
    X₂ (X₃.tensor X₄) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.assoc X₃ X₄ (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL
    X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₈ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉
    (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ X₈) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₄ X₁₀)))))))))).comp (((((((Word.whiskerL X₁ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₈ (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
    X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor X₈) (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₉ (X₂.tensor (X₃.tensor X₈)) (X₄.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.assocInv X₇ (X₉.tensor (X₂.tensor (X₃.tensor X₈))) (X₄.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆
    (X₇.tensor (X₉.tensor (X₂.tensor (X₃.tensor X₈)))) (X₄.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₉.tensor (X₂.tensor
    (X₃.tensor X₈))))) (X₄.tensor X₁₀)))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₉.tensor (X₂.tensor (X₃.tensor X₈)))))) (X₄.tensor
    X₁₀)))).comp ((icSrc ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assocInv X₂ X₃ X₈)))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.braid (X₂.tensor X₃) X₈))))))) (Word.braid X₄ X₁₀)).comp
    (((((((((((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₉.tensor (X₈.tensor (X₂.tensor X₃)))))) (X₁₀.tensor X₄)).comp (Word.whiskerL X₁ (Word.assoc X₅
    (X₆.tensor (X₇.tensor (X₉.tensor (X₈.tensor (X₂.tensor X₃))))) (X₁₀.tensor X₄)))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor
    (X₉.tensor (X₈.tensor (X₂.tensor X₃)))) (X₁₀.tensor X₄))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₉.tensor (X₈.tensor
    (X₂.tensor X₃))) (X₁₀.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₉ (X₈.tensor (X₂.tensor
    X₃)) (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₈ (X₂.tensor X₃)
    (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₂ X₃
    (X₁₀.tensor X₄))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₉ X₈ (X₂.tensor (X₃.tensor
    (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₉ X₈) (X₂.tensor (X₃.tensor
    (X₁₀.tensor X₄))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₉ (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp
    (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor
    (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerR (Word.braid X₁ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor
    (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp (((((Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₁) (X₈.tensor (X₉.tensor (X₂.tensor
    (X₃.tensor (X₁₀.tensor X₄)))))).comp (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄))))))).comp (Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅
    (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁
    (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
    X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.assocInv X₂ X₃ X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.braid (X₂.tensor X₃) X₁₀) X₄)))))))).comp ((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))).braids) rfl) (@id
    (((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))))).comp
    (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₄) (X₈.tensor (X₉.tensor X₁₀)))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
    X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃
    (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ (X₅.tensor
    (X₆.tensor X₇))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₃)
    (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃)) (X₄.tensor
    (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))).comp
    (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₈ X₉
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄
    (Word.whiskerR (Word.braid X₈ X₉) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈ X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₃.tensor (X₄.tensor
    (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ (X₅.tensor (X₆.tensor X₇))) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp
    (((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁
    (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅
    (X₆.tensor (X₇.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂)
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor
    (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv
    X₃ (X₄.tensor X₉) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor
    (X₄.tensor X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂
    (Word.assocInv X₃ X₄ X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv
    X₂ (X₃.tensor X₄) X₉) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid
    (X₂.tensor (X₃.tensor X₄)) X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₉
    (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc
    X₂ (X₃.tensor X₄) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.assoc X₃ X₄ (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL
    X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₈ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉
    (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ X₈) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₄ X₁₀)))))))))).comp (((((((Word.whiskerL X₁ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₈ (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
    X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor X₈) (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₉ (X₂.tensor (X₃.tensor X₈)) (X₄.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.assocInv X₇ (X₉.tensor (X₂.tensor (X₃.tensor X₈))) (X₄.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆
    (X₇.tensor (X₉.tensor (X₂.tensor (X₃.tensor X₈)))) (X₄.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₉.tensor (X₂.tensor
    (X₃.tensor X₈))))) (X₄.tensor X₁₀)))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₉.tensor (X₂.tensor (X₃.tensor X₈)))))) (X₄.tensor
    X₁₀)))).comp ((icTgt ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assocInv X₂ X₃ X₈)))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.braid (X₂.tensor X₃) X₈))))))) (Word.braid X₄ X₁₀)).comp
    (((((((((((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₉.tensor (X₈.tensor (X₂.tensor X₃)))))) (X₁₀.tensor X₄)).comp (Word.whiskerL X₁ (Word.assoc X₅
    (X₆.tensor (X₇.tensor (X₉.tensor (X₈.tensor (X₂.tensor X₃))))) (X₁₀.tensor X₄)))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor
    (X₉.tensor (X₈.tensor (X₂.tensor X₃)))) (X₁₀.tensor X₄))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₉.tensor (X₈.tensor
    (X₂.tensor X₃))) (X₁₀.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₉ (X₈.tensor (X₂.tensor
    X₃)) (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₈ (X₂.tensor X₃)
    (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₂ X₃
    (X₁₀.tensor X₄))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₉ X₈ (X₂.tensor (X₃.tensor
    (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₉ X₈) (X₂.tensor (X₃.tensor
    (X₁₀.tensor X₄))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₉ (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp
    (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor
    (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerR (Word.braid X₁ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor
    (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp (((((Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₁) (X₈.tensor (X₉.tensor (X₂.tensor
    (X₃.tensor (X₁₀.tensor X₄)))))).comp (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄))))))).comp (Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅
    (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁
    (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
    X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.assocInv X₂ X₃ X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.braid (X₂.tensor X₃) X₁₀) X₄)))))))).comp ((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))).braids = (xcLD1_V12 X₁ X₂ X₃ X₄ X₅ X₆ X₇
    X₈ X₉ X₁₀).braids) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]))) ≪≫
  (rebrConj (xcLD1_V12 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLD1_Wend X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso ((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerR (Word.braid X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₄) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR
    (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅
    (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆
    (X₇.tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc
    X₇ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor
    (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor
    (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL
    X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₈ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerR (Word.braid X₈ X₉) X₁₀))))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈
    X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerR
    (Word.braid X₂ (X₅.tensor (X₆.tensor X₇))) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅
    (X₆.tensor X₇) X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂))
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp
    (((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉))
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₂ (X₃.tensor X₄) X₉)
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₂.tensor (X₃.tensor X₄))
    X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₉ (X₂.tensor (X₃.tensor X₄))
    (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₂ (X₃.tensor X₄)
    (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₃ X₄
    (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL
    X₃ (Word.assocInv X₄ X₈ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ X₈) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₄ X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₈ (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor X₈) (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerR (Word.assocInv X₂ X₃ X₈) (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerR (Word.braid (X₂.tensor X₃) X₈) (X₄.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₈ (X₂.tensor X₃) (X₄.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₂ X₃ (X₄.tensor X₁₀))))))))))).comp (((((Word.whiskerL X₁
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₉ X₈ (X₂.tensor (X₃.tensor (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₉.tensor X₈) (X₂.tensor (X₃.tensor (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅
    (Word.assocInv X₆ (X₇.tensor (X₉.tensor X₈)) (X₂.tensor (X₃.tensor (X₄.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor
    (X₉.tensor X₈))) (X₂.tensor (X₃.tensor (X₄.tensor X₁₀)))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₉.tensor X₈)))) (X₂.tensor (X₃.tensor
    (X₄.tensor X₁₀)))))) (icW' (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₉ X₈))))) (Word.whiskerL X₂ (Word.whiskerL
    X₃ (Word.braid X₄ X₁₀)))) ((((((((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor X₉)))) (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))).comp
    (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor X₉))) (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅
    (Word.assoc X₆ (X₇.tensor (X₈.tensor X₉)) (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.assoc X₇ (X₈.tensor X₉) (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.assoc X₈ X₉ (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor
    (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor
    (X₁₀.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp
    (Word.whiskerR (Word.braid X₁ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp (((((Word.whiskerR
    (Word.assoc X₅ (X₆.tensor X₇) X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))).comp (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇
    X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor
    (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))))))).comp
    (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor
    X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR
    (Word.assocInv X₂ X₃ X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉
    (Word.whiskerR (Word.braid (X₂.tensor X₃) X₁₀) X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈
    (Word.whiskerL X₉ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈
    (Word.whiskerL X₉ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈
    (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈)
    (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor
    (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))) (@id ((xcLD1_V12 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids = (((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerR (Word.braid X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₄) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR
    (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅
    (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆
    (X₇.tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc
    X₇ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor
    (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor
    (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL
    X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₈ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerR (Word.braid X₈ X₉) X₁₀))))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈
    X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerR
    (Word.braid X₂ (X₅.tensor (X₆.tensor X₇))) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅
    (X₆.tensor X₇) X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂))
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp
    (((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉))
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₂ (X₃.tensor X₄) X₉)
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₂.tensor (X₃.tensor X₄))
    X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₉ (X₂.tensor (X₃.tensor X₄))
    (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₂ (X₃.tensor X₄)
    (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₃ X₄
    (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL
    X₃ (Word.assocInv X₄ X₈ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ X₈) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₄ X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₈ (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor X₈) (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerR (Word.assocInv X₂ X₃ X₈) (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerR (Word.braid (X₂.tensor X₃) X₈) (X₄.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₈ (X₂.tensor X₃) (X₄.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₂ X₃ (X₄.tensor X₁₀))))))))))).comp (((((Word.whiskerL X₁
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₉ X₈ (X₂.tensor (X₃.tensor (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₉.tensor X₈) (X₂.tensor (X₃.tensor (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅
    (Word.assocInv X₆ (X₇.tensor (X₉.tensor X₈)) (X₂.tensor (X₃.tensor (X₄.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor
    (X₉.tensor X₈))) (X₂.tensor (X₃.tensor (X₄.tensor X₁₀)))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₉.tensor X₈)))) (X₂.tensor (X₃.tensor
    (X₄.tensor X₁₀)))))).comp ((icSrc (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₉ X₈))))) (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.braid X₄ X₁₀)))).comp ((((((((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor X₉)))) (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄)))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor X₉))) (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor X₉)) (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor X₉) (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.assoc X₈ X₉ (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇
    (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor (X₂.tensor
    (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp
    (Word.whiskerR (Word.braid X₁ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp (((((Word.whiskerR
    (Word.assoc X₅ (X₆.tensor X₇) X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))).comp (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇
    X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor
    (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))))))).comp
    (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor
    X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR
    (Word.assocInv X₂ X₃ X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉
    (Word.whiskerR (Word.braid (X₂.tensor X₃) X₁₀) X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈
    (Word.whiskerL X₉ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈
    (Word.whiskerL X₉ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈
    (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈)
    (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor
    (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))).braids) rfl) (@id ((((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄
    (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄
    (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor
    (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ (X₅.tensor
    (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.assoc X₅ (X₆.tensor
    X₇) X₄) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄))
    (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) (X₈.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ (X₈.tensor (X₉.tensor
    X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅
    (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor
    X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor
    (X₈.tensor (X₉.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃
    (Word.whiskerL X₄ (Word.assocInv X₈ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerR (Word.braid X₈ X₉) X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈ X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅
    (X₆.tensor X₇) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₃.tensor
    (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ (X₅.tensor (X₆.tensor X₇))) (X₃.tensor (X₄.tensor
    (X₉.tensor (X₈.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp
    (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅
    (Word.assoc X₆ (X₇.tensor X₂) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₂ (X₃.tensor X₄) X₉) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₂.tensor (X₃.tensor X₄)) X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.assoc X₉ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₈ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ X₈) X₁₀))))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₄
    X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₈
    (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor X₈)
    (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerR (Word.assocInv X₂ X₃
    X₈) (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerR (Word.braid
    (X₂.tensor X₃) X₈) (X₄.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₈
    (X₂.tensor X₃) (X₄.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₈
    (Word.assoc X₂ X₃ (X₄.tensor X₁₀))))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₉ X₈
    (X₂.tensor (X₃.tensor (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₉.tensor X₈) (X₂.tensor
    (X₃.tensor (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₉.tensor X₈)) (X₂.tensor (X₃.tensor (X₄.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₉.tensor X₈))) (X₂.tensor (X₃.tensor (X₄.tensor X₁₀)))))).comp (Word.assocInv
    X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₉.tensor X₈)))) (X₂.tensor (X₃.tensor (X₄.tensor X₁₀)))))).comp ((icTgt (Word.whiskerL X₁ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₉ X₈))))) (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ X₁₀)))).comp ((((((((Word.assoc X₁ (X₅.tensor
    (X₆.tensor (X₇.tensor (X₈.tensor X₉)))) (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor
    X₉))) (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor X₉)) (X₂.tensor (X₃.tensor
    (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor X₉) (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₉ (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp
    (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor
    (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerR (Word.braid X₁ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor
    (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp (((((Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₁) (X₈.tensor (X₉.tensor (X₂.tensor
    (X₃.tensor (X₁₀.tensor X₄)))))).comp (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄))))))).comp (Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅
    (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁
    (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
    X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.assocInv X₂ X₃ X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.braid (X₂.tensor X₃) X₁₀) X₄)))))))).comp ((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))).braids = (xcLD1_Wend X₁ X₂ X₃ X₄ X₅ X₆ X₇
    X₈ X₉ X₁₀).braids) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])))

/-- `xcLD1_slot` is the composite of its three cuts (reassociation). -/
theorem xL_rpD1_split (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : xcLD1_slot X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ = xL_rpD1_f0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ xL_rpD1_f1to5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ xL_rpD1_tail X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ := by
  simp only [xcLD1_slot, xL_rpD1_f0, xL_rpD1_f1to5, xL_rpD1_tail, Iso.trans_assoc]

end

end Chain

end TwoDualizableData

end Cattrace
