import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenPiE1_1

/-! # `XiCoreL_TenPiE1_2`: γ₁'s ten-strand part E1 in γ₁'s frame as a `rebrConj` chain, factors 5–7 (definitions only)

G3 left holder of `gamma1Slot_xi`, 2026-10-27 04:17Z; module `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenPiE1_2`. Piece 2 of 2 of
`xL_tenPiE1 X₁ … X₁₀ : (xL_tpD2End …).eval ≅ (xL_tpE1End …).eval` — G4's `tenStrandBraidCompatE1` (the hexagon splittings of `(2 3 4) ▷ 8`, `(2 3 4) ▷ 9`, `(2 3) ▷ 10`, the merge of `4 ▷ Zb`, `3 ▷ Zb`, two interchanges (past `⟦2▷7⟧`, past `s1`) and the merge into `β1 = (3 4) ▷ (Zb 8)`) as `rebrConj` factors over the
stations of `XiCoreL_TenPiWords`, in G4's atom order; `XiCoreL_TenEqE1` identifies it with G4's cell up to the bracketing `rebr`s. Braids
proofs are the named theorems below (no tactic blocks inside terms). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section Braids

variable {B : Type u}

theorem xL_tpE1_h5_1 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) :
    ((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerR (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerR (Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))))).comp ((((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR
    (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor
    (X₇.tensor (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₃.tensor
    X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₃.tensor X₄) (X₈.tensor
    (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₃ X₄ (X₈.tensor
    (X₉.tensor X₁₀)))))))))).comp ((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ X₆ (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor X₆) (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.assocInv
    X₁ (X₂.tensor (X₅.tensor X₆)) (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerR (Word.assocInv X₁ X₂ (X₅.tensor X₆))
    (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerR (Word.braid (X₁.tensor X₂) (X₅.tensor X₆)) (X₇.tensor (X₃.tensor
    (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((((Word.whiskerR (Word.assoc X₅ X₆ (X₁.tensor X₂)) (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀)))))).comp (Word.assoc X₅ (X₆.tensor (X₁.tensor X₂)) (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₅
    (Word.assoc X₆ (X₁.tensor X₂) (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₁ X₂
    (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))).comp ((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assocInv X₂ X₇
    (X₃.tensor (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ (X₂.tensor X₇) (X₃.tensor (X₄.tensor
    (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.assocInv X₆ (X₁.tensor (X₂.tensor X₇)) (X₃.tensor (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (Word.assocInv X₅ (X₆.tensor (X₁.tensor (X₂.tensor X₇))) (X₃.tensor (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((icSrc (Word.whiskerL
    X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.braid X₂ X₇)))) (((((Word.whiskerL X₃ (Word.assocInv X₄ X₈ (X₉.tensor X₁₀))).comp (Word.assocInv X₃ (X₄.tensor
    X₈) (X₉.tensor X₁₀))).comp (Word.whiskerR (Word.assocInv X₃ X₄ X₈) (X₉.tensor X₁₀))).comp (Word.whiskerR (Word.braid (X₃.tensor X₄) X₈) (X₉.tensor
    X₁₀))).comp ((Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀)).comp (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))).comp ((((((((((((Word.assoc X₅
    (X₆.tensor (X₁.tensor (X₇.tensor X₂))) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₁.tensor (X₇.tensor
    X₂)) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₁ (X₇.tensor X₂) (X₈.tensor (X₃.tensor
    (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assoc X₇ X₂ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor
    X₁₀))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₃.tensor (X₄.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₂ X₈) (X₃.tensor (X₄.tensor (X₉.tensor
    X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₃.tensor (X₄.tensor (X₉.tensor
    X₁₀)))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.assocInv X₄ X₉ X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂
    (Word.assocInv X₃ (X₄.tensor X₉) X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL
    X₂ (Word.whiskerR (Word.assocInv X₃ X₄ X₉) X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈
    (Word.whiskerL X₂ (Word.whiskerR (Word.braid (X₃.tensor X₄) X₉) X₁₀)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assoc X₉ (X₃.tensor X₄) X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₉ (Word.assoc X₃ X₄ X₁₀))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₃.tensor (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerR (Word.braid X₂ X₉) (X₃.tensor (X₄.tensor X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₃.tensor (X₄.tensor X₁₀)))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ X₁₀)))))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerR (Word.braid X₁ X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ X₁₀)
    X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc
    X₁₀ X₃ X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂
    X₁₀ (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR
    (Word.braid X₂ X₁₀) (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉
    (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor
    (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor
    (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄)))))))))))).braids = (xL_tpE1W5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xL_tpE1_h6_1 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) :
    (((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerR (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerR (Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))))).comp ((((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR
    (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor
    (X₇.tensor (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₃.tensor
    X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₃.tensor X₄) (X₈.tensor
    (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₃ X₄ (X₈.tensor
    (X₉.tensor X₁₀)))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ X₆ (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor X₆) (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.assocInv
    X₁ (X₂.tensor (X₅.tensor X₆)) (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((icSrc (((Word.assocInv X₁ X₂ (X₅.tensor X₆)).comp
    (Word.braid (X₁.tensor X₂) (X₅.tensor X₆))).comp (Word.assoc X₅ X₆ (X₁.tensor X₂))) (((((Word.whiskerL X₇ (Word.whiskerL X₃ (Word.assocInv X₄ X₈ (X₉.tensor
    X₁₀)))).comp (Word.whiskerL X₇ (Word.assocInv X₃ (X₄.tensor X₈) (X₉.tensor X₁₀)))).comp (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₃ X₄ X₈)
    (X₉.tensor X₁₀)))).comp (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₃.tensor X₄) X₈) (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₇ (Word.assoc X₈
    (X₃.tensor X₄) (X₉.tensor X₁₀))).comp (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀))))))).comp ((((((((((((Word.assoc X₅ (X₆.tensor
    (X₁.tensor X₂)) (X₇.tensor (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₁.tensor X₂) (X₇.tensor (X₈.tensor
    (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₁ X₂ (X₇.tensor (X₈.tensor (X₃.tensor (X₄.tensor
    (X₉.tensor X₁₀))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assocInv X₂ X₇ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ X₇) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor
    X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assoc X₇ X₂ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₂ X₈) (X₃.tensor (X₄.tensor (X₉.tensor
    X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₃.tensor (X₄.tensor (X₉.tensor
    X₁₀)))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.assocInv X₄ X₉ X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂
    (Word.assocInv X₃ (X₄.tensor X₉) X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL
    X₂ (Word.whiskerR (Word.assocInv X₃ X₄ X₉) X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈
    (Word.whiskerL X₂ (Word.whiskerR (Word.braid (X₃.tensor X₄) X₉) X₁₀)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assoc X₉ (X₃.tensor X₄) X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₉ (Word.assoc X₃ X₄ X₁₀))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₃.tensor (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerR (Word.braid X₂ X₉) (X₃.tensor (X₄.tensor X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₃.tensor (X₄.tensor X₁₀)))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ X₁₀)))))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerR (Word.braid X₁ X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ X₁₀)
    X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc
    X₁₀ X₃ X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂
    X₁₀ (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR
    (Word.braid X₂ X₁₀) (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉
    (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor
    (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor
    (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄)))))))))))).braids = (xL_tpE1W6 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xL_tpE1_h7_1 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) :
    (((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₈)) (X₉.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈))) (X₉.tensor X₁₀)))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerR (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerR (Word.whiskerL (X₃.tensor X₄) (Word.whiskerL X₅ (Word.assocInv X₆ X₇ X₈))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerR (Word.whiskerL (X₃.tensor X₄) (Word.assocInv X₅ (X₆.tensor X₇) X₈)) (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerR (Word.braid (X₃.tensor X₄) ((X₅.tensor (X₆.tensor X₇)).tensor X₈)) (X₉.tensor X₁₀)))).comp ((((((((((((((((((((Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₈) (X₃.tensor X₄)) (X₉.tensor X₁₀)))).comp (Word.whiskerL X₁ (Word.whiskerL
    X₂ (Word.whiskerR (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₈)) (X₃.tensor X₄)) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerR (Word.assoc X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor X₄)) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR
    (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₈) (X₃.tensor X₄))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL
    X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor X₄)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor
    (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor
    X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄))
    (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄)
    (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄
    (X₉.tensor X₁₀))))))))).comp ((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ X₆ (X₇.tensor (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor X₆) (X₇.tensor (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.assocInv
    X₁ (X₂.tensor (X₅.tensor X₆)) (X₇.tensor (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerR (Word.assocInv X₁ X₂ (X₅.tensor X₆))
    (X₇.tensor (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerR (Word.braid (X₁.tensor X₂) (X₅.tensor X₆)) (X₇.tensor (X₈.tensor
    (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp ((((Word.whiskerR (Word.assoc X₅ X₆ (X₁.tensor X₂)) (X₇.tensor (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor
    X₁₀)))))).comp (Word.assoc X₅ (X₆.tensor (X₁.tensor X₂)) (X₇.tensor (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₅
    (Word.assoc X₆ (X₁.tensor X₂) (X₇.tensor (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₁ X₂
    (X₇.tensor (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assocInv X₂ X₇
    (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ X₇)
    (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assoc X₇ X₂ (X₈.tensor (X₃.tensor
    (X₄.tensor (X₉.tensor X₁₀)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₃.tensor
    (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₂ X₈) (X₃.tensor
    (X₄.tensor (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₃.tensor (X₄.tensor
    (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assocInv X₄ X₉ X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈
    (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL
    X₈ (Word.whiskerL X₂ (Word.whiskerR (Word.assocInv X₃ X₄ X₉) X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerR (Word.braid (X₃.tensor X₄) X₉) X₁₀)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assoc X₉ (X₃.tensor X₄) X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₉ (Word.assoc X₃ X₄ X₁₀))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₃.tensor (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerR (Word.braid X₂ X₉) (X₃.tensor (X₄.tensor X₁₀))))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₃.tensor (X₄.tensor X₁₀)))))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄
    X₁₀)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerR (Word.braid X₁ X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))))).comp (((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃
    X₁₀) X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.assoc X₁₀ X₃ X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉
    (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL
    X₉ (Word.whiskerR (Word.braid X₂ X₁₀) (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈
    (Word.whiskerL X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor
    (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor
    (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor
    (X₂.tensor (X₃.tensor X₄)))))))))))).braids = (xL_tpE1End X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

end Braids

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

noncomputable section

set_option maxHeartbeats 20000000 in
/-- `xL_tenPiE1`, factors 5–7, from `xL_tpE1W4` to `xL_tpE1End`. -/
def xL_tenPiE1_2 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : (xL_tpE1W4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).eval ≅ (xL_tpE1End X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).eval :=
  (rebrConj (xL_tpE1W4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_tpE1W5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (((((((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃
    (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assocInv X₃ X₄
    (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid (X₃.tensor X₄) (X₅.tensor
    (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))))).comp ((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) (X₃.tensor X₄))
    (X₈.tensor (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₃.tensor X₄))) (X₈.tensor
    (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀)))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₃.tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
    X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₃ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))))).comp ((((((Word.whiskerL X₁ (Word.whiskerL
    X₂ (Word.assocInv X₅ X₆ (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor X₆)
    (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.assocInv X₁ (X₂.tensor (X₅.tensor X₆)) (X₇.tensor (X₃.tensor (X₄.tensor
    (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerR (Word.assocInv X₁ X₂ (X₅.tensor X₆)) (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀))))))).comp (Word.whiskerR (Word.braid (X₁.tensor X₂) (X₅.tensor X₆)) (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp
    ((((Word.whiskerR (Word.assoc X₅ X₆ (X₁.tensor X₂)) (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.assoc X₅ (X₆.tensor
    (X₁.tensor X₂)) (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₁.tensor X₂) (X₇.tensor
    (X₃.tensor (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₁ X₂ (X₇.tensor (X₃.tensor (X₄.tensor
    (X₈.tensor (X₉.tensor X₁₀))))))))))).comp ((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assocInv X₂ X₇ (X₃.tensor (X₄.tensor (X₈.tensor
    (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ (X₂.tensor X₇) (X₃.tensor (X₄.tensor (X₈.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₅ (Word.assocInv X₆ (X₁.tensor (X₂.tensor X₇)) (X₃.tensor (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.assocInv
    X₅ (X₆.tensor (X₁.tensor (X₂.tensor X₇))) (X₃.tensor (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))) (icW' (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
    X₁ (Word.braid X₂ X₇)))) (((((Word.whiskerL X₃ (Word.assocInv X₄ X₈ (X₉.tensor X₁₀))).comp (Word.assocInv X₃ (X₄.tensor X₈) (X₉.tensor X₁₀))).comp
    (Word.whiskerR (Word.assocInv X₃ X₄ X₈) (X₉.tensor X₁₀))).comp (Word.whiskerR (Word.braid (X₃.tensor X₄) X₈) (X₉.tensor X₁₀))).comp ((Word.assoc X₈
    (X₃.tensor X₄) (X₉.tensor X₁₀)).comp (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))).symm ((((((((((((Word.assoc X₅ (X₆.tensor (X₁.tensor
    (X₇.tensor X₂))) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₁.tensor (X₇.tensor X₂)) (X₈.tensor
    (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₁ (X₇.tensor X₂) (X₈.tensor (X₃.tensor (X₄.tensor
    (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assoc X₇ X₂ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor
    X₁₀))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₃.tensor (X₄.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₂ X₈) (X₃.tensor (X₄.tensor (X₉.tensor
    X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₃.tensor (X₄.tensor (X₉.tensor
    X₁₀)))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.assocInv X₄ X₉ X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂
    (Word.assocInv X₃ (X₄.tensor X₉) X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL
    X₂ (Word.whiskerR (Word.assocInv X₃ X₄ X₉) X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈
    (Word.whiskerL X₂ (Word.whiskerR (Word.braid (X₃.tensor X₄) X₉) X₁₀)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assoc X₉ (X₃.tensor X₄) X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₉ (Word.assoc X₃ X₄ X₁₀))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₃.tensor (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerR (Word.braid X₂ X₉) (X₃.tensor (X₄.tensor X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₃.tensor (X₄.tensor X₁₀)))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ X₁₀)))))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerR (Word.braid X₁ X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ X₁₀)
    X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc
    X₁₀ X₃ X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂
    X₁₀ (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR
    (Word.braid X₂ X₁₀) (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉
    (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor
    (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor
    (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄))))))))))) (@id ((xL_tpE1W4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids = ((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄
    (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄
    (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor
    (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇)))
    (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor
    (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor
    X₁₀)))))).comp ((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL
    X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.assoc X₇ (X₃.tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.assoc X₃ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))))).comp ((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ X₆ (X₇.tensor
    (X₃.tensor (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor X₆) (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor
    (X₉.tensor X₁₀)))))))).comp (Word.assocInv X₁ (X₂.tensor (X₅.tensor X₆)) (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp
    (Word.whiskerR (Word.assocInv X₁ X₂ (X₅.tensor X₆)) (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerR (Word.braid
    (X₁.tensor X₂) (X₅.tensor X₆)) (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((((Word.whiskerR (Word.assoc X₅ X₆ (X₁.tensor X₂))
    (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.assoc X₅ (X₆.tensor (X₁.tensor X₂)) (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor
    (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₁.tensor X₂) (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₁ X₂ (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))).comp ((((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assocInv X₂ X₇ (X₃.tensor (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.assocInv X₁ (X₂.tensor X₇) (X₃.tensor (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.assocInv X₆ (X₁.tensor (X₂.tensor
    X₇)) (X₃.tensor (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.assocInv X₅ (X₆.tensor (X₁.tensor (X₂.tensor X₇))) (X₃.tensor (X₄.tensor (X₈.tensor
    (X₉.tensor X₁₀))))))).comp ((icTgt (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.braid X₂ X₇)))) (((((Word.whiskerL X₃ (Word.assocInv X₄ X₈
    (X₉.tensor X₁₀))).comp (Word.assocInv X₃ (X₄.tensor X₈) (X₉.tensor X₁₀))).comp (Word.whiskerR (Word.assocInv X₃ X₄ X₈) (X₉.tensor X₁₀))).comp
    (Word.whiskerR (Word.braid (X₃.tensor X₄) X₈) (X₉.tensor X₁₀))).comp ((Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀)).comp (Word.whiskerL X₈ (Word.assoc X₃
    X₄ (X₉.tensor X₁₀)))))).comp ((((((((((((Word.assoc X₅ (X₆.tensor (X₁.tensor (X₇.tensor X₂))) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))).comp
    (Word.whiskerL X₅ (Word.assoc X₆ (X₁.tensor (X₇.tensor X₂)) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.assoc X₁ (X₇.tensor X₂) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.assoc X₇ X₂ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.assocInv X₂ X₈ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.whiskerR (Word.braid X₂ X₈) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL
    X₇ (Word.assoc X₈ X₂ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
    X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerR (Word.assocInv X₃ X₄ X₉) X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerR (Word.braid (X₃.tensor X₄) X₉) X₁₀)))))))).comp ((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assoc X₉ (X₃.tensor X₄) X₁₀))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₉ (Word.assoc X₃ X₄ X₁₀))))))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₃.tensor (X₄.tensor X₁₀)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerR (Word.braid X₂ X₉) (X₃.tensor (X₄.tensor
    X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₃.tensor (X₄.tensor
    X₁₀)))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.braid X₄ X₁₀)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor
    (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerR (Word.braid X₁ X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.whiskerR (Word.braid X₃ X₁₀) X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈
    (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₁₀ X₃ X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
    X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.braid X₂ X₁₀) (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
    X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR
    (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁
    (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))).braids) rfl) (xL_tpE1_h5_1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) ≪≫
  (rebrConj (xL_tpE1W5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_tpE1W6 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso ((((((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃
    (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assocInv X₃ X₄
    (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid (X₃.tensor X₄) (X₅.tensor
    (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))))).comp ((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) (X₃.tensor X₄))
    (X₈.tensor (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₃.tensor X₄))) (X₈.tensor
    (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀)))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₃.tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
    X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₃ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.assocInv X₅ X₆ (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor X₆) (X₇.tensor
    (X₃.tensor (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.assocInv X₁ (X₂.tensor (X₅.tensor X₆)) (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor
    (X₉.tensor X₁₀)))))))) (icW' (((Word.assocInv X₁ X₂ (X₅.tensor X₆)).comp (Word.braid (X₁.tensor X₂) (X₅.tensor X₆))).comp (Word.assoc X₅ X₆ (X₁.tensor
    X₂))) (((((Word.whiskerL X₇ (Word.whiskerL X₃ (Word.assocInv X₄ X₈ (X₉.tensor X₁₀)))).comp (Word.whiskerL X₇ (Word.assocInv X₃ (X₄.tensor X₈) (X₉.tensor
    X₁₀)))).comp (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₃ X₄ X₈) (X₉.tensor X₁₀)))).comp (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₃.tensor X₄)
    X₈) (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀))).comp (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄
    (X₉.tensor X₁₀))))))).symm ((((((((((((Word.assoc X₅ (X₆.tensor (X₁.tensor X₂)) (X₇.tensor (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp
    (Word.whiskerL X₅ (Word.assoc X₆ (X₁.tensor X₂) (X₇.tensor (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.assoc X₁ X₂ (X₇.tensor (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.assocInv X₂ X₇ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerR
    (Word.braid X₂ X₇) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assoc X₇ X₂
    (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₂
    X₈ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₂
    X₈) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₃.tensor
    (X₄.tensor (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assocInv X₄ X₉ X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈
    (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL
    X₈ (Word.whiskerL X₂ (Word.whiskerR (Word.assocInv X₃ X₄ X₉) X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerR (Word.braid (X₃.tensor X₄) X₉) X₁₀)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assoc X₉ (X₃.tensor X₄) X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₉ (Word.assoc X₃ X₄ X₁₀))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₃.tensor (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerR (Word.braid X₂ X₉) (X₃.tensor (X₄.tensor X₁₀))))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₃.tensor (X₄.tensor X₁₀)))))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄
    X₁₀)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerR (Word.braid X₁ X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))))).comp (((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃
    X₁₀) X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.assoc X₁₀ X₃ X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉
    (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL
    X₉ (Word.whiskerR (Word.braid X₂ X₁₀) (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈
    (Word.whiskerL X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor
    (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor
    (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor
    (X₂.tensor (X₃.tensor X₄))))))))))) (@id ((xL_tpE1W5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids = (((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor
    (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assocInv X₃ X₄ (X₅.tensor
    (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor
    X₇))) (X₈.tensor (X₉.tensor X₁₀)))))).comp ((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) (X₃.tensor X₄)) (X₈.tensor
    (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₃.tensor X₄))) (X₈.tensor (X₉.tensor
    X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀)))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₃.tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
    X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₃ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.assocInv X₅ X₆ (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor X₆) (X₇.tensor
    (X₃.tensor (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.assocInv X₁ (X₂.tensor (X₅.tensor X₆)) (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor
    (X₉.tensor X₁₀)))))))).comp ((icTgt (((Word.assocInv X₁ X₂ (X₅.tensor X₆)).comp (Word.braid (X₁.tensor X₂) (X₅.tensor X₆))).comp (Word.assoc X₅ X₆
    (X₁.tensor X₂))) (((((Word.whiskerL X₇ (Word.whiskerL X₃ (Word.assocInv X₄ X₈ (X₉.tensor X₁₀)))).comp (Word.whiskerL X₇ (Word.assocInv X₃ (X₄.tensor X₈)
    (X₉.tensor X₁₀)))).comp (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₃ X₄ X₈) (X₉.tensor X₁₀)))).comp (Word.whiskerL X₇ (Word.whiskerR (Word.braid
    (X₃.tensor X₄) X₈) (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀))).comp (Word.whiskerL X₇ (Word.whiskerL X₈
    (Word.assoc X₃ X₄ (X₉.tensor X₁₀))))))).comp ((((((((((((Word.assoc X₅ (X₆.tensor (X₁.tensor X₂)) (X₇.tensor (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor
    X₁₀)))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₁.tensor X₂) (X₇.tensor (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.assoc X₁ X₂ (X₇.tensor (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.assocInv X₂ X₇ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerR (Word.braid X₂ X₇) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.assoc X₇ X₂ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.assocInv X₂ X₈ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.whiskerR (Word.braid X₂ X₈) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL
    X₇ (Word.assoc X₈ X₂ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
    X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerR (Word.assocInv X₃ X₄ X₉) X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerR (Word.braid (X₃.tensor X₄) X₉) X₁₀)))))))).comp ((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assoc X₉ (X₃.tensor X₄) X₁₀))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₉ (Word.assoc X₃ X₄ X₁₀))))))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₃.tensor (X₄.tensor X₁₀)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerR (Word.braid X₂ X₉) (X₃.tensor (X₄.tensor
    X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₃.tensor (X₄.tensor
    X₁₀)))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.braid X₄ X₁₀)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor
    (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerR (Word.braid X₁ X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.whiskerR (Word.braid X₃ X₁₀) X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈
    (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₁₀ X₃ X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
    X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.braid X₂ X₁₀) (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
    X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR
    (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁
    (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))).braids) rfl) (xL_tpE1_h6_1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) ≪≫
  (rebrConj (xL_tpE1W6 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_tpE1End X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso ((((((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
    X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃
    (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assocInv X₃ X₄
    (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL (X₃.tensor X₄)
    (Word.whiskerL X₅ (Word.assocInv X₆ X₇ X₈))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL (X₃.tensor X₄)
    (Word.assocInv X₅ (X₆.tensor X₇) X₈)) (X₉.tensor X₁₀))))) (tlW X₁ (tlW X₂ (trW (hexRVar₁W (X₃.tensor X₄) (X₅.tensor (X₆.tensor X₇)) X₈).symm (X₉.tensor
    X₁₀)))) ((((((((((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₈) (X₃.tensor X₄)) (X₉.tensor
    X₁₀)))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₈)) (X₃.tensor X₄)) (X₉.tensor
    X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor X₄)) (X₉.tensor X₁₀))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₈) (X₃.tensor X₄))) (X₉.tensor X₁₀))))).comp (Word.whiskerL
    X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor X₄)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀))))))))).comp ((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ X₆ (X₇.tensor
    (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor X₆) (X₇.tensor (X₈.tensor (X₃.tensor (X₄.tensor
    (X₉.tensor X₁₀)))))))).comp (Word.assocInv X₁ (X₂.tensor (X₅.tensor X₆)) (X₇.tensor (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp
    (Word.whiskerR (Word.assocInv X₁ X₂ (X₅.tensor X₆)) (X₇.tensor (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerR (Word.braid
    (X₁.tensor X₂) (X₅.tensor X₆)) (X₇.tensor (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp ((((Word.whiskerR (Word.assoc X₅ X₆ (X₁.tensor X₂))
    (X₇.tensor (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp (Word.assoc X₅ (X₆.tensor (X₁.tensor X₂)) (X₇.tensor (X₈.tensor (X₃.tensor (X₄.tensor
    (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₁.tensor X₂) (X₇.tensor (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₁ X₂ (X₇.tensor (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))))).comp (((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assocInv X₂ X₇ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ X₇) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.assoc X₇ X₂ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₂ X₈) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
    X₁ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerR (Word.assocInv X₃ X₄ X₉) X₁₀)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerR (Word.braid (X₃.tensor X₄) X₉) X₁₀)))))))).comp
    ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assoc X₉ (X₃.tensor X₄) X₁₀))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₉ (Word.assoc X₃ X₄
    X₁₀))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₃.tensor (X₄.tensor
    X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerR (Word.braid X₂ X₉) (X₃.tensor
    (X₄.tensor X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₃.tensor
    (X₄.tensor X₁₀)))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.braid X₄ X₁₀)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor
    (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerR (Word.braid X₁ X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.whiskerR (Word.braid X₃ X₁₀) X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈
    (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₁₀ X₃ X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
    X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.braid X₂ X₁₀) (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
    X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR
    (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁
    (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))) (@id ((xL_tpE1W6 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids = (((((((((Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL
    X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR
    (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL
    (X₃.tensor X₄) (Word.whiskerL X₅ (Word.assocInv X₆ X₇ X₈))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL
    (X₃.tensor X₄) (Word.assocInv X₅ (X₆.tensor X₇) X₈)) (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (wR₁Tgt (X₃.tensor X₄)
    (X₅.tensor (X₆.tensor X₇)) X₈) (X₉.tensor X₁₀)))).comp ((((((((((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerR (Word.assoc X₅
    (X₆.tensor X₇) X₈) (X₃.tensor X₄)) (X₉.tensor X₁₀)))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerR (Word.whiskerL X₅ (Word.assoc
    X₆ X₇ X₈)) (X₃.tensor X₄)) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor
    X₄)) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₈) (X₃.tensor X₄)))
    (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor X₄))))
    (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor X₁₀))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
    X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀))))))))).comp ((((((Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.assocInv X₅ X₆ (X₇.tensor (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂
    (X₅.tensor X₆) (X₇.tensor (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.assocInv X₁ (X₂.tensor (X₅.tensor X₆)) (X₇.tensor (X₈.tensor
    (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerR (Word.assocInv X₁ X₂ (X₅.tensor X₆)) (X₇.tensor (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor
    X₁₀))))))).comp (Word.whiskerR (Word.braid (X₁.tensor X₂) (X₅.tensor X₆)) (X₇.tensor (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp
    ((((Word.whiskerR (Word.assoc X₅ X₆ (X₁.tensor X₂)) (X₇.tensor (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp (Word.assoc X₅ (X₆.tensor
    (X₁.tensor X₂)) (X₇.tensor (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₁.tensor X₂) (X₇.tensor
    (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₁ X₂ (X₇.tensor (X₈.tensor (X₃.tensor
    (X₄.tensor (X₉.tensor X₁₀))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assocInv X₂ X₇ (X₈.tensor (X₃.tensor (X₄.tensor
    (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ X₇) (X₈.tensor (X₃.tensor (X₄.tensor
    (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assoc X₇ X₂ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor
    X₁₀)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₃.tensor (X₄.tensor (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₂ X₈) (X₃.tensor (X₄.tensor (X₉.tensor
    X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₃.tensor (X₄.tensor (X₉.tensor
    X₁₀)))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.assocInv X₄ X₉ X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂
    (Word.assocInv X₃ (X₄.tensor X₉) X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL
    X₂ (Word.whiskerR (Word.assocInv X₃ X₄ X₉) X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈
    (Word.whiskerL X₂ (Word.whiskerR (Word.braid (X₃.tensor X₄) X₉) X₁₀)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assoc X₉ (X₃.tensor X₄) X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₉ (Word.assoc X₃ X₄ X₁₀))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₃.tensor (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerR (Word.braid X₂ X₉) (X₃.tensor (X₄.tensor X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₃.tensor (X₄.tensor X₁₀)))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ X₁₀)))))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerR (Word.braid X₁ X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ X₁₀)
    X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc
    X₁₀ X₃ X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂
    X₁₀ (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR
    (Word.braid X₂ X₁₀) (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉
    (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor
    (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor
    (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄)))))))))))).braids) rfl) (xL_tpE1_h7_1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- γ₁'s part E1 in γ₁'s frame (the hexagon splittings of `(2 3 4) ▷ 8`, `(2 3 4) ▷ 9`, `(2 3) ▷ 10`, the merge of `4 ▷ Zb`, `3 ▷ Zb`, two interchanges (past `⟦2▷7⟧`, past `s1`) and the merge into `β1 = (3 4) ▷ (Zb 8)`), from `xL_tpD2End` to `xL_tpE1End`. -/
def xL_tenPiE1 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : (xL_tpD2End X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).eval ≅ (xL_tpE1End X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).eval :=
  xL_tenPiE1_1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ xL_tenPiE1_2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀

end

end TwoDualizableData

end Cattrace
