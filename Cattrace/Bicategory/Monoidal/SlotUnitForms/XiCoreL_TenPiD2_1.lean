import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenPiD1_2

/-! # `XiCoreL_TenPiD2_1`: γ₁'s ten-strand part D2 in γ₁'s frame as a `rebrConj` chain, factors 1–4 (definitions only)

G3 left holder of `gamma1Slot_xi`, 2026-10-27 04:17Z; module `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenPiD2_1`. Piece 1 of 2 of
`xL_tenPiD2 X₁ … X₁₀ : (xL_tpD1End …).eval ≅ (xL_tpD2End …).eval` — G4's `tenStrandBraidCompatD2` (the hexagon merges into `(9 2 3 4) ▷ 8`, the exchange cell at `b_{{(2 3 4),9}}`, the hexagon splitting, two interchanges (`G1` past `s1`, past `⟦2▷7⟧`), the syllepsis `ν(8,9)`) as `rebrConj` factors over the
stations of `XiCoreL_TenPiWords`, in G4's atom order; `XiCoreL_TenEqD2` identifies it with G4's cell up to the bracketing `rebr`s. Braids
proofs are the named theorems below (no tactic blocks inside terms). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section Braids

variable {B : Type u}

theorem xL_tpD2_h1_1 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) :
    (xL_tpD1End X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids = (((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅
    (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅
    (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇))
    (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ (X₅.tensor (X₆.tensor X₇)))
    (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₄) (X₈.tensor
    (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)) (X₈.tensor
    (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor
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
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈ X₁₀)))))))))).comp ((((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.assocInv X₅ X₆ (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor X₆) (X₇.tensor
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.assocInv X₁ (X₂.tensor (X₅.tensor X₆)) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor
    (X₈.tensor X₁₀))))))).comp (Word.whiskerR (Word.assocInv X₁ X₂ (X₅.tensor X₆)) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp
    (Word.whiskerR (Word.braid (X₁.tensor X₂) (X₅.tensor X₆)) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((((Word.whiskerR
    (Word.assoc X₅ X₆ (X₁.tensor X₂)) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.assoc X₅ (X₆.tensor (X₁.tensor X₂))
    (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₁.tensor X₂) (X₇.tensor (X₃.tensor (X₄.tensor
    (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₁ X₂ (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assocInv X₂ X₇ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ X₇) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))))).comp
    (((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor
    X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉))
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₂ (X₃.tensor X₄) X₉)
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₂.tensor (X₃.tensor X₄))
    X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assoc X₉ (X₂.tensor (X₃.tensor X₄))
    (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₂ (X₃.tensor X₄)
    (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₃ X₄
    (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL
    X₃ (Word.assocInv X₄ X₈ X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ X₈) X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₄ X₁₀)))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₈ (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
    X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor X₈) (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.assocInv X₉ (X₂.tensor (X₃.tensor X₈)) (X₄.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₉ (Word.assocInv X₂ X₃ X₈)) (X₄.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
    X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₉ (X₂.tensor X₃) X₈) (X₄.tensor X₁₀)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.whiskerR (wS₁Tgt X₉ (X₂.tensor X₃) X₈) (X₄.tensor X₁₀)))))).comp (((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.assoc X₈ (X₉.tensor (X₂.tensor X₃)) (X₄.tensor X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL
    X₇ (Word.whiskerL X₈ (Word.assoc X₉ (X₂.tensor X₃) (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₂ X₃ (X₄.tensor X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ X₁₀)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.assocInv X₁ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerR (Word.braid
    X₁ X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor
    (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈
    (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
    X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.assocInv X₂ X₃ X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.braid (X₂.tensor X₃) X₁₀) X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))))))))).comp (((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xL_tpD2_h1_2 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) :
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
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈ X₁₀)))))))))).comp ((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ X₆ (X₇.tensor
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor X₆) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor
    (X₈.tensor X₁₀)))))))).comp (Word.assocInv X₁ (X₂.tensor (X₅.tensor X₆)) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp
    (Word.whiskerR (Word.assocInv X₁ X₂ (X₅.tensor X₆)) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerR (Word.braid
    (X₁.tensor X₂) (X₅.tensor X₆)) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((((Word.whiskerR (Word.assoc X₅ X₆ (X₁.tensor X₂))
    (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.assoc X₅ (X₆.tensor (X₁.tensor X₂)) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₁.tensor X₂) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₁ X₂ (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assocInv X₂ X₇ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ X₇) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))))).comp (((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
    X₁ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₂ (X₃.tensor X₄) X₉) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₂.tensor (X₃.tensor X₄)) X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assoc X₉ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₈ X₁₀)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ X₈)
    X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc
    X₈ X₄ X₁₀)))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃
    X₈ (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor X₈)
    (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₉ (X₂.tensor (X₃.tensor X₈)) (X₄.tensor
    X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₉ (Word.assocInv X₂ X₃ X₈))
    (X₄.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₉ (X₂.tensor X₃) X₈)
    (X₄.tensor X₁₀)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₉.tensor (X₂.tensor X₃))
    X₈) (X₄.tensor X₁₀)))))).comp (((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assoc X₈ (X₉.tensor (X₂.tensor X₃))
    (X₄.tensor X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ (X₂.tensor X₃)
    (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₂ X₃
    (X₄.tensor X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.braid X₄ X₁₀)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor
    (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerR (Word.braid X₁ X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))))).comp
    (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor
    X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR
    (Word.assocInv X₂ X₃ X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉
    (Word.whiskerR (Word.braid (X₂.tensor X₃) X₁₀) X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈
    (Word.whiskerL X₉ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈
    (Word.whiskerL X₉ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈
    (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈)
    (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor
    (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))).braids = (xL_tpD2W1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xL_tpD2_h2_1 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) :
    ((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor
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
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈ X₁₀)))))))))).comp ((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ X₆ (X₇.tensor
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor X₆) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor
    (X₈.tensor X₁₀)))))))).comp (Word.assocInv X₁ (X₂.tensor (X₅.tensor X₆)) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp
    (Word.whiskerR (Word.assocInv X₁ X₂ (X₅.tensor X₆)) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerR (Word.braid
    (X₁.tensor X₂) (X₅.tensor X₆)) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((((Word.whiskerR (Word.assoc X₅ X₆ (X₁.tensor X₂))
    (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.assoc X₅ (X₆.tensor (X₁.tensor X₂)) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₁.tensor X₂) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₁ X₂ (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assocInv X₂ X₇ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ X₇) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))))).comp (((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
    X₁ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₂ (X₃.tensor X₄) X₉) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₂.tensor (X₃.tensor X₄)) X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assoc X₉ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀))))))))))).comp (((((((((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₈ X₁₀)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₈)
    X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₈))
    X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₉ (X₂.tensor (X₃.tensor (X₄.tensor X₈)))
    X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃
    X₄ X₈))) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₉ (Word.assocInv X₂
    (X₃.tensor X₄) X₈)) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₉ (X₂.tensor
    (X₃.tensor X₄)) X₈) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerR (Word.whiskerL X₉
    (Word.assocInv X₂ X₃ X₄)) X₈) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerR
    (Word.assocInv X₉ (X₂.tensor X₃) X₄) X₈) X₁₀))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR
    (Word.braid ((X₉.tensor (X₂.tensor X₃)).tensor X₄) X₈) X₁₀))))).comp ((((((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.whiskerR (Word.whiskerL X₈ (Word.assoc X₉ (X₂.tensor X₃) X₄)) X₁₀))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.whiskerR (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₂ X₃ X₄))) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.assoc X₈ (X₉.tensor (X₂.tensor (X₃.tensor X₄))) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL
    X₇ (Word.whiskerL X₈ (Word.assoc X₉ (X₂.tensor (X₃.tensor X₄)) X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₂ (X₃.tensor X₄) X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₃ X₄ X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ X₁₀)))))))))).comp (((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.assocInv X₁ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerR (Word.braid X₁ X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc
    X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
    X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.assocInv X₂ X₃ X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.braid (X₂.tensor X₃) X₁₀) X₄)))))))).comp ((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))).braids = (xL_tpD2W2 X₁ X₂ X₃ X₄ X₅ X₆ X₇
    X₈ X₉ X₁₀).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xL_tpD2_h3_1 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) :
    (((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor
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
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈ X₁₀)))))))))).comp ((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ X₆ (X₇.tensor
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor X₆) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor
    (X₈.tensor X₁₀)))))))).comp (Word.assocInv X₁ (X₂.tensor (X₅.tensor X₆)) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp
    (Word.whiskerR (Word.assocInv X₁ X₂ (X₅.tensor X₆)) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerR (Word.braid
    (X₁.tensor X₂) (X₅.tensor X₆)) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((((Word.whiskerR (Word.assoc X₅ X₆ (X₁.tensor X₂))
    (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.assoc X₅ (X₆.tensor (X₁.tensor X₂)) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₁.tensor X₂) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₁ X₂ (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assocInv X₂ X₇ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ X₇) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))))).comp (((((((((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₉ X₈ X₁₀)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₉.tensor X₈) X₁₀)))))))).comp (Word.whiskerL
    X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₉.tensor X₈)) X₁₀))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor (X₉.tensor X₈))) X₁₀)))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ X₈))) X₁₀)))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) X₈))
    X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) X₈)
    X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ X₄
    X₉)) X₈) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerR (Word.assocInv X₂ (X₃.tensor
    X₄) X₉) X₈) X₁₀))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR ((Word.braid ((X₂.tensor (X₃.tensor
    X₄)).tensor X₉) X₈).comp (Word.whiskerL X₈ (Word.braid (X₂.tensor (X₃.tensor X₄)) X₉))) X₁₀))))).comp ((((((((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assoc X₈ (X₉.tensor (X₂.tensor (X₃.tensor X₄))) X₁₀))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
    X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ (X₂.tensor (X₃.tensor X₄)) X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₂ (X₃.tensor X₄) X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₃ X₄ X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ X₁₀)))))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerR (Word.braid X₁ X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor X₁₀) X₄)))))))).comp (Word.whiskerL
    X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.assocInv X₂ X₃ X₁₀) X₄)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.braid (X₂.tensor X₃) X₁₀)
    X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ (X₂.tensor X₃)
    X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₁₀ (Word.assoc
    X₂ X₃ X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))).braids
    = (xL_tpD2W3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xL_tpD2_h4_1 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) :
    (((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor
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
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈ X₁₀)))))))))).comp ((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ X₆ (X₇.tensor
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor X₆) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor
    (X₈.tensor X₁₀)))))))).comp (Word.assocInv X₁ (X₂.tensor (X₅.tensor X₆)) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp
    (Word.whiskerR (Word.assocInv X₁ X₂ (X₅.tensor X₆)) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerR (Word.braid
    (X₁.tensor X₂) (X₅.tensor X₆)) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((((Word.whiskerR (Word.assoc X₅ X₆ (X₁.tensor X₂))
    (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.assoc X₅ (X₆.tensor (X₁.tensor X₂)) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₁.tensor X₂) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₁ X₂ (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assocInv X₂ X₇ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ X₇) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))))).comp (((((((((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₉ X₈ X₁₀)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₉.tensor X₈) X₁₀)))))))).comp (Word.whiskerL
    X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₉.tensor X₈)) X₁₀))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor (X₉.tensor X₈))) X₁₀)))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ X₈))) X₁₀)))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) X₈))
    X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) X₈)
    X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ X₄
    X₉)) X₈) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerR (Word.assocInv X₂ (X₃.tensor
    X₄) X₉) X₈) X₁₀))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (wS₁Tgt (X₂.tensor (X₃.tensor X₄)) X₉
    X₈) X₁₀))))).comp (((((((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₈ (Word.assoc X₂
    (X₃.tensor X₄) X₉)) X₁₀))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₈ (Word.whiskerL
    X₂ (Word.assoc X₃ X₄ X₉))) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assoc X₈ (X₂.tensor (X₃.tensor
    (X₄.tensor X₉))) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₂ (X₃.tensor
    (X₄.tensor X₉)) X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assoc X₃
    (X₄.tensor X₉) X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL
    X₃ (Word.assoc X₄ X₉ X₁₀))))))))).comp (((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assocInv X₄ X₉ X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈
    (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL
    X₈ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈
    (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉)) X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.whiskerL X₈ (Word.whiskerR (Word.assocInv X₂ (X₃.tensor X₄) X₉) X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL
    X₇ (Word.whiskerL X₈ (Word.whiskerR (Word.braid (X₂.tensor (X₃.tensor X₄)) X₉) X₁₀))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ (X₂.tensor (X₃.tensor X₄)) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₂ (X₃.tensor X₄) X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₃ X₄ X₁₀))))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ X₁₀)))))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerR (Word.braid X₁ X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor X₁₀) X₄)))))))).comp (Word.whiskerL
    X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.assocInv X₂ X₃ X₁₀) X₄)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.braid (X₂.tensor X₃) X₁₀)
    X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ (X₂.tensor X₃)
    X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₁₀ (Word.assoc
    X₂ X₃ X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))).braids
    = (xL_tpD2W4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

end Braids

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

noncomputable section

set_option maxHeartbeats 20000000 in
/-- `xL_tenPiD2`, factors 1–4, from `xL_tpD1End` to `xL_tpD2W4`. -/
def xL_tenPiD2_1 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : (xL_tpD1End X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).eval ≅ (xL_tpD2W4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).eval :=
  (rebrConj (xL_tpD1End X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_tpD2W1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso ((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂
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
    X₁₀)))))))))).comp ((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ X₆ (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor X₆) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.assocInv X₁ (X₂.tensor
    (X₅.tensor X₆)) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerR (Word.assocInv X₁ X₂ (X₅.tensor X₆)) (X₇.tensor
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerR (Word.braid (X₁.tensor X₂) (X₅.tensor X₆)) (X₇.tensor (X₃.tensor (X₄.tensor
    (X₉.tensor (X₈.tensor X₁₀))))))).comp ((((Word.whiskerR (Word.assoc X₅ X₆ (X₁.tensor X₂)) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀)))))).comp (Word.assoc X₅ (X₆.tensor (X₁.tensor X₂)) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₅
    (Word.assoc X₆ (X₁.tensor X₂) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₁ X₂
    (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assocInv X₂ X₇
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ X₇)
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor
    (X₉.tensor (X₈.tensor X₁₀)))))))))).comp (((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv
    X₃ (X₄.tensor X₉) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor
    (X₄.tensor X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂
    (Word.assocInv X₃ X₄ X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv
    X₂ (X₃.tensor X₄) X₉) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.braid
    (X₂.tensor (X₃.tensor X₄)) X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assoc X₉
    (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc
    X₂ (X₃.tensor X₄) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.assoc X₃ X₄ (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL
    X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₈ X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉
    (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerR (Word.braid X₄ X₈) X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₄ X₁₀)))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₈ (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor X₈) (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₉ (X₂.tensor (X₃.tensor X₈)) (X₄.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₉ (Word.assocInv X₂ X₃ X₈)) (X₄.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₉ (X₂.tensor X₃) X₈) (X₄.tensor X₁₀)))))))) (tlW X₅ (tlW X₆ (tlW X₁ (tlW X₇ (trW
    (hexSVar₁W X₉ (X₂.tensor X₃) X₈).symm (X₄.tensor X₁₀)))))) (((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assoc X₈
    (X₉.tensor (X₂.tensor X₃)) (X₄.tensor X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc
    X₉ (X₂.tensor X₃) (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₉
    (Word.assoc X₂ X₃ (X₄.tensor X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₉
    (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ X₁₀)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ X₇ (X₈.tensor (X₉.tensor
    (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerR (Word.braid X₁ X₇) (X₈.tensor (X₉.tensor (X₂.tensor
    (X₃.tensor (X₁₀.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄)))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.assocInv X₃ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉
    (Word.assocInv X₂ (X₃.tensor X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL
    X₉ (Word.whiskerR (Word.assocInv X₂ X₃ X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈
    (Word.whiskerL X₉ (Word.whiskerR (Word.braid (X₂.tensor X₃) X₁₀) X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR
    (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁
    (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))) (xL_tpD2_h1_1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_tpD2_h1_2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) ≪≫
  (rebrConj (xL_tpD2W1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_tpD2W2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (((((((((((Word.whiskerL X₁ (Word.whiskerL X₂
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
    X₁₀)))))))))).comp ((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ X₆ (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor X₆) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.assocInv X₁ (X₂.tensor
    (X₅.tensor X₆)) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerR (Word.assocInv X₁ X₂ (X₅.tensor X₆)) (X₇.tensor
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerR (Word.braid (X₁.tensor X₂) (X₅.tensor X₆)) (X₇.tensor (X₃.tensor (X₄.tensor
    (X₉.tensor (X₈.tensor X₁₀))))))).comp ((((Word.whiskerR (Word.assoc X₅ X₆ (X₁.tensor X₂)) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀)))))).comp (Word.assoc X₅ (X₆.tensor (X₁.tensor X₂)) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₅
    (Word.assoc X₆ (X₁.tensor X₂) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₁ X₂
    (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assocInv X₂ X₇
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ X₇)
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor
    (X₉.tensor (X₈.tensor X₁₀)))))))))).comp (((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv
    X₃ (X₄.tensor X₉) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor
    (X₄.tensor X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂
    (Word.assocInv X₃ X₄ X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv
    X₂ (X₃.tensor X₄) X₉) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.braid
    (X₂.tensor (X₃.tensor X₄)) X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assoc X₉
    (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc
    X₂ (X₃.tensor X₄) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.assoc X₃ X₄ (X₈.tensor X₁₀))))))))))).comp (((((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉
    (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₈ X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₈) X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL
    X₇ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₈)) X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.assocInv X₉ (X₂.tensor (X₃.tensor (X₄.tensor X₈))) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.whiskerR (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₈))) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor X₄) X₈)) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
    X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₉ (X₂.tensor (X₃.tensor X₄)) X₈) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerR (Word.whiskerL X₉ (Word.assocInv X₂ X₃ X₄)) X₈) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerR (Word.assocInv X₉ (X₂.tensor X₃) X₄) X₈) X₁₀))))))) (tlW X₅ (tlW X₆ (tlW X₁ (tlW X₇ (trW
    (hexSVar₁W (X₉.tensor (X₂.tensor X₃)) X₄ X₈).symm X₁₀))))) ((((((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR
    (Word.whiskerL X₈ (Word.assoc X₉ (X₂.tensor X₃) X₄)) X₁₀))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR
    (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₂ X₃ X₄))) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.assoc X₈ (X₉.tensor (X₂.tensor (X₃.tensor X₄))) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL
    X₈ (Word.assoc X₉ (X₂.tensor (X₃.tensor X₄)) X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈
    (Word.whiskerL X₉ (Word.assoc X₂ (X₃.tensor X₄) X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈
    (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₃ X₄ X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ X₁₀)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.assocInv X₁ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerR (Word.braid
    X₁ X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor
    (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈
    (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
    X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.assocInv X₂ X₃ X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.braid (X₂.tensor X₃) X₁₀) X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))))))))).comp (((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))) (@id ((xL_tpD2W1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids =
    ((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor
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
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈ X₁₀)))))))))).comp ((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ X₆ (X₇.tensor
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor X₆) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor
    (X₈.tensor X₁₀)))))))).comp (Word.assocInv X₁ (X₂.tensor (X₅.tensor X₆)) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp
    (Word.whiskerR (Word.assocInv X₁ X₂ (X₅.tensor X₆)) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerR (Word.braid
    (X₁.tensor X₂) (X₅.tensor X₆)) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((((Word.whiskerR (Word.assoc X₅ X₆ (X₁.tensor X₂))
    (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.assoc X₅ (X₆.tensor (X₁.tensor X₂)) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor
    (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₁.tensor X₂) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₁ X₂ (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assocInv X₂ X₇ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ X₇) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))))).comp (((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
    X₁ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₂ (X₃.tensor X₄) X₉) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₂.tensor (X₃.tensor X₄)) X₉) (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assoc X₉ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀))))))))))).comp (((((((((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₈ X₁₀)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₈)
    X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₈))
    X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₉ (X₂.tensor (X₃.tensor (X₄.tensor X₈)))
    X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃
    X₄ X₈))) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₉ (Word.assocInv X₂
    (X₃.tensor X₄) X₈)) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₉ (X₂.tensor
    (X₃.tensor X₄)) X₈) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerR (Word.whiskerL X₉
    (Word.assocInv X₂ X₃ X₄)) X₈) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerR
    (Word.assocInv X₉ (X₂.tensor X₃) X₄) X₈) X₁₀))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (wS₁Tgt
    (X₉.tensor (X₂.tensor X₃)) X₄ X₈) X₁₀))))).comp ((((((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR
    (Word.whiskerL X₈ (Word.assoc X₉ (X₂.tensor X₃) X₄)) X₁₀))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR
    (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₂ X₃ X₄))) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.assoc X₈ (X₉.tensor (X₂.tensor (X₃.tensor X₄))) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL
    X₈ (Word.assoc X₉ (X₂.tensor (X₃.tensor X₄)) X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈
    (Word.whiskerL X₉ (Word.assoc X₂ (X₃.tensor X₄) X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈
    (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₃ X₄ X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ X₁₀)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.assocInv X₁ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerR (Word.braid
    X₁ X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor
    (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈
    (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
    X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.assocInv X₂ X₃ X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.braid (X₂.tensor X₃) X₁₀) X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))))))))).comp (((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))).braids) rfl) (xL_tpD2_h2_1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) ≪≫
  (rebrConj (xL_tpD2W2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_tpD2W3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso ((((((((((Word.whiskerL X₁ (Word.whiskerL X₂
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
    X₁₀)))))))))).comp ((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ X₆ (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor X₆) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.assocInv X₁ (X₂.tensor
    (X₅.tensor X₆)) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerR (Word.assocInv X₁ X₂ (X₅.tensor X₆)) (X₇.tensor
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerR (Word.braid (X₁.tensor X₂) (X₅.tensor X₆)) (X₇.tensor (X₃.tensor (X₄.tensor
    (X₉.tensor (X₈.tensor X₁₀))))))).comp ((((Word.whiskerR (Word.assoc X₅ X₆ (X₁.tensor X₂)) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀)))))).comp (Word.assoc X₅ (X₆.tensor (X₁.tensor X₂)) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₅
    (Word.assoc X₆ (X₁.tensor X₂) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₁ X₂
    (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assocInv X₂ X₇
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ X₇)
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor
    (X₉.tensor (X₈.tensor X₁₀)))))))))).comp (((((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL
    X₃ (Word.whiskerL X₄ (Word.assocInv X₉ X₈ X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assocInv X₄ (X₉.tensor X₈) X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL
    X₂ (Word.assocInv X₃ (X₄.tensor (X₉.tensor X₈)) X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₂
    (X₃.tensor (X₄.tensor (X₉.tensor X₈))) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL
    X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ X₈))) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR
    (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) X₈)) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.whiskerR (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) X₈) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.whiskerR (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉)) X₈) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerR (Word.assocInv X₂ (X₃.tensor X₄) X₉) X₈) X₁₀))))))) (tlW X₅ (tlW X₆ (tlW X₁ (tlW X₇ (trW (ybW' (X₂.tensor
    (X₃.tensor X₄)) X₉ X₈) X₁₀))))) ((((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assoc X₈ (X₉.tensor (X₂.tensor
    (X₃.tensor X₄))) X₁₀))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ (X₂.tensor
    (X₃.tensor X₄)) X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₂
    (X₃.tensor X₄) X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL
    X₂ (Word.assoc X₃ X₄ X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₉
    (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ X₁₀)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ X₇ (X₈.tensor (X₉.tensor
    (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerR (Word.braid X₁ X₇) (X₈.tensor (X₉.tensor (X₂.tensor
    (X₃.tensor (X₁₀.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄)))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.assocInv X₃ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉
    (Word.assocInv X₂ (X₃.tensor X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL
    X₉ (Word.whiskerR (Word.assocInv X₂ X₃ X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈
    (Word.whiskerL X₉ (Word.whiskerR (Word.braid (X₂.tensor X₃) X₁₀) X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR
    (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁
    (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))) (@id ((xL_tpD2W2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids = (((((((((((Word.whiskerL X₁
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
    X₁₀)))))))))).comp ((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ X₆ (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor X₆) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.assocInv X₁ (X₂.tensor
    (X₅.tensor X₆)) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerR (Word.assocInv X₁ X₂ (X₅.tensor X₆)) (X₇.tensor
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerR (Word.braid (X₁.tensor X₂) (X₅.tensor X₆)) (X₇.tensor (X₃.tensor (X₄.tensor
    (X₉.tensor (X₈.tensor X₁₀))))))).comp ((((Word.whiskerR (Word.assoc X₅ X₆ (X₁.tensor X₂)) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀)))))).comp (Word.assoc X₅ (X₆.tensor (X₁.tensor X₂)) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₅
    (Word.assoc X₆ (X₁.tensor X₂) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₁ X₂
    (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assocInv X₂ X₇
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ X₇)
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor
    (X₉.tensor (X₈.tensor X₁₀)))))))))).comp (((((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL
    X₃ (Word.whiskerL X₄ (Word.assocInv X₉ X₈ X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assocInv X₄ (X₉.tensor X₈) X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL
    X₂ (Word.assocInv X₃ (X₄.tensor (X₉.tensor X₈)) X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₂
    (X₃.tensor (X₄.tensor (X₉.tensor X₈))) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL
    X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ X₈))) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR
    (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) X₈)) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.whiskerR (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) X₈) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.whiskerR (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉)) X₈) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerR (Word.assocInv X₂ (X₃.tensor X₄) X₉) X₈) X₁₀))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR ((Word.whiskerR (Word.braid (X₂.tensor (X₃.tensor X₄)) X₉) X₈).comp (Word.braid (X₉.tensor (X₂.tensor
    (X₃.tensor X₄))) X₈)) X₁₀))))).comp ((((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assoc X₈ (X₉.tensor (X₂.tensor
    (X₃.tensor X₄))) X₁₀))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ (X₂.tensor
    (X₃.tensor X₄)) X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₂
    (X₃.tensor X₄) X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL
    X₂ (Word.assoc X₃ X₄ X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₉
    (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ X₁₀)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ X₇ (X₈.tensor (X₉.tensor
    (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerR (Word.braid X₁ X₇) (X₈.tensor (X₉.tensor (X₂.tensor
    (X₃.tensor (X₁₀.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄)))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.assocInv X₃ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉
    (Word.assocInv X₂ (X₃.tensor X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL
    X₉ (Word.whiskerR (Word.assocInv X₂ X₃ X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈
    (Word.whiskerL X₉ (Word.whiskerR (Word.braid (X₂.tensor X₃) X₁₀) X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR
    (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁
    (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))).braids) rfl) (xL_tpD2_h3_1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) ≪≫
  (rebrConj (xL_tpD2W3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_tpD2W4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso ((((((((((Word.whiskerL X₁ (Word.whiskerL X₂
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
    X₁₀)))))))))).comp ((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ X₆ (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor X₆) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.assocInv X₁ (X₂.tensor
    (X₅.tensor X₆)) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerR (Word.assocInv X₁ X₂ (X₅.tensor X₆)) (X₇.tensor
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerR (Word.braid (X₁.tensor X₂) (X₅.tensor X₆)) (X₇.tensor (X₃.tensor (X₄.tensor
    (X₉.tensor (X₈.tensor X₁₀))))))).comp ((((Word.whiskerR (Word.assoc X₅ X₆ (X₁.tensor X₂)) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀)))))).comp (Word.assoc X₅ (X₆.tensor (X₁.tensor X₂)) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₅
    (Word.assoc X₆ (X₁.tensor X₂) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₁ X₂
    (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assocInv X₂ X₇
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ X₇)
    (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor
    (X₉.tensor (X₈.tensor X₁₀)))))))))).comp (((((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL
    X₃ (Word.whiskerL X₄ (Word.assocInv X₉ X₈ X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assocInv X₄ (X₉.tensor X₈) X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL
    X₂ (Word.assocInv X₃ (X₄.tensor (X₉.tensor X₈)) X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₂
    (X₃.tensor (X₄.tensor (X₉.tensor X₈))) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL
    X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ X₈))) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR
    (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) X₈)) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.whiskerR (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) X₈) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.whiskerR (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉)) X₈) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerR (Word.assocInv X₂ (X₃.tensor X₄) X₉) X₈) X₁₀))))))) (tlW X₅ (tlW X₆ (tlW X₁ (tlW X₇ (trW (hexSVar₁W
    (X₂.tensor (X₃.tensor X₄)) X₉ X₈) X₁₀))))) (((((((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL
    X₈ (Word.assoc X₂ (X₃.tensor X₄) X₉)) X₁₀))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL
    X₈ (Word.whiskerL X₂ (Word.assoc X₃ X₄ X₉))) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assoc X₈
    (X₂.tensor (X₃.tensor (X₄.tensor X₉))) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc
    X₂ (X₃.tensor (X₄.tensor X₉)) X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂
    (Word.assoc X₃ (X₄.tensor X₉) X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assoc X₄ X₉ X₁₀))))))))).comp (((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈
    (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL
    X₇ (Word.whiskerL X₈ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.whiskerL X₈ (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉)) X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerR (Word.assocInv X₂ (X₃.tensor X₄) X₉) X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
    X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerR (Word.braid (X₂.tensor (X₃.tensor X₄)) X₉) X₁₀))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ (X₂.tensor (X₃.tensor X₄)) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₂ (X₃.tensor X₄) X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₃ X₄ X₁₀))))))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄
    X₁₀)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerR (Word.braid X₁ X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))))).comp (((((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor X₁₀)
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.assocInv
    X₂ X₃ X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR
    (Word.braid (X₂.tensor X₃) X₁₀) X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL
    X₉ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL
    X₉ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor
    (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor
    (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor
    (X₂.tensor (X₃.tensor X₄))))))))))) (@id ((xL_tpD2W3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids = (((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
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
    ((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ X₆ (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁
    (Word.assocInv X₂ (X₅.tensor X₆) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.assocInv X₁ (X₂.tensor (X₅.tensor X₆))
    (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerR (Word.assocInv X₁ X₂ (X₅.tensor X₆)) (X₇.tensor (X₃.tensor (X₄.tensor
    (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerR (Word.braid (X₁.tensor X₂) (X₅.tensor X₆)) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀))))))).comp ((((Word.whiskerR (Word.assoc X₅ X₆ (X₁.tensor X₂)) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.assoc X₅
    (X₆.tensor (X₁.tensor X₂)) (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₁.tensor X₂)
    (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₁ X₂ (X₇.tensor (X₃.tensor
    (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assocInv X₂ X₇ (X₃.tensor (X₄.tensor
    (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ X₇) (X₃.tensor (X₄.tensor
    (X₉.tensor (X₈.tensor X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀)))))))))).comp (((((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄
    (Word.assocInv X₉ X₈ X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.assocInv X₄ (X₉.tensor X₈) X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv
    X₃ (X₄.tensor (X₉.tensor X₈)) X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor
    (X₄.tensor (X₉.tensor X₈))) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assocInv X₄ X₉ X₈))) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR
    (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) X₈)) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.whiskerR (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) X₈) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.whiskerR (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉)) X₈) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerR (Word.assocInv X₂ (X₃.tensor X₄) X₉) X₈) X₁₀))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.braid ((X₂.tensor (X₃.tensor X₄)).tensor X₉) X₈) X₁₀))))).comp (((((((((((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₈ (Word.assoc X₂ (X₃.tensor X₄) X₉)) X₁₀))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assoc X₃ X₄ X₉))) X₁₀)))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assoc X₈ (X₂.tensor (X₃.tensor (X₄.tensor X₉))) X₁₀)))))).comp (Word.whiskerL
    X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₂ (X₃.tensor (X₄.tensor X₉)) X₁₀))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assoc X₃ (X₄.tensor X₉) X₁₀)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₄ X₉ X₁₀))))))))).comp
    (((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉
    X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor
    X₉) X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉))
    X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv
    X₃ X₄ X₉)) X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerR (Word.assocInv X₂
    (X₃.tensor X₄) X₉) X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerR (Word.braid
    (X₂.tensor (X₃.tensor X₄)) X₉) X₁₀))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉
    (X₂.tensor (X₃.tensor X₄)) X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₉
    (Word.assoc X₂ (X₃.tensor X₄) X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₉
    (Word.whiskerL X₂ (Word.assoc X₃ X₄ X₁₀))))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈
    (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ X₁₀)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ X₇
    (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerR (Word.braid X₁ X₇) (X₈.tensor
    (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor
    (X₃.tensor (X₁₀.tensor X₄)))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉
    (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈
    (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
    X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.assocInv X₂ X₃ X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.braid (X₂.tensor X₃) X₁₀) X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))).braids) rfl) (xL_tpD2_h4_1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))
end

end TwoDualizableData

end Cattrace
