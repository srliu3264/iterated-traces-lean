import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenPiD1_1

/-! # `XiCoreL_TenPiD1_2`: γ₁'s ten-strand part D1 in γ₁'s frame as a `rebrConj` chain, factors 5–8 (definitions only)

G3 left holder of `gamma1Slot_xi`, 2026-10-27 04:17Z; module `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenPiD1_2`. Piece 2 of 2 of
`xL_tenPiD1 X₁ … X₁₀ : (xL_tpCEnd …).eval ≅ (xL_tpD1End …).eval` — G4's `tenStrandBraidCompatD1` (the hexagon splittings of `4 ▷ (8 10)`, `(2 3) ▷ (8 10)`, `(1 9) ▷ 8` and five interchanges) as `rebrConj` factors over the
stations of `XiCoreL_TenPiWords`, in G4's atom order; `XiCoreL_TenEqD1` identifies it with G4's cell up to the bracketing `rebr`s. Braids
proofs are the named theorems below (no tactic blocks inside terms). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section Braids

variable {B : Type u}

theorem xL_tpD1_h5_1 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) :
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
    X₈ X₄ X₁₀)))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerL X₈ (Word.braid X₄ X₁₀)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ X₇ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor
    (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.assocInv X₆ (X₁.tensor X₇) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp
    (Word.assocInv X₅ (X₆.tensor (X₁.tensor X₇)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((icSrc (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.braid X₁ X₇))) (((((Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₈ (X₁₀.tensor X₄)))).comp (Word.whiskerL X₉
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
    (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))).braids = (xL_tpD1W5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xL_tpD1_h6_1 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) :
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
    X₈ X₄ X₁₀)))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerL X₈ (Word.braid X₄ X₁₀)))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉
    (Word.whiskerL X₂ (Word.assocInv X₃ X₈ (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL
    X₉ (Word.assocInv X₂ (X₃.tensor X₈) (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉
    (Word.whiskerR (Word.assocInv X₂ X₃ X₈) (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL
    X₉ (Word.whiskerR (Word.braid (X₂.tensor X₃) X₈) (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.whiskerL X₉ (Word.assoc X₈ (X₂.tensor X₃) (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₂ X₃ (X₁₀.tensor X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ X₇ (X₉.tensor
    (X₈.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.assocInv X₆ (X₁.tensor X₇) (X₉.tensor (X₈.tensor (X₂.tensor (X₃.tensor
    (X₁₀.tensor X₄)))))))).comp (Word.assocInv X₅ (X₆.tensor (X₁.tensor X₇)) (X₉.tensor (X₈.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp ((icSrc
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.braid X₁ X₇))) (((Word.assocInv X₉ X₈ (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))).comp (Word.whiskerR (Word.braid X₉
    X₈) (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))).comp (Word.assoc X₈ X₉ (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))).comp (((((Word.assoc X₅ (X₆.tensor
    (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₉.tensor
    (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor
    (X₁₀.tensor X₄))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL
    X₂ (Word.assocInv X₃ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉
    (Word.assocInv X₂ (X₃.tensor X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL
    X₉ (Word.whiskerR (Word.assocInv X₂ X₃ X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈
    (Word.whiskerL X₉ (Word.whiskerR (Word.braid (X₂.tensor X₃) X₁₀) X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR
    (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁
    (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))).braids = (xL_tpD1W6 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xL_tpD1_h7_1 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) :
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
    X₈ X₄ X₁₀)))))))))).comp (((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv
    X₃ X₈ (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor
    X₈) (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₉ (X₂.tensor (X₃.tensor X₈))
    (X₄.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assocInv X₇ (X₉.tensor (X₂.tensor (X₃.tensor X₈))) (X₄.tensor
    X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ (X₇.tensor (X₉.tensor (X₂.tensor (X₃.tensor X₈)))) (X₄.tensor X₁₀))))).comp
    (Word.whiskerL X₅ (Word.assocInv X₆ (X₁.tensor (X₇.tensor (X₉.tensor (X₂.tensor (X₃.tensor X₈))))) (X₄.tensor X₁₀)))).comp (Word.assocInv X₅ (X₆.tensor
    (X₁.tensor (X₇.tensor (X₉.tensor (X₂.tensor (X₃.tensor X₈)))))) (X₄.tensor X₁₀)))).comp ((icTgt ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assocInv X₂ X₃ X₈)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.whiskerL X₉ (Word.braid (X₂.tensor X₃) X₈))))))) (Word.braid X₄ X₁₀)).comp (((((((((((Word.assoc X₅ (X₆.tensor (X₁.tensor (X₇.tensor (X₉.tensor
    (X₈.tensor (X₂.tensor X₃)))))) (X₁₀.tensor X₄)).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₁.tensor (X₇.tensor (X₉.tensor (X₈.tensor (X₂.tensor X₃)))))
    (X₁₀.tensor X₄)))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₁ (X₇.tensor (X₉.tensor (X₈.tensor (X₂.tensor X₃)))) (X₁₀.tensor X₄))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assoc X₇ (X₉.tensor (X₈.tensor (X₂.tensor X₃))) (X₁₀.tensor X₄)))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assoc X₉ (X₈.tensor (X₂.tensor X₃)) (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₈ (X₂.tensor X₃) (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₂ X₃ (X₁₀.tensor X₄))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₉ X₈ (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₉ X₈) (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assoc X₈ X₉ (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆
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
    (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))).braids = (xL_tpD1W7 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids
    := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xL_tpD1_h8_1 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) :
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
    (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerR (Word.assocInv X₂ X₃
    X₈) (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerR (Word.braid
    (X₂.tensor X₃) X₈) (X₄.tensor X₁₀)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₈
    (X₂.tensor X₃) (X₄.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₈
    (Word.assoc X₂ X₃ (X₄.tensor X₁₀))))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₉ X₈
    (X₂.tensor (X₃.tensor (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assocInv X₇ (X₉.tensor X₈) (X₂.tensor
    (X₃.tensor (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ (X₇.tensor (X₉.tensor X₈)) (X₂.tensor (X₃.tensor (X₄.tensor
    X₁₀))))))).comp (Word.whiskerL X₅ (Word.assocInv X₆ (X₁.tensor (X₇.tensor (X₉.tensor X₈))) (X₂.tensor (X₃.tensor (X₄.tensor X₁₀)))))).comp (Word.assocInv
    X₅ (X₆.tensor (X₁.tensor (X₇.tensor (X₉.tensor X₈)))) (X₂.tensor (X₃.tensor (X₄.tensor X₁₀)))))).comp ((icTgt (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.braid X₉ X₈))))) (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ X₁₀)))).comp ((((((((Word.assoc X₅ (X₆.tensor
    (X₁.tensor (X₇.tensor (X₈.tensor X₉)))) (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₁.tensor (X₇.tensor (X₈.tensor
    X₉))) (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₁ (X₇.tensor (X₈.tensor X₉)) (X₂.tensor (X₃.tensor
    (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assoc X₇ (X₈.tensor X₉) (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assoc X₈ X₉ (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp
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
    (X₂.tensor (X₃.tensor X₄)))))))))))).braids = (xL_tpD1End X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

end Braids

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

noncomputable section

set_option maxHeartbeats 20000000 in
/-- `xL_tenPiD1`, factors 5–8, from `xL_tpD1W4` to `xL_tpD1End`. -/
def xL_tenPiD1_2 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : (xL_tpD1W4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).eval ≅ (xL_tpD1End X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).eval :=
  (rebrConj (xL_tpD1W4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_tpD1W5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂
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
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₄ X₁₀)))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₈ (Word.braid X₄ X₁₀)))))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ X₇ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅
    (Word.assocInv X₆ (X₁.tensor X₇) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv X₅ (X₆.tensor (X₁.tensor X₇))
    (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))) (icW' (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.braid X₁ X₇))) (((((Word.whiskerL X₉
    (Word.whiskerL X₂ (Word.assocInv X₃ X₈ (X₁₀.tensor X₄)))).comp (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor X₈) (X₁₀.tensor X₄)))).comp (Word.whiskerL X₉
    (Word.whiskerR (Word.assocInv X₂ X₃ X₈) (X₁₀.tensor X₄)))).comp (Word.whiskerL X₉ (Word.whiskerR (Word.braid (X₂.tensor X₃) X₈) (X₁₀.tensor X₄)))).comp
    ((Word.whiskerL X₉ (Word.assoc X₈ (X₂.tensor X₃) (X₁₀.tensor X₄))).comp (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₂ X₃ (X₁₀.tensor X₄))))))).symm
    ((((((Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₉.tensor (X₈.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))).comp (Word.whiskerL X₅ (Word.assoc X₆
    (X₇.tensor X₁) (X₉.tensor (X₈.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₉.tensor
    (X₈.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉
    X₈ (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₉
    X₈) (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₈ X₉ (X₂.tensor
    (X₃.tensor (X₁₀.tensor X₄)))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉
    (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈
    (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
    X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.assocInv X₂ X₃ X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.braid (X₂.tensor X₃) X₁₀) X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))) (@id ((xL_tpD1W4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids =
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
    X₈ X₄ X₁₀)))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.whiskerL X₈ (Word.braid X₄ X₁₀)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ X₇ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor
    (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.assocInv X₆ (X₁.tensor X₇) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp
    (Word.assocInv X₅ (X₆.tensor (X₁.tensor X₇)) (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((icTgt (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.braid X₁ X₇))) (((((Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₈ (X₁₀.tensor X₄)))).comp (Word.whiskerL X₉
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
    (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))).braids) rfl) (xL_tpD1_h5_1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) ≪≫
  (rebrConj (xL_tpD1W5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_tpD1W6 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso ((((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂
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
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₄ X₁₀)))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₈ (Word.braid X₄ X₁₀)))))))))).comp
    (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₈ (X₁₀.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor X₈) (X₁₀.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerR (Word.assocInv X₂ X₃ X₈)
    (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerR (Word.braid (X₂.tensor
    X₃) X₈) (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₈ (X₂.tensor
    X₃) (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₂
    X₃ (X₁₀.tensor X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ X₇ (X₉.tensor (X₈.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.assocInv X₆ (X₁.tensor X₇) (X₉.tensor (X₈.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv
    X₅ (X₆.tensor (X₁.tensor X₇)) (X₉.tensor (X₈.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))) (icW' (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.braid X₁
    X₇))) (((Word.assocInv X₉ X₈ (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))).comp (Word.whiskerR (Word.braid X₉ X₈) (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))).comp
    (Word.assoc X₈ X₉ (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))).symm (((((Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor
    (X₁₀.tensor X₄)))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))))).comp (((((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor X₁₀)
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.assocInv
    X₂ X₃ X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR
    (Word.braid (X₂.tensor X₃) X₁₀) X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL
    X₉ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL
    X₉ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor
    (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor
    (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor
    (X₂.tensor (X₃.tensor X₄))))))))))) (@id ((xL_tpD1W5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids = (((((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂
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
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₄ X₁₀)))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₈ (Word.braid X₄ X₁₀)))))))))).comp
    (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₈ (X₁₀.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor X₈) (X₁₀.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerR (Word.assocInv X₂ X₃ X₈)
    (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerR (Word.braid (X₂.tensor
    X₃) X₈) (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₈ (X₂.tensor
    X₃) (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₂
    X₃ (X₁₀.tensor X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ X₇ (X₉.tensor (X₈.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.assocInv X₆ (X₁.tensor X₇) (X₉.tensor (X₈.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv
    X₅ (X₆.tensor (X₁.tensor X₇)) (X₉.tensor (X₈.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp ((icTgt (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.braid X₁ X₇))) (((Word.assocInv X₉ X₈ (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))).comp (Word.whiskerR (Word.braid X₉ X₈) (X₂.tensor (X₃.tensor
    (X₁₀.tensor X₄))))).comp (Word.assoc X₈ X₉ (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))).comp (((((Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor
    (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor
    (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))))).comp
    (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor
    X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR
    (Word.assocInv X₂ X₃ X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉
    (Word.whiskerR (Word.braid (X₂.tensor X₃) X₁₀) X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈
    (Word.whiskerL X₉ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈
    (Word.whiskerL X₉ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈
    (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈)
    (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor
    (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))).braids) rfl) (xL_tpD1_h6_1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) ≪≫
  (rebrConj (xL_tpD1W6 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_tpD1W7 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso ((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂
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
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₄ X₁₀)))))))))).comp (((((((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₈ (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor X₈) (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₉ (X₂.tensor (X₃.tensor X₈)) (X₄.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.assocInv X₇ (X₉.tensor (X₂.tensor (X₃.tensor X₈))) (X₄.tensor X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁
    (X₇.tensor (X₉.tensor (X₂.tensor (X₃.tensor X₈)))) (X₄.tensor X₁₀))))).comp (Word.whiskerL X₅ (Word.assocInv X₆ (X₁.tensor (X₇.tensor (X₉.tensor (X₂.tensor
    (X₃.tensor X₈))))) (X₄.tensor X₁₀)))).comp (Word.assocInv X₅ (X₆.tensor (X₁.tensor (X₇.tensor (X₉.tensor (X₂.tensor (X₃.tensor X₈)))))) (X₄.tensor X₁₀))))
    (icW' ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assocInv X₂ X₃ X₈)))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.braid (X₂.tensor X₃) X₈))))))) (Word.braid X₄ X₁₀)) (((((((((((Word.assoc X₅
    (X₆.tensor (X₁.tensor (X₇.tensor (X₉.tensor (X₈.tensor (X₂.tensor X₃)))))) (X₁₀.tensor X₄)).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₁.tensor (X₇.tensor
    (X₉.tensor (X₈.tensor (X₂.tensor X₃))))) (X₁₀.tensor X₄)))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₁ (X₇.tensor (X₉.tensor (X₈.tensor
    (X₂.tensor X₃)))) (X₁₀.tensor X₄))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assoc X₇ (X₉.tensor (X₈.tensor (X₂.tensor X₃)))
    (X₁₀.tensor X₄)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assoc X₉ (X₈.tensor (X₂.tensor X₃)) (X₁₀.tensor
    X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₈ (X₂.tensor X₃) (X₁₀.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₂ X₃ (X₁₀.tensor
    X₄))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₉ X₈ (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₉ X₈) (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assoc X₈ X₉ (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp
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
    (X₂.tensor (X₃.tensor X₄))))))))))) (@id ((xL_tpD1W6 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids = (((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂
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
    (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₄ X₁₀)))))))))).comp (((((((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₈ (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor X₈) (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₉ (X₂.tensor (X₃.tensor X₈)) (X₄.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.assocInv X₇ (X₉.tensor (X₂.tensor (X₃.tensor X₈))) (X₄.tensor X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁
    (X₇.tensor (X₉.tensor (X₂.tensor (X₃.tensor X₈)))) (X₄.tensor X₁₀))))).comp (Word.whiskerL X₅ (Word.assocInv X₆ (X₁.tensor (X₇.tensor (X₉.tensor (X₂.tensor
    (X₃.tensor X₈))))) (X₄.tensor X₁₀)))).comp (Word.assocInv X₅ (X₆.tensor (X₁.tensor (X₇.tensor (X₉.tensor (X₂.tensor (X₃.tensor X₈)))))) (X₄.tensor
    X₁₀)))).comp ((icSrc ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assocInv X₂ X₃ X₈)))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.braid (X₂.tensor X₃) X₈))))))) (Word.braid X₄ X₁₀)).comp
    (((((((((((Word.assoc X₅ (X₆.tensor (X₁.tensor (X₇.tensor (X₉.tensor (X₈.tensor (X₂.tensor X₃)))))) (X₁₀.tensor X₄)).comp (Word.whiskerL X₅ (Word.assoc X₆
    (X₁.tensor (X₇.tensor (X₉.tensor (X₈.tensor (X₂.tensor X₃))))) (X₁₀.tensor X₄)))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₁ (X₇.tensor
    (X₉.tensor (X₈.tensor (X₂.tensor X₃)))) (X₁₀.tensor X₄))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assoc X₇ (X₉.tensor (X₈.tensor
    (X₂.tensor X₃))) (X₁₀.tensor X₄)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assoc X₉ (X₈.tensor (X₂.tensor
    X₃)) (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₈ (X₂.tensor X₃)
    (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₂ X₃
    (X₁₀.tensor X₄))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₉ X₈ (X₂.tensor (X₃.tensor
    (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₉ X₈) (X₂.tensor (X₃.tensor
    (X₁₀.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assoc X₈ X₉ (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp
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
    (X₂.tensor (X₃.tensor X₄)))))))))))).braids) rfl) (xL_tpD1_h7_1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) ≪≫
  (rebrConj (xL_tpD1W7 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_tpD1End X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂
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
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerR (Word.assocInv X₂ X₃ X₈) (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerR (Word.braid (X₂.tensor X₃) X₈) (X₄.tensor X₁₀)))))))).comp ((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₈ (X₂.tensor X₃) (X₄.tensor X₁₀))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₂ X₃ (X₄.tensor X₁₀))))))))))).comp
    (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₉ X₈ (X₂.tensor (X₃.tensor (X₄.tensor X₁₀)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assocInv X₇ (X₉.tensor X₈) (X₂.tensor (X₃.tensor (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.assocInv X₁ (X₇.tensor (X₉.tensor X₈)) (X₂.tensor (X₃.tensor (X₄.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.assocInv X₆
    (X₁.tensor (X₇.tensor (X₉.tensor X₈))) (X₂.tensor (X₃.tensor (X₄.tensor X₁₀)))))).comp (Word.assocInv X₅ (X₆.tensor (X₁.tensor (X₇.tensor (X₉.tensor X₈))))
    (X₂.tensor (X₃.tensor (X₄.tensor X₁₀)))))) (icW' (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.braid X₉ X₈)))))
    (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ X₁₀)))) ((((((((Word.assoc X₅ (X₆.tensor (X₁.tensor (X₇.tensor (X₈.tensor X₉)))) (X₂.tensor (X₃.tensor
    (X₁₀.tensor X₄)))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₁.tensor (X₇.tensor (X₈.tensor X₉))) (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₁ (X₇.tensor (X₈.tensor X₉)) (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assoc X₇ (X₈.tensor X₉) (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assoc X₈ X₉ (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆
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
    (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))) (@id ((xL_tpD1W7 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids =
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
    (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerR (Word.assocInv X₂ X₃
    X₈) (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerR (Word.braid
    (X₂.tensor X₃) X₈) (X₄.tensor X₁₀)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.assoc X₈
    (X₂.tensor X₃) (X₄.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₉ (Word.whiskerL X₈
    (Word.assoc X₂ X₃ (X₄.tensor X₁₀))))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₉ X₈
    (X₂.tensor (X₃.tensor (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assocInv X₇ (X₉.tensor X₈) (X₂.tensor
    (X₃.tensor (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ (X₇.tensor (X₉.tensor X₈)) (X₂.tensor (X₃.tensor (X₄.tensor
    X₁₀))))))).comp (Word.whiskerL X₅ (Word.assocInv X₆ (X₁.tensor (X₇.tensor (X₉.tensor X₈))) (X₂.tensor (X₃.tensor (X₄.tensor X₁₀)))))).comp (Word.assocInv
    X₅ (X₆.tensor (X₁.tensor (X₇.tensor (X₉.tensor X₈)))) (X₂.tensor (X₃.tensor (X₄.tensor X₁₀)))))).comp ((icSrc (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.braid X₉ X₈))))) (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ X₁₀)))).comp ((((((((Word.assoc X₅ (X₆.tensor
    (X₁.tensor (X₇.tensor (X₈.tensor X₉)))) (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₁.tensor (X₇.tensor (X₈.tensor
    X₉))) (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₁ (X₇.tensor (X₈.tensor X₉)) (X₂.tensor (X₃.tensor
    (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assoc X₇ (X₈.tensor X₉) (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assoc X₈ X₉ (X₂.tensor (X₃.tensor (X₁₀.tensor
    X₄))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp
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
    (X₂.tensor (X₃.tensor X₄)))))))))))).braids) rfl) (xL_tpD1_h8_1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- γ₁'s part D1 in γ₁'s frame (the hexagon splittings of `4 ▷ (8 10)`, `(2 3) ▷ (8 10)`, `(1 9) ▷ 8` and five interchanges), from `xL_tpCEnd` to `xL_tpD1End`. -/
def xL_tenPiD1 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : (xL_tpCEnd X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).eval ≅ (xL_tpD1End X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).eval :=
  xL_tenPiD1_1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ xL_tenPiD1_2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀

end

end TwoDualizableData

end Cattrace
