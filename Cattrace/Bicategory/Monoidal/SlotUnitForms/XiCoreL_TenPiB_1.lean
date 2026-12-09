import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenPiWords

/-! # `XiCoreL_TenPiB_1`: γ₁'s ten-strand part B in γ₁'s frame as a `rebrConj` chain, factors 1–2 (definitions only)

G3 left holder of `gamma1Slot_xi`, 2026-10-27 04:17Z; module `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenPiB_1`. Piece 1 of 1 of
`xL_tenPiB X₁ … X₁₀ : (xcLA_W8 …).eval ≅ (xL_tpBEnd …).eval` — G4's `tenStrandBraidCompatB` (the hexagon `S` at `(2 3) ▷ 7` (B1), the syllepsis `ν(7,3)` (B2)) as `rebrConj` factors over the
stations of `XiCoreL_TenPiWords`, in G4's atom order; `XiCoreL_TenEqB` identifies it with G4's cell up to the bracketing `rebr`s. Braids
proofs are the named theorems below (no tactic blocks inside terms). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section Braids

variable {B : Type u}

theorem xL_tpB_h1_1 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) :
    (xcLA_W8 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids = (((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅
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
    X₁₀))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₇ X₃ (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₇ X₃) (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ X₇ (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₇ (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor X₇) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerR (Word.assocInv X₂ X₃ X₇) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))).comp
    ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerR (Word.braid (X₂.tensor X₃) X₇) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp
    (((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assoc X₇ (X₂.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL
    X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assoc X₂ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))).comp (((((((((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp (Word.whiskerL
    X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assocInv X₇ (X₂.tensor (X₃.tensor (X₄.tensor X₉))) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉))) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor X₄) X₉)) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerR (Word.assocInv X₇ (X₂.tensor (X₃.tensor X₄)) X₉) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerR (Word.braid (X₇.tensor (X₂.tensor (X₃.tensor X₄))) X₉) (X₈.tensor X₁₀)))))).comp ((((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.assoc X₉ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) (X₈.tensor X₁₀))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.assoc X₇ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL
    X₉ (Word.whiskerL X₇ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₉
    (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀))))))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL
    X₉ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₈.tensor X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₁₀ X₄)))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.assocInv X₉ X₇ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁
    (X₉.tensor X₇) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerR (Word.assocInv X₁ X₉ X₇)
    (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerR (Word.braid (X₁.tensor X₉) X₇) (X₂.tensor
    (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor X₉) (X₂.tensor (X₃.tensor (X₈.tensor
    (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ X₉ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor
    X₄))))))))))).comp ((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.assocInv X₈ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.assocInv X₃ (X₈.tensor X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv
    X₂ (X₃.tensor (X₈.tensor X₁₀)) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerR
    (Word.assocInv X₂ X₃ (X₈.tensor X₁₀)) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
    (Word.whiskerR (Word.braid (X₂.tensor X₃) (X₈.tensor X₁₀)) X₄))))))).comp ((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.whiskerR (Word.assoc X₈ X₁₀ (X₂.tensor X₃)) X₄)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.assoc X₈ (X₁₀.tensor (X₂.tensor X₃)) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₁₀ (X₂.tensor X₃) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.assocInv X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR
    (Word.assocInv X₁ X₉ X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid
    (X₁.tensor X₉) X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor X₉)
    (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor
    (X₂.tensor (X₃.tensor X₄))))))))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xL_tpB_h1_2 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) :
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
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₇ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₇ X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))).comp (Word.whiskerL
    X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ X₇ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))))).comp (((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₇ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor X₇) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerR (Word.assocInv X₂ X₃ X₇) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerR (wS₁Tgt X₂ X₃ X₇) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (((((((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.assoc X₇ (X₂.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.assoc X₂ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))).comp (((((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
    X₁ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.assocInv X₇ (X₂.tensor (X₃.tensor (X₄.tensor X₉))) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerR
    (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉))) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerR (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor X₄) X₉)) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerR (Word.assocInv X₇ (X₂.tensor (X₃.tensor X₄)) X₉) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerR (Word.braid (X₇.tensor (X₂.tensor (X₃.tensor X₄))) X₉) (X₈.tensor X₁₀)))))).comp ((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.assoc X₉ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) (X₈.tensor X₁₀))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₉
    (Word.assoc X₇ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
    X₇ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₇
    (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀))))))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
    X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₈.tensor X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₉
    (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₁₀ X₄)))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.assocInv X₉ X₇ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ (X₉.tensor X₇)
    (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerR (Word.assocInv X₁ X₉ X₇) (X₂.tensor
    (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerR (Word.braid (X₁.tensor X₉) X₇) (X₂.tensor (X₃.tensor
    (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor X₉) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor
    X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ X₉ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))))))).comp
    ((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor
    X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor (X₈.tensor
    X₁₀)) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerR (Word.assocInv X₂ X₃
    (X₈.tensor X₁₀)) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerR (Word.braid
    (X₂.tensor X₃) (X₈.tensor X₁₀)) X₄))))))).comp ((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerR
    (Word.assoc X₈ X₁₀ (X₂.tensor X₃)) X₄)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈
    (X₁₀.tensor (X₂.tensor X₃)) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈
    (Word.assoc X₁₀ (X₂.tensor X₃) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈
    (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈
    (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor X₈) (X₁₀.tensor
    (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₁ X₉ X₈) (X₁₀.tensor (X₂.tensor
    (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₁.tensor X₉) X₈) (X₁₀.tensor (X₂.tensor
    (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄))))))))))))).braids = (xL_tpBW1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xL_tpB_h2_1 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) :
    ((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor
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
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₁ X₂ (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₇ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))).comp ((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.id (X₇.tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₇ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assocInv X₂ X₇ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ X₇) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))))).comp (((((((((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp (Word.whiskerL
    X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assocInv X₇ (X₂.tensor (X₃.tensor (X₄.tensor X₉))) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉))) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor X₄) X₉)) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerR (Word.assocInv X₇ (X₂.tensor (X₃.tensor X₄)) X₉) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerR (Word.braid (X₇.tensor (X₂.tensor (X₃.tensor X₄))) X₉) (X₈.tensor X₁₀)))))).comp ((((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.assoc X₉ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) (X₈.tensor X₁₀))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.assoc X₇ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL
    X₉ (Word.whiskerL X₇ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₉
    (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀))))))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL
    X₉ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₈.tensor X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₁₀ X₄)))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.assocInv X₉ X₇ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁
    (X₉.tensor X₇) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerR (Word.assocInv X₁ X₉ X₇)
    (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerR (Word.braid (X₁.tensor X₉) X₇) (X₂.tensor
    (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor X₉) (X₂.tensor (X₃.tensor (X₈.tensor
    (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ X₉ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor
    X₄))))))))))).comp ((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.assocInv X₈ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.assocInv X₃ (X₈.tensor X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv
    X₂ (X₃.tensor (X₈.tensor X₁₀)) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerR
    (Word.assocInv X₂ X₃ (X₈.tensor X₁₀)) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
    (Word.whiskerR (Word.braid (X₂.tensor X₃) (X₈.tensor X₁₀)) X₄))))))).comp ((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.whiskerR (Word.assoc X₈ X₁₀ (X₂.tensor X₃)) X₄)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.assoc X₈ (X₁₀.tensor (X₂.tensor X₃)) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₁₀ (X₂.tensor X₃) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.assocInv X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR
    (Word.assocInv X₁ X₉ X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid
    (X₁.tensor X₉) X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor X₉)
    (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor
    (X₂.tensor (X₃.tensor X₄))))))))))))).braids = (xL_tpBEnd X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

end Braids

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

noncomputable section

set_option maxHeartbeats 20000000 in
/-- `xL_tenPiB`, factors 1–2, from `xcLA_W8` to `xL_tpBEnd`. -/
def xL_tenPiB_1 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : (xcLA_W8 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).eval ≅ (xL_tpBEnd X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).eval :=
  (rebrConj (xcLA_W8 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_tpBW1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso ((((((((((Word.whiskerL X₁ (Word.whiskerL X₂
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
    (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.assocInv X₇ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerR (Word.braid X₇ X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL
    X₂ (Word.assoc X₃ X₇ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.assocInv X₃ X₇ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor
    X₇) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerR (Word.assocInv X₂ X₃ X₇)
    (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))) (tlW X₅ (tlW X₆ (tlW X₁ (trW (hexSVar₁W X₂ X₃ X₇) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))
    (((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assoc X₇ (X₂.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL
    X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assoc X₂ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))).comp (((((((((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp (Word.whiskerL
    X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assocInv X₇ (X₂.tensor (X₃.tensor (X₄.tensor X₉))) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉))) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor X₄) X₉)) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerR (Word.assocInv X₇ (X₂.tensor (X₃.tensor X₄)) X₉) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerR (Word.braid (X₇.tensor (X₂.tensor (X₃.tensor X₄))) X₉) (X₈.tensor X₁₀)))))).comp ((((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.assoc X₉ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) (X₈.tensor X₁₀))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.assoc X₇ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL
    X₉ (Word.whiskerL X₇ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₉
    (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀))))))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL
    X₉ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₈.tensor X₁₀))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₁₀ X₄)))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.assocInv X₉ X₇ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁
    (X₉.tensor X₇) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerR (Word.assocInv X₁ X₉ X₇)
    (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerR (Word.braid (X₁.tensor X₉) X₇) (X₂.tensor
    (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor X₉) (X₂.tensor (X₃.tensor (X₈.tensor
    (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ X₉ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor
    X₄))))))))))).comp ((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃
    (Word.assocInv X₈ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂
    (Word.assocInv X₃ (X₈.tensor X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv
    X₂ (X₃.tensor (X₈.tensor X₁₀)) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerR
    (Word.assocInv X₂ X₃ (X₈.tensor X₁₀)) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
    (Word.whiskerR (Word.braid (X₂.tensor X₃) (X₈.tensor X₁₀)) X₄))))))).comp ((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.whiskerR (Word.assoc X₈ X₁₀ (X₂.tensor X₃)) X₄)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.assoc X₈ (X₁₀.tensor (X₂.tensor X₃)) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₁₀ (X₂.tensor X₃) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.assocInv X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR
    (Word.assocInv X₁ X₉ X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid
    (X₁.tensor X₉) X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor X₉)
    (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor
    (X₂.tensor (X₃.tensor X₄)))))))))))) (xL_tpB_h1_1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_tpB_h1_2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) ≪≫
  (rebrConj (xL_tpBW1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_tpBEnd X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (((((((((Word.whiskerL X₁ (Word.whiskerL X₂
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
    (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.assocInv X₇ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))) (tlW X₅ (tlW X₆ (tlW X₁ (tlW X₂ (trW (nuW X₇ X₃) (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀)))))))) (((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₇ X₃ (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀)))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assocInv X₂ X₇ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ X₇) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))))).comp
    (((((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor
    X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assocInv X₇ (X₂.tensor (X₃.tensor (X₄.tensor X₉))) (X₈.tensor X₁₀)))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉))) (X₈.tensor
    X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor X₄) X₉)) (X₈.tensor
    X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerR (Word.assocInv X₇ (X₂.tensor (X₃.tensor X₄)) X₉) (X₈.tensor
    X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerR (Word.braid (X₇.tensor (X₂.tensor (X₃.tensor X₄))) X₉) (X₈.tensor
    X₁₀)))))).comp ((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assoc X₉ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) (X₈.tensor X₁₀))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₇ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL
    X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₇ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀))))))))))).comp ((Word.whiskerL
    X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₈.tensor X₁₀))))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₁₀
    X₄)))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assocInv X₉ X₇ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ (X₉.tensor X₇) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerR (Word.assocInv X₁ X₉ X₇) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerR (Word.braid (X₁.tensor X₉) X₇) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor X₉) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.assoc X₁ X₉ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))))))).comp ((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
    X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor (X₈.tensor X₁₀)) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerR (Word.assocInv X₂ X₃ (X₈.tensor X₁₀)) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerR (Word.braid (X₂.tensor X₃) (X₈.tensor X₁₀)) X₄))))))).comp ((((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerR (Word.assoc X₈ X₁₀ (X₂.tensor X₃)) X₄)))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ (X₁₀.tensor (X₂.tensor X₃)) X₄))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₁₀ (X₂.tensor X₃) X₄)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))))))))).comp
    (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₁ X₉ X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₁.tensor X₉) X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))) (@id ((xL_tpBW1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉
    X₁₀).braids = ((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor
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
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₁ X₂ (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₇ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))).comp ((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR ((Word.braid X₇ X₃).comp (Word.braid X₃ X₇)) (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀)))))))).comp (((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₇ X₃ (X₄.tensor (X₉.tensor (X₈.tensor
    X₁₀)))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assocInv X₂ X₇ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ X₇) (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assoc X₇ X₂ (X₃.tensor (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))))).comp
    (((((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor
    X₁₀)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor
    X₁₀))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assocInv X₇ (X₂.tensor (X₃.tensor (X₄.tensor X₉))) (X₈.tensor X₁₀)))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉))) (X₈.tensor
    X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor X₄) X₉)) (X₈.tensor
    X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerR (Word.assocInv X₇ (X₂.tensor (X₃.tensor X₄)) X₉) (X₈.tensor
    X₁₀)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerR (Word.braid (X₇.tensor (X₂.tensor (X₃.tensor X₄))) X₉) (X₈.tensor
    X₁₀)))))).comp ((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assoc X₉ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) (X₈.tensor X₁₀))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₇ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL
    X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₇ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀))))))))))).comp ((Word.whiskerL
    X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₈.tensor X₁₀))))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₁₀
    X₄)))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assocInv X₉ X₇ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ (X₉.tensor X₇) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerR (Word.assocInv X₁ X₉ X₇) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerR (Word.braid (X₁.tensor X₉) X₇) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor X₉) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.assoc X₁ X₉ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))))))).comp ((((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
    X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor X₁₀) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor (X₈.tensor X₁₀)) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerR (Word.assocInv X₂ X₃ (X₈.tensor X₁₀)) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerR (Word.braid (X₂.tensor X₃) (X₈.tensor X₁₀)) X₄))))))).comp ((((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerR (Word.assoc X₈ X₁₀ (X₂.tensor X₃)) X₄)))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ (X₁₀.tensor (X₂.tensor X₃)) X₄))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₁₀ (X₂.tensor X₃) X₄)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))))))))).comp
    (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.assocInv X₁ X₉ X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid (X₁.tensor X₉) X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))))).braids) rfl) (xL_tpB_h2_1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈
    X₉ X₁₀))

/-- γ₁'s part B in γ₁'s frame (the hexagon `S` at `(2 3) ▷ 7` (B1), the syllepsis `ν(7,3)` (B2)), from `xcLA_W8` to `xL_tpBEnd`. -/
def xL_tenPiB (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : (xcLA_W8 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).eval ≅ (xL_tpBEnd X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).eval :=
  xL_tenPiB_1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀

end

end TwoDualizableData

end Cattrace
