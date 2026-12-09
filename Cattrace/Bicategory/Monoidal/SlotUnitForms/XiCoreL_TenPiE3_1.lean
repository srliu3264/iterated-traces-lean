import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenPiE2_2

/-! # `XiCoreL_TenPiE3_1`: γ₁'s ten-strand part E3 in γ₁'s frame as a `rebrConj` chain, factors 1–4 (definitions only)

G3 left holder of `gamma1Slot_xi`, 2026-10-27 04:17Z; module `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenPiE3_1`. Piece 1 of 3 of
`xL_tenPiE3 X₁ … X₁₀ : (xL_tpE2End …).eval ≅ (xL_tpEnd …).eval` — G4's `tenStrandBraidCompatE3` (the split of `s1`, the interchanges and the hexagon merges forming `β4 = (1 2) ▷ (Zb 8)` (the s1-production E3.1–E3.4, E3.7 included) and `β3 = 2 ▷ (9 10)`) as `rebrConj` factors over the
stations of `XiCoreL_TenPiWords`, in G4's atom order; `XiCoreL_TenEqE3` identifies it with G4's cell up to the bracketing `rebr`s. Braids
proofs are the named theorems below (no tactic blocks inside terms). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section Braids

variable {B : Type u}

theorem xL_tpE3_h1_1 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) :
    (xL_tpE2End X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids = (((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL
    X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅
    (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor
    (X₇.tensor X₈))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈))))
    (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor
    X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor
    X₁₀))))).comp ((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor X₄)) (X₉.tensor X₁₀)))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₈) (X₃.tensor X₄))) (X₉.tensor X₁₀))))).comp (Word.whiskerL
    X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor X₄)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₃ X₄ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid (X₃.tensor X₄) (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₁₀ (X₃.tensor X₄)))))))))).comp ((((Word.whiskerL X₁ (Word.whiskerL
    X₂ (Word.assocInv X₅ X₆ (X₇.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor X₆)
    (X₇.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.assocInv X₁ (X₂.tensor (X₅.tensor X₆)) (X₇.tensor (X₈.tensor (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerR (Word.assocInv X₁ X₂ (X₅.tensor X₆)) (X₇.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄)))))))).comp ((Word.whiskerR (Word.braid (X₁.tensor X₂) (X₅.tensor X₆)) (X₇.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp
    ((((((((((Word.whiskerR (Word.assoc X₅ X₆ (X₁.tensor X₂)) (X₇.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.assoc X₅ (X₆.tensor
    (X₁.tensor X₂)) (X₇.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₁.tensor X₂) (X₇.tensor
    (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₁ X₂ (X₇.tensor (X₈.tensor (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assocInv X₂ X₇ (X₈.tensor (X₉.tensor (X₁₀.tensor
    (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ X₇) (X₈.tensor (X₉.tensor (X₁₀.tensor
    (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assoc X₇ X₂ (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₂ X₈) (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₁₀.tensor (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerR (Word.braid X₂ X₉) (X₁₀.tensor
    (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₁₀.tensor
    (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerR (Word.braid X₁ X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor
    X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.braid X₂
    X₁₀) (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc
    X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor
    (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor
    (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄)))))))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xL_tpE3_h1_2 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) :
    (((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₈)) (X₉.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈))) (X₉.tensor X₁₀)))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerR (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerR (Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp ((((((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerR (Word.assoc X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor X₄)) (X₉.tensor X₁₀)))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR
    (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₈) (X₃.tensor X₄))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL
    X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor X₄)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor
    (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor
    X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄))
    (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄)
    (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄
    (X₉.tensor X₁₀)))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv
    X₃ X₄ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid
    (X₃.tensor X₄) (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈
    (Word.assoc X₉ X₁₀ (X₃.tensor X₄)))))))))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ X₆ (X₇.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor
    (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor X₆) (X₇.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp
    (Word.assocInv X₁ (X₂.tensor (X₅.tensor X₆)) (X₇.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerR (Word.assocInv X₁ X₂
    (X₅.tensor X₆)) (X₇.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerR (wS₁Tgt X₁ X₂ (X₅.tensor X₆)) (X₇.tensor (X₈.tensor
    (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((((((((((Word.whiskerR (Word.assoc X₅ X₆ (X₁.tensor X₂)) (X₇.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor
    (X₃.tensor X₄)))))).comp (Word.assoc X₅ (X₆.tensor (X₁.tensor X₂)) (X₇.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅
    (Word.assoc X₆ (X₁.tensor X₂) (X₇.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₁ X₂
    (X₇.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assocInv X₂ X₇
    (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ X₇)
    (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assoc X₇ X₂ (X₈.tensor (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₂ X₈) (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₉.tensor (X₁₀.tensor
    (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₁₀.tensor
    (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerR (Word.braid X₂ X₉)
    (X₁₀.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂
    (X₁₀.tensor (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerR (Word.braid X₁ X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor
    X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.braid X₂
    X₁₀) (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc
    X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor
    (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor
    (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄)))))))))))).braids = (xL_tpE3W1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xL_tpE3_h2_1 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) :
    ((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₈)) (X₉.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈))) (X₉.tensor X₁₀)))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerR (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerR (Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp ((((((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerR (Word.assoc X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor X₄)) (X₉.tensor X₁₀)))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR
    (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₈) (X₃.tensor X₄))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL
    X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor X₄)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor
    (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor
    X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄))
    (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄)
    (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄
    (X₉.tensor X₁₀)))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv
    X₃ X₄ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid
    (X₃.tensor X₄) (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈
    (Word.assoc X₉ X₁₀ (X₃.tensor X₄)))))))))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ X₆ (X₇.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor
    (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor X₆) (X₇.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ (X₅.tensor X₆)) (X₇.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (((Word.whiskerL X₁
    (Word.whiskerR (Word.assoc X₅ X₆ X₂) (X₇.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor X₂)
    (X₇.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ X₂ (X₇.tensor (X₈.tensor
    (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ X₆ (X₂.tensor (X₇.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor
    (X₃.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor X₆) (X₂.tensor (X₇.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))).comp ((icSrc
    ((Word.braid X₁ (X₅.tensor X₆)).comp (Word.assoc X₅ X₆ X₁)) (((Word.assocInv X₂ X₇ (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))).comp (Word.whiskerR
    (Word.braid X₂ X₇) (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.assoc X₇ X₂ (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp
    (((((((Word.assoc X₅ (X₆.tensor X₁) (X₇.tensor (X₂.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ X₁
    (X₇.tensor (X₂.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL
    X₇ (Word.assocInv X₂ X₈ (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.whiskerR (Word.braid X₂ X₈) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL
    X₇ (Word.assoc X₈ X₂ (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.whiskerL X₈ (Word.whiskerR (Word.braid X₂ X₉) (X₁₀.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₁₀.tensor (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ X₇
    (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerR (Word.braid X₁ X₇) (X₈.tensor
    (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor
    (X₁₀.tensor (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉
    (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL
    X₉ (Word.whiskerR (Word.braid X₂ X₁₀) (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈
    (Word.whiskerL X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor
    (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor
    (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor
    (X₂.tensor (X₃.tensor X₄)))))))))))).braids = (xL_tpE3W2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xL_tpE3_h3_1 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) :
    (((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₈)) (X₉.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈))) (X₉.tensor X₁₀)))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerR (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerR (Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp ((((((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerR (Word.assoc X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor X₄)) (X₉.tensor X₁₀)))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR
    (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₈) (X₃.tensor X₄))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL
    X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor X₄)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor
    (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor
    X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄))
    (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄)
    (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄
    (X₉.tensor X₁₀)))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv
    X₃ X₄ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid
    (X₃.tensor X₄) (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈
    (Word.assoc X₉ X₁₀ (X₃.tensor X₄)))))))))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL
    X₁ (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₅ X₆ X₇)) (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₁
    (Word.whiskerR (Word.braid X₂ ((X₅.tensor X₆).tensor X₇)) (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((((((((((((Word.whiskerL X₁
    (Word.whiskerR (Word.whiskerR (Word.assoc X₅ X₆ X₇) X₂) (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerR
    (Word.assoc X₅ (X₆.tensor X₇) X₂) (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅
    (Word.assoc X₆ X₇ X₂)) (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₈.tensor
    (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₈.tensor (X₉.tensor (X₁₀.tensor
    (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄))))))))).comp ((((Word.whiskerL X₁ (Word.assocInv X₅ X₆ (X₇.tensor (X₂.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp
    (Word.assocInv X₁ (X₅.tensor X₆) (X₇.tensor (X₂.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerR (Word.braid X₁
    (X₅.tensor X₆)) (X₇.tensor (X₂.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (((Word.whiskerR (Word.assoc X₅ X₆ X₁) (X₇.tensor
    (X₂.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor X₁) (X₇.tensor (X₂.tensor (X₈.tensor (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ X₁ (X₇.tensor (X₂.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₂ X₈) (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₁₀.tensor (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerR (Word.braid X₂ X₉) (X₁₀.tensor
    (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₁₀.tensor
    (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerR (Word.braid X₁ X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor
    X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.braid X₂
    X₁₀) (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc
    X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor
    (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor
    (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄)))))))))))).braids = (xL_tpE3W3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xL_tpE3_h4_1 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) :
    ((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor
    X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₈)) (X₉.tensor
    X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈))) (X₉.tensor X₁₀)))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerR (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerR (Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp ((((((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerR (Word.assoc X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor X₄)) (X₉.tensor X₁₀)))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR
    (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₈) (X₃.tensor X₄))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL
    X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor X₄)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor
    (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor
    X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄))
    (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄)
    (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄
    (X₉.tensor X₁₀)))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv
    X₃ X₄ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid
    (X₃.tensor X₄) (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈
    (Word.assoc X₉ X₁₀ (X₃.tensor X₄)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL
    X₁ (Word.whiskerR (Word.braid X₂ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (((((Word.whiskerL X₁
    (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₂) (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL
    X₅ (Word.assoc X₆ X₇ X₂)) (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂))
    (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₈.tensor (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄))))))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ X₆ (X₇.tensor (X₂.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp
    (Word.assocInv X₁ (X₅.tensor X₆) (X₇.tensor (X₂.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))).comp ((icSrc ((Word.braid X₁ (X₅.tensor
    X₆)).comp (Word.assoc X₅ X₆ X₁)) (((Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))).comp (Word.whiskerL X₇ (Word.whiskerR
    (Word.braid X₂ X₈) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp
    ((((((Word.assoc X₅ (X₆.tensor X₁) (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ X₁
    (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL
    X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇
    (Word.whiskerL X₈ (Word.whiskerR (Word.braid X₂ X₉) (X₁₀.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₁₀.tensor (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ X₇
    (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerR (Word.braid X₁ X₇) (X₈.tensor
    (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor
    (X₁₀.tensor (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉
    (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL
    X₉ (Word.whiskerR (Word.braid X₂ X₁₀) (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈
    (Word.whiskerL X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor
    (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor
    (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor
    (X₂.tensor (X₃.tensor X₄)))))))))))).braids = (xL_tpE3W4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

end Braids

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

noncomputable section

set_option maxHeartbeats 20000000 in
/-- `xL_tenPiE3`, factors 1–4, from `xL_tpE2End` to `xL_tpE3W4`. -/
def xL_tenPiE3_1 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : (xL_tpE2End X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).eval ≅ (xL_tpE3W4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).eval :=
  (rebrConj (xL_tpE2End X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_tpE3W1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso ((((((((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
    X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃
    (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assocInv X₃ X₄
    (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid (X₃.tensor X₄) (X₅.tensor
    (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp ((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor (X₇.tensor X₈))
    (X₃.tensor X₄)) (X₉.tensor X₁₀)))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₈) (X₃.tensor X₄)))
    (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor X₄))))
    (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor X₁₀))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
    X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL
    X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₃ X₄ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid (X₃.tensor X₄) (X₉.tensor X₁₀))))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₁₀ (X₃.tensor X₄)))))))))).comp
    ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ X₆ (X₇.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁
    (Word.assocInv X₂ (X₅.tensor X₆) (X₇.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.assocInv X₁ (X₂.tensor (X₅.tensor X₆))
    (X₇.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerR (Word.assocInv X₁ X₂ (X₅.tensor X₆)) (X₇.tensor (X₈.tensor (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄)))))))) (trW (hexSVar₁W X₁ X₂ (X₅.tensor X₆)) (X₇.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))
    ((((((((((Word.whiskerR (Word.assoc X₅ X₆ (X₁.tensor X₂)) (X₇.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.assoc X₅ (X₆.tensor
    (X₁.tensor X₂)) (X₇.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₁.tensor X₂) (X₇.tensor
    (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₁ X₂ (X₇.tensor (X₈.tensor (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assocInv X₂ X₇ (X₈.tensor (X₉.tensor (X₁₀.tensor
    (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ X₇) (X₈.tensor (X₉.tensor (X₁₀.tensor
    (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.assoc X₇ X₂ (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₂ X₈) (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₁₀.tensor (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerR (Word.braid X₂ X₉) (X₁₀.tensor
    (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₁₀.tensor
    (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerR (Word.braid X₁ X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor
    X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.braid X₂
    X₁₀) (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc
    X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor
    (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor
    (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄))))))))))) (xL_tpE3_h1_1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_tpE3_h1_2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) ≪≫
  (rebrConj (xL_tpE3W1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_tpE3W2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (((((((((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
    X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃
    (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assocInv X₃ X₄
    (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid (X₃.tensor X₄) (X₅.tensor
    (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp ((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor (X₇.tensor X₈))
    (X₃.tensor X₄)) (X₉.tensor X₁₀)))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₈) (X₃.tensor X₄)))
    (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor X₄))))
    (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor X₁₀))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
    X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL
    X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₃ X₄ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid (X₃.tensor X₄) (X₉.tensor X₁₀))))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₁₀ (X₃.tensor X₄)))))))))).comp
    ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ X₆ (X₇.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁
    (Word.assocInv X₂ (X₅.tensor X₆) (X₇.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂
    (X₅.tensor X₆)) (X₇.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅ X₆ X₂) (X₇.tensor
    (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor X₂) (X₇.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor
    (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ X₂ (X₇.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))))).comp
    ((Word.whiskerL X₁ (Word.assocInv X₅ X₆ (X₂.tensor (X₇.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor X₆)
    (X₂.tensor (X₇.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))) (icW' ((Word.braid X₁ (X₅.tensor X₆)).comp (Word.assoc X₅ X₆ X₁))
    (((Word.assocInv X₂ X₇ (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))).comp (Word.whiskerR (Word.braid X₂ X₇) (X₈.tensor (X₉.tensor (X₁₀.tensor
    (X₃.tensor X₄)))))).comp (Word.assoc X₇ X₂ (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).symm (((((((Word.assoc X₅ (X₆.tensor X₁) (X₇.tensor
    (X₂.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ X₁ (X₇.tensor (X₂.tensor (X₈.tensor (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₂ X₈) (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₉.tensor (X₁₀.tensor
    (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₁₀.tensor
    (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerR (Word.braid X₂ X₉)
    (X₁₀.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂
    (X₁₀.tensor (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerR (Word.braid X₁ X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor
    X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.braid X₂
    X₁₀) (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc
    X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor
    (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor
    (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄))))))))))) (@id ((xL_tpE3W1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids = ((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL
    X₄ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄
    (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor
    (X₆.tensor (X₇.tensor X₈))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor
    X₈)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor
    X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor
    X₁₀))))).comp ((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor X₄)) (X₉.tensor X₁₀)))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₈) (X₃.tensor X₄))) (X₉.tensor X₁₀))))).comp (Word.whiskerL
    X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor X₄)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₃ X₄ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid (X₃.tensor X₄) (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₁₀ (X₃.tensor X₄)))))))))).comp ((((Word.whiskerL X₁ (Word.whiskerL
    X₂ (Word.assocInv X₅ X₆ (X₇.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor X₆)
    (X₇.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ (X₅.tensor X₆)) (X₇.tensor
    (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅ X₆ X₂) (X₇.tensor (X₈.tensor (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor X₂) (X₇.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ X₂ (X₇.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))))).comp
    ((Word.whiskerL X₁ (Word.assocInv X₅ X₆ (X₂.tensor (X₇.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor X₆)
    (X₂.tensor (X₇.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))).comp ((icTgt ((Word.braid X₁ (X₅.tensor X₆)).comp (Word.assoc X₅ X₆ X₁))
    (((Word.assocInv X₂ X₇ (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))).comp (Word.whiskerR (Word.braid X₂ X₇) (X₈.tensor (X₉.tensor (X₁₀.tensor
    (X₃.tensor X₄)))))).comp (Word.assoc X₇ X₂ (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (((((((Word.assoc X₅ (X₆.tensor X₁) (X₇.tensor
    (X₂.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ X₁ (X₇.tensor (X₂.tensor (X₈.tensor (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₂ X₈) (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₉.tensor (X₁₀.tensor
    (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₁₀.tensor
    (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerR (Word.braid X₂ X₉)
    (X₁₀.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂
    (X₁₀.tensor (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerR (Word.braid X₁ X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor
    X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.braid X₂
    X₁₀) (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc
    X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor
    (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor
    (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄)))))))))))).braids) rfl) (xL_tpE3_h2_1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) ≪≫
  (rebrConj (xL_tpE3W2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_tpE3W3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso ((((((((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
    X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃
    (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assocInv X₃ X₄
    (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid (X₃.tensor X₄) (X₅.tensor
    (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp ((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor (X₇.tensor X₈))
    (X₃.tensor X₄)) (X₉.tensor X₁₀)))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₈) (X₃.tensor X₄)))
    (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor X₄))))
    (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor X₁₀))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
    X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL
    X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₃ X₄ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid (X₃.tensor X₄) (X₉.tensor X₁₀))))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₁₀ (X₃.tensor X₄)))))))))).comp
    ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL
    X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂
    (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₅
    X₆ X₇)) (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))) (tlW X₁ (trW (hexRVar₁W X₂ (X₅.tensor X₆) X₇).symm (X₈.tensor (X₉.tensor (X₁₀.tensor
    (X₃.tensor X₄)))))) ((((((((((((Word.whiskerL X₁ (Word.whiskerR (Word.whiskerR (Word.assoc X₅ X₆ X₇) X₂) (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₂) (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL
    X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂)) (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₁ (Word.assoc X₅
    (X₆.tensor (X₇.tensor X₂)) (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂)
    (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₈.tensor (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄))))))))).comp ((((Word.whiskerL X₁ (Word.assocInv X₅ X₆ (X₇.tensor (X₂.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor X₆) (X₇.tensor (X₂.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerR
    (Word.braid X₁ (X₅.tensor X₆)) (X₇.tensor (X₂.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (((Word.whiskerR (Word.assoc X₅ X₆ X₁)
    (X₇.tensor (X₂.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor X₁) (X₇.tensor (X₂.tensor (X₈.tensor (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ X₁ (X₇.tensor (X₂.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₂ X₈) (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₁₀.tensor (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerR (Word.braid X₂ X₉) (X₁₀.tensor
    (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₁₀.tensor
    (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerR (Word.braid X₁ X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor
    X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.braid X₂
    X₁₀) (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc
    X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor
    (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor
    (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄))))))))))) (@id ((xL_tpE3W2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids = (((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL
    X₄ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄
    (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor
    (X₆.tensor (X₇.tensor X₈))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor
    X₈)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor
    X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor
    X₁₀))))).comp ((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor X₄)) (X₉.tensor X₁₀)))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₈) (X₃.tensor X₄))) (X₉.tensor X₁₀))))).comp (Word.whiskerL
    X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor X₄)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₃ X₄ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid (X₃.tensor X₄) (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₁₀ (X₃.tensor X₄)))))))))).comp ((((Word.whiskerL X₁ (Word.whiskerL
    X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
    X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor
    (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₅ X₆ X₇)) (X₈.tensor (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerR (wR₁Tgt X₂ (X₅.tensor X₆) X₇) (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄)))))).comp ((((((((((((Word.whiskerL X₁ (Word.whiskerR (Word.whiskerR (Word.assoc X₅ X₆ X₇) X₂) (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₂) (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL
    X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂)) (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₁ (Word.assoc X₅
    (X₆.tensor (X₇.tensor X₂)) (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂)
    (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₈.tensor (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄))))))))).comp ((((Word.whiskerL X₁ (Word.assocInv X₅ X₆ (X₇.tensor (X₂.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor X₆) (X₇.tensor (X₂.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerR
    (Word.braid X₁ (X₅.tensor X₆)) (X₇.tensor (X₂.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (((Word.whiskerR (Word.assoc X₅ X₆ X₁)
    (X₇.tensor (X₂.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor X₁) (X₇.tensor (X₂.tensor (X₈.tensor (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ X₁ (X₇.tensor (X₂.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₂ X₈) (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₁₀.tensor (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerR (Word.braid X₂ X₉) (X₁₀.tensor
    (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₁₀.tensor
    (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerR (Word.braid X₁ X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor
    X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.braid X₂
    X₁₀) (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc
    X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor
    (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor
    (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄)))))))))))).braids) rfl) (xL_tpE3_h3_1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) ≪≫
  (rebrConj (xL_tpE3W3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_tpE3W4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (((((((((((Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
    X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃
    (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assocInv X₃ X₄
    (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid (X₃.tensor X₄) (X₅.tensor
    (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp ((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor (X₇.tensor X₈))
    (X₃.tensor X₄)) (X₉.tensor X₁₀)))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₈) (X₃.tensor X₄)))
    (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor X₄))))
    (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor X₁₀))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
    X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL
    X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₃ X₄ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid (X₃.tensor X₄) (X₉.tensor X₁₀))))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₁₀ (X₃.tensor X₄)))))))))).comp
    (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL
    X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂
    (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ (X₅.tensor
    (X₆.tensor X₇))) (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₂)
    (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂)) (X₈.tensor (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))))).comp ((Word.whiskerL X₁
    (Word.assocInv X₅ X₆ (X₇.tensor (X₂.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor X₆) (X₇.tensor
    (X₂.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))) (icW' ((Word.braid X₁ (X₅.tensor X₆)).comp (Word.assoc X₅ X₆ X₁)) (((Word.whiskerL X₇
    (Word.assocInv X₂ X₈ (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))).comp (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₂ X₈) (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄)))))).comp (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).symm ((((((Word.assoc X₅ (X₆.tensor X₁) (X₇.tensor (X₈.tensor
    (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ X₁ (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor
    (X₃.tensor X₄))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₁₀.tensor
    (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerR (Word.braid X₂ X₉)
    (X₁₀.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂
    (X₁₀.tensor (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerR (Word.braid X₁ X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor
    X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.braid X₂
    X₁₀) (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc
    X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor
    (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor
    (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄))))))))))) (@id ((xL_tpE3W3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids = ((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL
    X₄ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄
    (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor
    (X₆.tensor (X₇.tensor X₈))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor
    X₈)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor
    X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor
    X₁₀))))).comp ((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.assoc X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor X₄)) (X₉.tensor X₁₀)))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₈) (X₃.tensor X₄))) (X₉.tensor X₁₀))))).comp (Word.whiskerL
    X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor X₄)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₃ X₄ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid (X₃.tensor X₄) (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₁₀ (X₃.tensor X₄)))))))))).comp (((((Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor
    X₇)) (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor
    (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₂) (X₈.tensor (X₉.tensor (X₁₀.tensor
    (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂)) (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ X₆ (X₇.tensor
    (X₂.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor X₆) (X₇.tensor (X₂.tensor (X₈.tensor (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄))))))))).comp ((icTgt ((Word.braid X₁ (X₅.tensor X₆)).comp (Word.assoc X₅ X₆ X₁)) (((Word.whiskerL X₇ (Word.assocInv X₂ X₈
    (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))).comp (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₂ X₈) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp
    (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp ((((((Word.assoc X₅ (X₆.tensor X₁) (X₇.tensor (X₈.tensor (X₂.tensor
    (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ X₁ (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₁₀.tensor (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerR (Word.braid X₂ X₉) (X₁₀.tensor
    (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₁₀.tensor
    (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerR (Word.braid X₁ X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor
    X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.braid X₂
    X₁₀) (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc
    X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor
    (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor
    (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄)))))))))))).braids) rfl) (xL_tpE3_h4_1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))
end

end TwoDualizableData

end Cattrace
