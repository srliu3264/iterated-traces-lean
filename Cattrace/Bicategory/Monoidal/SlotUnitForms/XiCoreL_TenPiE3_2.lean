import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenPiE3_1

/-! # `XiCoreL_TenPiE3_2`: γ₁'s ten-strand part E3 in γ₁'s frame as a `rebrConj` chain, factors 5–8 (definitions only)

G3 left holder of `gamma1Slot_xi`, 2026-10-27 04:17Z; module `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenPiE3_2`. Piece 2 of 3 of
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

theorem xL_tpE3_h5_1 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) :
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
    (Word.assoc X₉ X₁₀ (X₃.tensor X₄)))))))))).comp ((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈
    (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₈)) (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₈))) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁
    (Word.whiskerR (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ X₈))) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁
    (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) X₈)) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerR
    (Word.braid X₂ ((X₅.tensor (X₆.tensor X₇)).tensor X₈)) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))).comp ((((((((((((((Word.whiskerL X₁ (Word.whiskerR
    (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₈) X₂) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerR
    (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₈)) X₂) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅ (X₆.tensor
    (X₇.tensor X₈)) X₂) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₈) X₂))
    (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ X₂))) (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor X₂))) (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor X₂)) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL
    X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor X₂) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))).comp ((((Word.whiskerL X₁ (Word.assocInv X₅ X₆
    (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor X₆) (X₇.tensor (X₈.tensor (X₂.tensor
    (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerR (Word.braid X₁ (X₅.tensor X₆)) (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor
    (X₃.tensor X₄)))))))).comp (((Word.whiskerR (Word.assoc X₅ X₆ X₁) (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp
    (Word.assoc X₅ (X₆.tensor X₁) (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ X₁
    (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁
    (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerR (Word.braid X₂ X₉) (X₁₀.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₁₀.tensor (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.assocInv X₁ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerR (Word.braid
    X₁ X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor
    (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈
    (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
    X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.braid X₂ X₁₀) (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv
    X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈)
    (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor
    (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))).braids = (xL_tpE3W5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xL_tpE3_h6_1 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) :
    (((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor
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
    (Word.assoc X₉ X₁₀ (X₃.tensor X₄)))))))))).comp ((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈
    (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₈)) (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₈))) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁
    (Word.whiskerR (Word.braid X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (((((((Word.whiskerL X₁
    (Word.whiskerR (Word.assoc X₅ (X₆.tensor (X₇.tensor X₈)) X₂) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL
    X₅ (Word.assoc X₆ (X₇.tensor X₈) X₂)) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.assoc X₇ X₈ X₂))) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor X₂))) (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor X₂)) (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor X₂) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))))).comp
    ((((Word.whiskerL X₁ (Word.assocInv X₅ X₆ (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor
    X₆) (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerR (Word.braid X₁ (X₅.tensor X₆)) (X₇.tensor (X₈.tensor
    (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (((Word.whiskerR (Word.assoc X₅ X₆ X₁) (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor
    (X₃.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor X₁) (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL
    X₅ (Word.assoc X₆ X₁ (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.assocInv X₁ X₇ (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.assocInv X₆ (X₁.tensor X₇) (X₈.tensor
    (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.assocInv X₅ (X₆.tensor (X₁.tensor X₇)) (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor
    (X₃.tensor X₄)))))))).comp ((icTgt (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.braid X₁ X₇))) (((Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₁₀.tensor (X₃.tensor
    X₄)))).comp (Word.whiskerL X₈ (Word.whiskerR (Word.braid X₂ X₉) (X₁₀.tensor (X₃.tensor X₄))))).comp (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₁₀.tensor
    (X₃.tensor X₄)))))).comp (((((Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL
    X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
    X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
    X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.braid X₂ X₁₀) (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
    X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR
    (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁
    (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))).braids = (xL_tpE3W6 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xL_tpE3_h7_1 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) :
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
    (Word.assoc X₉ X₁₀ (X₃.tensor X₄)))))))))).comp ((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈
    (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₈)) (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₈))) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁
    (Word.whiskerR (Word.braid X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (((((((Word.whiskerL X₁
    (Word.whiskerR (Word.assoc X₅ (X₆.tensor (X₇.tensor X₈)) X₂) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL
    X₅ (Word.assoc X₆ (X₇.tensor X₈) X₂)) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.assoc X₇ X₈ X₂))) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor X₂))) (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor X₂)) (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor X₂) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))))).comp
    ((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁
    (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇))
    (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerR (Word.whiskerL X₁ (Word.assocInv X₅ X₆ X₇)) (X₈.tensor (X₂.tensor
    (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerR (Word.braid X₁ ((X₅.tensor X₆).tensor X₇)) (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor
    (X₃.tensor X₄)))))).comp (((((((((Word.whiskerR (Word.whiskerR (Word.assoc X₅ X₆ X₇) X₁) (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄)))))).comp (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₁) (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerR
    (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)) (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor (X₇.tensor X₁))
    (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₂.tensor (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₁₀.tensor (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerR (Word.braid X₂ X₉) (X₁₀.tensor
    (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₁₀.tensor
    (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv
    X₂ X₁₀ (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉
    (Word.whiskerR (Word.braid X₂ X₁₀) (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈
    (Word.whiskerL X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor
    (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor
    (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor
    (X₂.tensor (X₃.tensor X₄)))))))))))).braids = (xL_tpE3W7 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xL_tpE3_h8_1 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) :
    ((((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor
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
    (Word.assoc X₉ X₁₀ (X₃.tensor X₄)))))))))).comp ((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈
    (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₈)) (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₈))) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁
    (Word.whiskerR (Word.braid X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (((((((Word.whiskerL X₁
    (Word.whiskerR (Word.assoc X₅ (X₆.tensor (X₇.tensor X₈)) X₂) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL
    X₅ (Word.assoc X₆ (X₇.tensor X₈) X₂)) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.assoc X₇ X₈ X₂))) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor X₂))) (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor X₂)) (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor X₂) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))))).comp
    (((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁
    (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇))
    (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerR (Word.braid X₁ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₂.tensor
    (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (((((Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₁) (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor
    (X₃.tensor X₄)))))).comp (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)) (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp
    (Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆
    (X₇.tensor X₁) (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor
    (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈
    (Word.assocInv X₂ X₉ (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈
    (Word.whiskerR (Word.braid X₂ X₉) (X₁₀.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₁₀.tensor (X₃.tensor X₄)))))))))).comp ((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈
    (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor X₈) (X₉.tensor (X₂.tensor
    (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor X₈)) (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor
    X₄))))))).comp (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor X₈))) (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp ((icTgt (Word.whiskerL
    X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₁ X₈)))) (((Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄))).comp (Word.whiskerL X₉
    (Word.whiskerR (Word.braid X₂ X₁₀) (X₃.tensor X₄)))).comp (Word.whiskerL X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄))))).comp ((((Word.assoc X₅ (X₆.tensor
    (X₇.tensor (X₈.tensor X₁))) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor X₁))
    (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor X₁) (X₉.tensor (X₁₀.tensor
    (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄))))))))))).braids = (xL_tpE3W8 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

end Braids

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

noncomputable section

set_option maxHeartbeats 20000000 in
/-- `xL_tenPiE3`, factors 5–8, from `xL_tpE3W4` to `xL_tpE3W8`. -/
def xL_tenPiE3_2 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : (xL_tpE3W4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).eval ≅ (xL_tpE3W8 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).eval :=
  (rebrConj (xL_tpE3W4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_tpE3W5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso ((((((((((Word.whiskerL X₁ (Word.whiskerL X₂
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
    ((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₈)) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂
    (X₅.tensor (X₆.tensor (X₇.tensor X₈))) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₂ (Word.whiskerL X₅
    (Word.assocInv X₆ X₇ X₈))) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor
    X₇) X₈)) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))) (tlW X₁ (trW (hexRVar₁W X₂ (X₅.tensor (X₆.tensor X₇)) X₈).symm (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄))))) ((((((((((((((Word.whiskerL X₁ (Word.whiskerR (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₈) X₂) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))).comp
    (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₈)) X₂) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL
    X₁ (Word.whiskerR (Word.assoc X₅ (X₆.tensor (X₇.tensor X₈)) X₂) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerR
    (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₈) X₂)) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.assoc X₇ X₈ X₂))) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor
    X₂))) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor X₂)) (X₉.tensor (X₁₀.tensor
    (X₃.tensor X₄))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor X₂) (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄))))))))).comp ((((Word.whiskerL X₁ (Word.assocInv X₅ X₆ (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp
    (Word.assocInv X₁ (X₅.tensor X₆) (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerR (Word.braid X₁
    (X₅.tensor X₆)) (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (((Word.whiskerR (Word.assoc X₅ X₆ X₁) (X₇.tensor
    (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor X₁) (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ X₁ (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₁₀.tensor (X₃.tensor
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
    X₄))))))))))) (@id ((xL_tpE3W4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids = (((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄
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
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₁₀ (X₃.tensor X₄)))))))))).comp ((((((Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
    (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₈)) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor
    (X₇.tensor X₈))) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇
    X₈))) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) X₈)) (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerR (wR₁Tgt X₂ (X₅.tensor (X₆.tensor X₇)) X₈) (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄))))).comp ((((((((((((((Word.whiskerL X₁ (Word.whiskerR (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₈) X₂) (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₈)) X₂) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp
    (Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅ (X₆.tensor (X₇.tensor X₈)) X₂) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁
    (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₈) X₂)) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerR
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ X₂))) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor
    (X₇.tensor (X₈.tensor X₂))) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor X₂))
    (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor X₂) (X₉.tensor (X₁₀.tensor
    (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄))))))))).comp ((((Word.whiskerL X₁ (Word.assocInv X₅ X₆ (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp
    (Word.assocInv X₁ (X₅.tensor X₆) (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerR (Word.braid X₁
    (X₅.tensor X₆)) (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (((Word.whiskerR (Word.assoc X₅ X₆ X₁) (X₇.tensor
    (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor X₁) (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ X₁ (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₁ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₁₀.tensor (X₃.tensor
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
    X₄)))))))))))).braids) rfl) (xL_tpE3_h5_1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) ≪≫
  (rebrConj (xL_tpE3W5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_tpE3W6 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso ((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂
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
    ((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₈)) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂
    (X₅.tensor (X₆.tensor (X₇.tensor X₈))) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ (X₅.tensor
    (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (((((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅ (X₆.tensor (X₇.tensor
    X₈)) X₂) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₈) X₂)) (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ X₂))) (X₉.tensor (X₁₀.tensor
    (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor X₂))) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor X₂)) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor X₂) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))))).comp ((((Word.whiskerL X₁ (Word.assocInv X₅ X₆
    (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor X₆) (X₇.tensor (X₈.tensor (X₂.tensor
    (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerR (Word.braid X₁ (X₅.tensor X₆)) (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor
    (X₃.tensor X₄)))))))).comp (((Word.whiskerR (Word.assoc X₅ X₆ X₁) (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp
    (Word.assoc X₅ (X₆.tensor X₁) (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ X₁
    (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ X₇ (X₈.tensor
    (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.assocInv X₆ (X₁.tensor X₇) (X₈.tensor (X₂.tensor (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.assocInv X₅ (X₆.tensor (X₁.tensor X₇)) (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))
    (icW' (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.braid X₁ X₇))) (((Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₁₀.tensor (X₃.tensor X₄)))).comp (Word.whiskerL
    X₈ (Word.whiskerR (Word.braid X₂ X₉) (X₁₀.tensor (X₃.tensor X₄))))).comp (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₁₀.tensor (X₃.tensor X₄))))))
    (((((Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₅ (Word.assoc X₆
    (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor
    (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈
    (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
    X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.braid X₂ X₁₀) (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv
    X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈)
    (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor
    (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))) (@id ((xL_tpE3W5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids = (((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂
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
    ((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₈)) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂
    (X₅.tensor (X₆.tensor (X₇.tensor X₈))) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ (X₅.tensor
    (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (((((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅ (X₆.tensor (X₇.tensor
    X₈)) X₂) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₈) X₂)) (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ X₂))) (X₉.tensor (X₁₀.tensor
    (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor X₂))) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor X₂)) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor X₂) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))))).comp ((((Word.whiskerL X₁ (Word.assocInv X₅ X₆
    (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor X₆) (X₇.tensor (X₈.tensor (X₂.tensor
    (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerR (Word.braid X₁ (X₅.tensor X₆)) (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor
    (X₃.tensor X₄)))))))).comp (((Word.whiskerR (Word.assoc X₅ X₆ X₁) (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp
    (Word.assoc X₅ (X₆.tensor X₁) (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ X₁
    (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₁ X₇ (X₈.tensor
    (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.assocInv X₆ (X₁.tensor X₇) (X₈.tensor (X₂.tensor (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.assocInv X₅ (X₆.tensor (X₁.tensor X₇)) (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp
    ((icSrc (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.braid X₁ X₇))) (((Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₁₀.tensor (X₃.tensor X₄)))).comp (Word.whiskerL
    X₈ (Word.whiskerR (Word.braid X₂ X₉) (X₁₀.tensor (X₃.tensor X₄))))).comp (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₁₀.tensor (X₃.tensor X₄)))))).comp
    (((((Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₅ (Word.assoc X₆
    (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor
    (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈
    (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
    X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.braid X₂ X₁₀) (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv
    X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈)
    (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor
    (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))).braids) rfl) (xL_tpE3_h6_1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) ≪≫
  (rebrConj (xL_tpE3W6 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_tpE3W7 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (((((((((((Word.whiskerL X₁ (Word.whiskerL X₂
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
    ((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₈)) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂
    (X₅.tensor (X₆.tensor (X₇.tensor X₈))) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ (X₅.tensor
    (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (((((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅ (X₆.tensor (X₇.tensor
    X₈)) X₂) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₈) X₂)) (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ X₂))) (X₉.tensor (X₁₀.tensor
    (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor X₂))) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor X₂)) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor X₂) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₅
    (Word.assocInv X₆ X₇ (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
    (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor
    (X₃.tensor X₄))))))).comp (Word.whiskerR (Word.whiskerL X₁ (Word.assocInv X₅ X₆ X₇)) (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))
    (trW (hexRVar₁W X₁ (X₅.tensor X₆) X₇).symm (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))) (((((((((Word.whiskerR (Word.whiskerR
    (Word.assoc X₅ X₆ X₇) X₁) (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₁) (X₈.tensor
    (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)) (X₈.tensor (X₂.tensor (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp
    (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.assoc X₇ X₁ (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
    (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerR (Word.braid X₂ X₉) (X₁₀.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₁₀.tensor (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR (Word.braid X₂ X₁₀) (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL
    X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL
    X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))) (@id ((xL_tpE3W6 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids =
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
    (Word.assoc X₉ X₁₀ (X₃.tensor X₄)))))))))).comp ((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈
    (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₈)) (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₈))) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁
    (Word.whiskerR (Word.braid X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (((((((Word.whiskerL X₁
    (Word.whiskerR (Word.assoc X₅ (X₆.tensor (X₇.tensor X₈)) X₂) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL
    X₅ (Word.assoc X₆ (X₇.tensor X₈) X₂)) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.assoc X₇ X₈ X₂))) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor X₂))) (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor X₂)) (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor X₂) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))))).comp
    ((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁
    (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇))
    (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerR (Word.whiskerL X₁ (Word.assocInv X₅ X₆ X₇)) (X₈.tensor (X₂.tensor
    (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerR (wR₁Tgt X₁ (X₅.tensor X₆) X₇) (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄)))))).comp (((((((((Word.whiskerR (Word.whiskerR (Word.assoc X₅ X₆ X₇) X₁) (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp
    (Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₁) (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerR (Word.whiskerL X₅
    (Word.assoc X₆ X₇ X₁)) (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor
    (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor
    (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₁₀.tensor (X₃.tensor X₄)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerR (Word.braid X₂ X₉) (X₁₀.tensor (X₃.tensor
    X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₁₀.tensor (X₃.tensor
    X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀
    (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerR
    (Word.braid X₂ X₁₀) (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉
    (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor
    (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₁ X₈) (X₉.tensor (X₁₀.tensor
    (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄)))))))))))).braids) rfl) (xL_tpE3_h7_1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) ≪≫
  (rebrConj (xL_tpE3W7 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_tpE3W8 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂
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
    ((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₈)) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂
    (X₅.tensor (X₆.tensor (X₇.tensor X₈))) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.braid X₂ (X₅.tensor
    (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (((((((Word.whiskerL X₁ (Word.whiskerR (Word.assoc X₅ (X₆.tensor (X₇.tensor
    X₈)) X₂) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₈) X₂)) (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ X₂))) (X₉.tensor (X₁₀.tensor
    (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor X₂))) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor X₂)) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₁
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor X₂) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₅
    (Word.assocInv X₆ X₇ (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
    (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor
    (X₃.tensor X₄))))))).comp (Word.whiskerR (Word.braid X₁ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp
    (((((Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₁) (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerR (Word.whiskerL X₅
    (Word.assoc X₆ X₇ X₁)) (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor
    (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor
    (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))))).comp
    (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₁₀.tensor (X₃.tensor X₄)))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerR (Word.braid X₂ X₉) (X₁₀.tensor (X₃.tensor
    X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₁₀.tensor (X₃.tensor
    X₄)))))))))).comp ((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor
    X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor X₈) (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp
    (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor X₈)) (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.assocInv X₅ (X₆.tensor
    (X₇.tensor (X₁.tensor X₈))) (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))) (icW' (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid
    X₁ X₈)))) (((Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄))).comp (Word.whiskerL X₉ (Word.whiskerR (Word.braid X₂ X₁₀) (X₃.tensor X₄)))).comp
    (Word.whiskerL X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄))))) ((((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor X₁))) (X₉.tensor (X₁₀.tensor (X₂.tensor
    (X₃.tensor X₄))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor X₁)) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor X₁) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅
    (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))) (@id ((xL_tpE3W7 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉
    X₁₀).braids = ((((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈
    (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₈)
    (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₈)) (X₉.tensor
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
    (Word.assoc X₉ X₁₀ (X₃.tensor X₄)))))))))).comp ((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈
    (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₈)) (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₈))) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁
    (Word.whiskerR (Word.braid X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (((((((Word.whiskerL X₁
    (Word.whiskerR (Word.assoc X₅ (X₆.tensor (X₇.tensor X₈)) X₂) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL
    X₅ (Word.assoc X₆ (X₇.tensor X₈) X₂)) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerR (Word.whiskerL X₅ (Word.whiskerL X₆
    (Word.assoc X₇ X₈ X₂))) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor X₂))) (X₉.tensor
    (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor X₂)) (X₉.tensor (X₁₀.tensor (X₃.tensor
    X₄))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor X₂) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp
    (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))))).comp
    (((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁
    (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇))
    (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerR (Word.braid X₁ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₂.tensor
    (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (((((Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₁) (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor
    (X₃.tensor X₄)))))).comp (Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)) (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp
    (Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆
    (X₇.tensor X₁) (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor
    (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈
    (Word.assocInv X₂ X₉ (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈
    (Word.whiskerR (Word.braid X₂ X₉) (X₁₀.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
    (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₁₀.tensor (X₃.tensor X₄)))))))))).comp ((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈
    (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor X₈) (X₉.tensor (X₂.tensor
    (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor X₈)) (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor
    X₄))))))).comp (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor X₈))) (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp ((icSrc (Word.whiskerL
    X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₁ X₈)))) (((Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄))).comp (Word.whiskerL X₉
    (Word.whiskerR (Word.braid X₂ X₁₀) (X₃.tensor X₄)))).comp (Word.whiskerL X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄))))).comp ((((Word.assoc X₅ (X₆.tensor
    (X₇.tensor (X₈.tensor X₁))) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor X₁))
    (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor X₁) (X₉.tensor (X₁₀.tensor
    (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor
    X₄))))))))))).braids) rfl) (xL_tpE3_h8_1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))
end

end TwoDualizableData

end Cattrace
