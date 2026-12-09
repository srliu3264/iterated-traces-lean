import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_AZ.Defs2

/-!
# The left core `XiCoreL_AZ`: the stations of the chain derivation (4 of 4)

The intermediate words of the hom-level derivation of `xcLAZ_core` (stations and contexts of the atoms, ten strands `X₁ … X₁₀`), as
abbreviations `xcLAZ_wd<n>`, so that the stage lemmas `XiCoreL_AZ/Stage*` are stated between short names.
-/
universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u}

abbrev xcLAZ_wd120 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.braid X₃ X₄).whiskerR (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀))))))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₄ X₃ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₄ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₄ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ (Word.assocInv
      X₃ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₄ (X₃.tensor (X₅.tensor (X₆.tensor
      X₇))) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assocInv X₄ X₃ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₉.tensor
      X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.braid (X₄.tensor X₃) (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))).comp
      (((((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc X₅ (X₆.tensor X₇) (X₄.tensor X₃)).whiskerR (X₈.tensor (X₉.tensor X₁₀))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₄.tensor X₃))).whiskerR (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₄.tensor X₃))) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc
      X₆ (X₇.tensor (X₄.tensor X₃)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      (X₄.tensor X₃) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc
      X₄ X₃ (X₈.tensor (X₉.tensor X₁₀))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₄
      X₃ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid X₄ X₃).whiskerR
      (X₈.tensor (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₃ X₄ (X₈.tensor
      (X₉.tensor X₁₀)))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL
      X₄ (Word.assocInv X₈ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL
      X₄ ((Word.braid X₈ X₉).whiskerR X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈ X₁₀)))))))))).comp (((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇
      X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₃) (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assocInv X₆ X₇ X₃)).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ ((Word.assocInv X₅ (X₆.tensor X₇) X₃).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.braid
      (X₅.tensor (X₆.tensor X₇)) X₃).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor
      X₇)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor X₇) (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp
      (((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₅.tensor
      (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ ((Word.assocInv X₂ X₃ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ ((Word.braid (X₂.tensor X₃) (X₅.tensor (X₆.tensor X₇))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp
      ((((((Word.whiskerL X₁ ((Word.assoc X₅ (X₆.tensor X₇) (X₂.tensor X₃)).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp (Word.whiskerL X₁ ((Word.whiskerL
      X₅ (Word.assoc X₆ X₇ (X₂.tensor X₃))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₂.tensor
      X₃))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor X₃)) (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (((((((((((((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor (X₄.tensor X₉))) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))) (X₈.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor
      (X₄.tensor X₉))))) (X₈.tensor X₁₀)))).comp (Word.whiskerL X₁ ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ X₄
      X₉))))).whiskerR (X₈.tensor X₁₀)))).comp (Word.whiskerL X₁ ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor X₄) X₉)))).whiskerR
      (X₈.tensor X₁₀)))).comp (Word.whiskerL X₁ ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor X₄)) X₉))).whiskerR (X₈.tensor X₁₀)))).comp
      (Word.whiskerL X₁ ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) X₉)).whiskerR (X₈.tensor X₁₀)))).comp (Word.whiskerL X₁ ((Word.assocInv
      X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))) X₉).whiskerR (X₈.tensor X₁₀)))).comp (Word.whiskerL X₁ ((Word.braid (X₅.tensor (X₆.tensor (X₇.tensor
      (X₂.tensor (X₃.tensor X₄))))) X₉).whiskerR (X₈.tensor X₁₀)))).comp ((((((Word.whiskerL X₁ (Word.assoc X₉ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor
      X₄))))) (X₈.tensor X₁₀))).comp (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))) (X₈.tensor X₁₀))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀))))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₈.tensor X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₁₀ X₄)))))))))).comp (((((((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₅ (X₆.tensor X₇)
      (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₉ (X₅.tensor (X₆.tensor X₇)) (X₂.tensor (X₃.tensor (X₈.tensor
      (X₁₀.tensor X₄))))))).comp (Word.assocInv X₁ (X₉.tensor (X₅.tensor (X₆.tensor X₇))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.assocInv
      X₁ X₉ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.braid (X₁.tensor X₉) (X₅.tensor (X₆.tensor X₇))).whiskerR
      (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp (((((((Word.assoc X₅ (X₆.tensor X₇) (X₁.tensor X₉)).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor
      X₄))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₁.tensor X₉))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp (Word.assoc X₅ (X₆.tensor
      (X₇.tensor (X₁.tensor X₉))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor X₉)) (X₂.tensor
      (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor X₉) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor
      X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ X₉ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))))))).comp ((((((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor X₁₀) X₄)))))))).comp (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor (X₈.tensor X₁₀)) X₄))))))).comp (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ ((Word.assocInv X₂ X₃ (X₈.tensor X₁₀)).whiskerR X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ ((Word.braid (X₂.tensor X₃) (X₈.tensor X₁₀)).whiskerR X₄))))))).comp ((((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ ((Word.assoc X₈ X₁₀ (X₂.tensor X₃)).whiskerR X₄)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ (X₁₀.tensor (X₂.tensor X₃)) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₁₀ (X₂.tensor X₃) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor
      X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.assocInv X₁ X₉ X₈).whiskerR (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid (X₁.tensor X₉) X₈).whiskerR (X₁₀.tensor (X₂.tensor
      (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))))
abbrev xcLAZ_wd121 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.braid X₃ X₄).whiskerR (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀))))))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₄ X₃ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₄ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₄ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ (Word.assocInv
      X₃ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₄ (X₃.tensor (X₅.tensor (X₆.tensor
      X₇))) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assocInv X₄ X₃ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₉.tensor
      X₁₀))))))
abbrev xcLAZ_wd122 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc X₅ (X₆.tensor X₇) (X₄.tensor X₃)).whiskerR
      (X₈.tensor (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₄.tensor X₃))).whiskerR (X₈.tensor (X₉.tensor
      X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₄.tensor X₃))) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₄.tensor X₃)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₄.tensor X₃) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₄ X₃ (X₈.tensor (X₉.tensor X₁₀))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assocInv X₄ X₃ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ ((Word.braid X₄ X₃).whiskerR (X₈.tensor (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assoc X₃ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
      (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₈ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ ((Word.braid X₈ X₉).whiskerR X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈ X₁₀)))))))))).comp (((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.assocInv X₇ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assocInv X₆ X₇ X₃)).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assocInv X₅ (X₆.tensor X₇) X₃).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ ((Word.braid (X₅.tensor (X₆.tensor X₇)) X₃).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc
      X₅ (X₆.tensor X₇) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆
      X₇ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇
      (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp
      (Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ ((Word.assocInv
      X₂ X₃ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ ((Word.braid (X₂.tensor X₃) (X₅.tensor (X₆.tensor
      X₇))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((((((Word.whiskerL X₁ ((Word.assoc X₅ (X₆.tensor X₇) (X₂.tensor X₃)).whiskerR (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀))))).comp (Word.whiskerL X₁ ((Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₂.tensor X₃))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp
      (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₂.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅
      (Word.assoc X₆ (X₇.tensor (X₂.tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc
      X₇ (X₂.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂
      X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (((((((((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂
      (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor (X₄.tensor
      X₉))) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))) (X₈.tensor X₁₀))))).comp
      (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉))))) (X₈.tensor X₁₀)))).comp (Word.whiskerL X₁ ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉))))).whiskerR (X₈.tensor X₁₀)))).comp (Word.whiskerL X₁ ((Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor X₄) X₉)))).whiskerR (X₈.tensor X₁₀)))).comp (Word.whiskerL X₁ ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor X₄)) X₉))).whiskerR (X₈.tensor X₁₀)))).comp (Word.whiskerL X₁ ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor
      (X₃.tensor X₄))) X₉)).whiskerR (X₈.tensor X₁₀)))).comp (Word.whiskerL X₁ ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))) X₉).whiskerR
      (X₈.tensor X₁₀)))).comp (Word.whiskerL X₁ ((Word.braid (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) X₉).whiskerR (X₈.tensor X₁₀)))).comp
      ((((((Word.whiskerL X₁ (Word.assoc X₉ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) (X₈.tensor X₁₀))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))) (X₈.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assoc
      X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc
      X₂ (X₃.tensor X₄) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂
      (Word.assoc X₃ X₄ (X₈.tensor X₁₀))))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₈.tensor X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
      (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₁₀ X₄)))))))))).comp (((((((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assocInv X₆ X₇
      (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₅ (X₆.tensor X₇) (X₂.tensor (X₃.tensor (X₈.tensor
      (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₉ (X₅.tensor (X₆.tensor X₇)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.assocInv
      X₁ (X₉.tensor (X₅.tensor (X₆.tensor X₇))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.assocInv X₁ X₉ (X₅.tensor (X₆.tensor X₇))).whiskerR
      (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.braid (X₁.tensor X₉) (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor
      (X₁₀.tensor X₄)))))).comp (((((((Word.assoc X₅ (X₆.tensor X₇) (X₁.tensor X₉)).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.whiskerL
      X₅ (Word.assoc X₆ X₇ (X₁.tensor X₉))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor
      X₉))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor X₉)) (X₂.tensor (X₃.tensor (X₈.tensor
      (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor X₉) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ X₉ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))))))).comp ((((((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor X₁₀) X₄)))))))).comp (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor (X₈.tensor X₁₀)) X₄))))))).comp (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ ((Word.assocInv X₂ X₃ (X₈.tensor X₁₀)).whiskerR X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ ((Word.braid (X₂.tensor X₃) (X₈.tensor X₁₀)).whiskerR X₄))))))).comp ((((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ ((Word.assoc X₈ X₁₀ (X₂.tensor X₃)).whiskerR X₄)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ (X₁₀.tensor (X₂.tensor X₃)) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₁₀ (X₂.tensor X₃) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor
      X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.assocInv X₁ X₉ X₈).whiskerR (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid (X₁.tensor X₉) X₈).whiskerR (X₁₀.tensor (X₂.tensor
      (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))
abbrev xcLAZ_wd123 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.braid X₃ X₄).whiskerR (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀))))))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₄ X₃ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₄ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₄ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ (Word.assocInv
      X₃ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₄ (X₃.tensor (X₅.tensor (X₆.tensor
      X₇))) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assocInv X₄ X₃ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₉.tensor
      X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ ((((Word.braid X₄ X₃).whiskerR (X₅.tensor (X₆.tensor X₇))).comp (Word.braid (X₃.tensor X₄) (X₅.tensor
      (X₆.tensor X₇)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))).comp ((((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc X₅ (X₆.tensor X₇) (X₃.tensor
      X₄)).whiskerR (X₈.tensor (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₃.tensor X₄))).whiskerR (X₈.tensor
      (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₃.tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₃ X₄ (X₈.tensor (X₉.tensor X₁₀))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₈ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ ((Word.braid X₈ X₉).whiskerR X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈ X₁₀)))))))))).comp (((((((Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor
      X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assocInv X₆ X₇ X₃)).whiskerR (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assocInv X₅ (X₆.tensor X₇) X₃).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.braid (X₅.tensor (X₆.tensor X₇)) X₃).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor X₇) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
      (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor
      X₇) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL
      X₁ ((Word.assocInv X₂ X₃ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ ((Word.braid (X₂.tensor X₃)
      (X₅.tensor (X₆.tensor X₇))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((((((Word.whiskerL X₁ ((Word.assoc X₅ (X₆.tensor X₇) (X₂.tensor X₃)).whiskerR
      (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp (Word.whiskerL X₁ ((Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₂.tensor X₃))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀)))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₂.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc
      X₇ (X₂.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂
      X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (((((((((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂
      (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor (X₄.tensor
      X₉))) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))) (X₈.tensor X₁₀))))).comp
      (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉))))) (X₈.tensor X₁₀)))).comp (Word.whiskerL X₁ ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉))))).whiskerR (X₈.tensor X₁₀)))).comp (Word.whiskerL X₁ ((Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor X₄) X₉)))).whiskerR (X₈.tensor X₁₀)))).comp (Word.whiskerL X₁ ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor X₄)) X₉))).whiskerR (X₈.tensor X₁₀)))).comp (Word.whiskerL X₁ ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor
      (X₃.tensor X₄))) X₉)).whiskerR (X₈.tensor X₁₀)))).comp (Word.whiskerL X₁ ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))) X₉).whiskerR
      (X₈.tensor X₁₀)))).comp (Word.whiskerL X₁ ((Word.braid (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) X₉).whiskerR (X₈.tensor X₁₀)))).comp
      ((((((Word.whiskerL X₁ (Word.assoc X₉ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) (X₈.tensor X₁₀))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))) (X₈.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assoc
      X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc
      X₂ (X₃.tensor X₄) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂
      (Word.assoc X₃ X₄ (X₈.tensor X₁₀))))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₈.tensor X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
      (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₁₀ X₄)))))))))).comp (((((((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assocInv X₆ X₇
      (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₅ (X₆.tensor X₇) (X₂.tensor (X₃.tensor (X₈.tensor
      (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₉ (X₅.tensor (X₆.tensor X₇)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.assocInv
      X₁ (X₉.tensor (X₅.tensor (X₆.tensor X₇))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.assocInv X₁ X₉ (X₅.tensor (X₆.tensor X₇))).whiskerR
      (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.braid (X₁.tensor X₉) (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor
      (X₁₀.tensor X₄)))))).comp (((((((Word.assoc X₅ (X₆.tensor X₇) (X₁.tensor X₉)).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.whiskerL
      X₅ (Word.assoc X₆ X₇ (X₁.tensor X₉))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor
      X₉))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor X₉)) (X₂.tensor (X₃.tensor (X₈.tensor
      (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor X₉) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ X₉ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))))))).comp ((((((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor X₁₀) X₄)))))))).comp (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor (X₈.tensor X₁₀)) X₄))))))).comp (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ ((Word.assocInv X₂ X₃ (X₈.tensor X₁₀)).whiskerR X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ ((Word.braid (X₂.tensor X₃) (X₈.tensor X₁₀)).whiskerR X₄))))))).comp ((((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ ((Word.assoc X₈ X₁₀ (X₂.tensor X₃)).whiskerR X₄)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ (X₁₀.tensor (X₂.tensor X₃)) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₁₀ (X₂.tensor X₃) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor
      X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.assocInv X₁ X₉ X₈).whiskerR (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid (X₁.tensor X₉) X₈).whiskerR (X₁₀.tensor (X₂.tensor
      (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))))
abbrev xcLAZ_wd124 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc X₅ (X₆.tensor X₇) (X₃.tensor X₄)).whiskerR
      (X₈.tensor (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₃.tensor X₄))).whiskerR (X₈.tensor (X₉.tensor
      X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₃.tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₃ X₄ (X₈.tensor (X₉.tensor X₁₀))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₈ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ ((Word.braid X₈ X₉).whiskerR X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈ X₁₀)))))))))).comp (((((((Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor
      X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assocInv X₆ X₇ X₃)).whiskerR (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assocInv X₅ (X₆.tensor X₇) X₃).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.braid (X₅.tensor (X₆.tensor X₇)) X₃).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor X₇) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
      (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor
      X₇) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL
      X₁ ((Word.assocInv X₂ X₃ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ ((Word.braid (X₂.tensor X₃)
      (X₅.tensor (X₆.tensor X₇))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((((((Word.whiskerL X₁ ((Word.assoc X₅ (X₆.tensor X₇) (X₂.tensor X₃)).whiskerR
      (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp (Word.whiskerL X₁ ((Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₂.tensor X₃))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀)))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₂.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc
      X₇ (X₂.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂
      X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (((((((((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂
      (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor (X₄.tensor
      X₉))) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))) (X₈.tensor X₁₀))))).comp
      (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉))))) (X₈.tensor X₁₀)))).comp (Word.whiskerL X₁ ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉))))).whiskerR (X₈.tensor X₁₀)))).comp (Word.whiskerL X₁ ((Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor X₄) X₉)))).whiskerR (X₈.tensor X₁₀)))).comp (Word.whiskerL X₁ ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor X₄)) X₉))).whiskerR (X₈.tensor X₁₀)))).comp (Word.whiskerL X₁ ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor
      (X₃.tensor X₄))) X₉)).whiskerR (X₈.tensor X₁₀)))).comp (Word.whiskerL X₁ ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))) X₉).whiskerR
      (X₈.tensor X₁₀)))).comp (Word.whiskerL X₁ ((Word.braid (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) X₉).whiskerR (X₈.tensor X₁₀)))).comp
      ((((((Word.whiskerL X₁ (Word.assoc X₉ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) (X₈.tensor X₁₀))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))) (X₈.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assoc
      X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc
      X₂ (X₃.tensor X₄) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂
      (Word.assoc X₃ X₄ (X₈.tensor X₁₀))))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₈.tensor X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
      (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₁₀ X₄)))))))))).comp (((((((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assocInv X₆ X₇
      (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₅ (X₆.tensor X₇) (X₂.tensor (X₃.tensor (X₈.tensor
      (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₉ (X₅.tensor (X₆.tensor X₇)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.assocInv
      X₁ (X₉.tensor (X₅.tensor (X₆.tensor X₇))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.assocInv X₁ X₉ (X₅.tensor (X₆.tensor X₇))).whiskerR
      (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.braid (X₁.tensor X₉) (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor
      (X₁₀.tensor X₄)))))).comp (((((((Word.assoc X₅ (X₆.tensor X₇) (X₁.tensor X₉)).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.whiskerL
      X₅ (Word.assoc X₆ X₇ (X₁.tensor X₉))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor
      X₉))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor X₉)) (X₂.tensor (X₃.tensor (X₈.tensor
      (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor X₉) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ X₉ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))))))).comp ((((((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor X₁₀) X₄)))))))).comp (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor (X₈.tensor X₁₀)) X₄))))))).comp (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ ((Word.assocInv X₂ X₃ (X₈.tensor X₁₀)).whiskerR X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ ((Word.braid (X₂.tensor X₃) (X₈.tensor X₁₀)).whiskerR X₄))))))).comp ((((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ ((Word.assoc X₈ X₁₀ (X₂.tensor X₃)).whiskerR X₄)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ (X₁₀.tensor (X₂.tensor X₃)) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₁₀ (X₂.tensor X₃) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor
      X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.assocInv X₁ X₉ X₈).whiskerR (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid (X₁.tensor X₉) X₈).whiskerR (X₁₀.tensor (X₂.tensor
      (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))
abbrev xcLAZ_wd125 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.braid X₃ X₄).whiskerR (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀))))))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₄ X₃ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assocInv X₄ X₃ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.braid X₄ X₃).whiskerR
      (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor
      (X₈.tensor (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇
      (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ ((Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ ((wS₁Tgt X₃ X₄ (X₅.tensor
      (X₆.tensor X₇))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))).comp ((((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc X₅ (X₆.tensor X₇) (X₃.tensor X₄)).whiskerR
      (X₈.tensor (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₃.tensor X₄))).whiskerR (X₈.tensor (X₉.tensor
      X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₃.tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₃ X₄ (X₈.tensor (X₉.tensor X₁₀))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₈ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ ((Word.braid X₈ X₉).whiskerR X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈ X₁₀)))))))))).comp (((((((Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor
      X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assocInv X₆ X₇ X₃)).whiskerR (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assocInv X₅ (X₆.tensor X₇) X₃).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.braid (X₅.tensor (X₆.tensor X₇)) X₃).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor X₇) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
      (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor
      X₇) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL
      X₁ ((Word.assocInv X₂ X₃ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ ((Word.braid (X₂.tensor X₃)
      (X₅.tensor (X₆.tensor X₇))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((((((Word.whiskerL X₁ ((Word.assoc X₅ (X₆.tensor X₇) (X₂.tensor X₃)).whiskerR
      (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp (Word.whiskerL X₁ ((Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₂.tensor X₃))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀)))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₂.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc
      X₇ (X₂.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂
      X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (((((((((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂
      (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor (X₄.tensor
      X₉))) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))) (X₈.tensor X₁₀))))).comp
      (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉))))) (X₈.tensor X₁₀)))).comp (Word.whiskerL X₁ ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉))))).whiskerR (X₈.tensor X₁₀)))).comp (Word.whiskerL X₁ ((Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor X₄) X₉)))).whiskerR (X₈.tensor X₁₀)))).comp (Word.whiskerL X₁ ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor X₄)) X₉))).whiskerR (X₈.tensor X₁₀)))).comp (Word.whiskerL X₁ ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor
      (X₃.tensor X₄))) X₉)).whiskerR (X₈.tensor X₁₀)))).comp (Word.whiskerL X₁ ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))) X₉).whiskerR
      (X₈.tensor X₁₀)))).comp (Word.whiskerL X₁ ((Word.braid (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) X₉).whiskerR (X₈.tensor X₁₀)))).comp
      ((((((Word.whiskerL X₁ (Word.assoc X₉ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) (X₈.tensor X₁₀))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))) (X₈.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assoc
      X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc
      X₂ (X₃.tensor X₄) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂
      (Word.assoc X₃ X₄ (X₈.tensor X₁₀))))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₈.tensor X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
      (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₁₀ X₄)))))))))).comp (((((((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assocInv X₆ X₇
      (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₅ (X₆.tensor X₇) (X₂.tensor (X₃.tensor (X₈.tensor
      (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₉ (X₅.tensor (X₆.tensor X₇)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.assocInv
      X₁ (X₉.tensor (X₅.tensor (X₆.tensor X₇))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.assocInv X₁ X₉ (X₅.tensor (X₆.tensor X₇))).whiskerR
      (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.braid (X₁.tensor X₉) (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor
      (X₁₀.tensor X₄)))))).comp (((((((Word.assoc X₅ (X₆.tensor X₇) (X₁.tensor X₉)).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.whiskerL
      X₅ (Word.assoc X₆ X₇ (X₁.tensor X₉))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor
      X₉))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor X₉)) (X₂.tensor (X₃.tensor (X₈.tensor
      (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor X₉) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ X₉ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))))))).comp ((((((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor X₁₀) X₄)))))))).comp (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor (X₈.tensor X₁₀)) X₄))))))).comp (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ ((Word.assocInv X₂ X₃ (X₈.tensor X₁₀)).whiskerR X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ ((Word.braid (X₂.tensor X₃) (X₈.tensor X₁₀)).whiskerR X₄))))))).comp ((((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ ((Word.assoc X₈ X₁₀ (X₂.tensor X₃)).whiskerR X₄)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ (X₁₀.tensor (X₂.tensor X₃)) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₁₀ (X₂.tensor X₃) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor
      X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.assocInv X₁ X₉ X₈).whiskerR (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid (X₁.tensor X₉) X₈).whiskerR (X₁₀.tensor (X₂.tensor
      (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))))
abbrev xcLAZ_wd126 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.braid X₃ X₄).whiskerR (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀))))))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₄ X₃ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assocInv X₄ X₃ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.braid X₄ X₃).whiskerR
      (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor
      (X₈.tensor (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇
      (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ ((Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))))
abbrev xcLAZ_wd127 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor
      (X₉.tensor X₁₀)))))))
abbrev xcLAZ_wd128 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor
      (X₉.tensor X₁₀)))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor
      X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ ((Word.braid X₄ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ ((Word.assoc X₅ (X₆.tensor X₇) X₄).whiskerR (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.whiskerL X₃ ((Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)).whiskerR (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₃ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅
      (Word.assoc X₆ (X₇.tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ X₄ (X₈.tensor (X₉.tensor X₁₀))))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor
      (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.braid X₃ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL
      X₁ (Word.whiskerL X₂ ((Word.assoc X₅ (X₆.tensor X₇) X₃).whiskerR (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₃)).whiskerR (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor
      X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₈ X₉ X₁₀)))))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ ((Word.braid X₈ X₉).whiskerR
      X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc
      X₉ X₈ X₁₀)))))))))).comp (((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₃ (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ ((Word.whiskerL X₅ (Word.assocInv X₆ X₇ X₃)).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assocInv
      X₅ (X₆.tensor X₇) X₃).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.braid (X₅.tensor (X₆.tensor X₇))
      X₃).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor X₇) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (((((((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇)))
      (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ ((Word.assocInv X₂ X₃ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀)))))).comp (Word.whiskerL X₁ ((Word.braid (X₂.tensor X₃) (X₅.tensor (X₆.tensor X₇))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((((((Word.whiskerL
      X₁ ((Word.assoc X₅ (X₆.tensor X₇) (X₂.tensor X₃)).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp (Word.whiskerL X₁ ((Word.whiskerL X₅ (Word.assoc
      X₆ X₇ (X₂.tensor X₃))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₂.tensor X₃))) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (((((((((((((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor (X₄.tensor X₉))) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor
      (X₃.tensor (X₄.tensor X₉)))) (X₈.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉))))) (X₈.tensor
      X₁₀)))).comp (Word.whiskerL X₁ ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉))))).whiskerR (X₈.tensor X₁₀)))).comp
      (Word.whiskerL X₁ ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor X₄) X₉)))).whiskerR (X₈.tensor X₁₀)))).comp (Word.whiskerL
      X₁ ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor X₄)) X₉))).whiskerR (X₈.tensor X₁₀)))).comp (Word.whiskerL X₁ ((Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) X₉)).whiskerR (X₈.tensor X₁₀)))).comp (Word.whiskerL X₁ ((Word.assocInv X₅ (X₆.tensor (X₇.tensor
      (X₂.tensor (X₃.tensor X₄)))) X₉).whiskerR (X₈.tensor X₁₀)))).comp (Word.whiskerL X₁ ((Word.braid (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))))
      X₉).whiskerR (X₈.tensor X₁₀)))).comp ((((((Word.whiskerL X₁ (Word.assoc X₉ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) (X₈.tensor X₁₀))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))) (X₈.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀))))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₈.tensor X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₁₀ X₄)))))))))).comp (((((((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₅ (X₆.tensor X₇) (X₂.tensor (X₃.tensor
      (X₈.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₉ (X₅.tensor (X₆.tensor X₇)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp
      (Word.assocInv X₁ (X₉.tensor (X₅.tensor (X₆.tensor X₇))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.assocInv X₁ X₉ (X₅.tensor (X₆.tensor
      X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.braid (X₁.tensor X₉) (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor
      (X₈.tensor (X₁₀.tensor X₄)))))).comp (((((((Word.assoc X₅ (X₆.tensor X₇) (X₁.tensor X₉)).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp
      ((Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₁.tensor X₉))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp (Word.assoc X₅ (X₆.tensor (X₇.tensor
      (X₁.tensor X₉))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor X₉)) (X₂.tensor (X₃.tensor
      (X₈.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor X₉) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ X₉ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))))))).comp ((((((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor X₁₀) X₄)))))))).comp (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor (X₈.tensor X₁₀)) X₄))))))).comp (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ ((Word.assocInv X₂ X₃ (X₈.tensor X₁₀)).whiskerR X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ ((Word.braid (X₂.tensor X₃) (X₈.tensor X₁₀)).whiskerR X₄))))))).comp ((((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ ((Word.assoc X₈ X₁₀ (X₂.tensor X₃)).whiskerR X₄)))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ (X₁₀.tensor (X₂.tensor X₃)) X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₁₀ (X₂.tensor X₃) X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄))))))))))).comp (((((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor
      X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.assocInv X₁ X₉ X₈).whiskerR (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid (X₁.tensor X₉) X₈).whiskerR (X₁₀.tensor (X₂.tensor
      (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))

end TwoDualizableData
end Cattrace
