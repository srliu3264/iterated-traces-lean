import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_E2.Defs
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiKillTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiShuffles

/-! # `XiCoreL_E2` stations 1: the words (stations and contexts) of the hom-level derivation of `xcLE2_core`, as abbrevs. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u}

abbrev xcLE2_wd0 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := xcLE2_W0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀
abbrev xcLE2_wd1 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅
      (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor
      X₈))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ ((Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp ((((((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc
      X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor X₄)).whiskerR (X₉.tensor X₁₀)))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor
      X₈) (X₃.tensor X₄))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor
      X₄)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor
      X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇)
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ ((Word.braid X₂ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp
      (((((Word.whiskerL X₁ ((Word.assoc X₅ (X₆.tensor X₇) X₂).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ ((Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₂)).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂))
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid X₂ X₈).whiskerR (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ ((Word.assocInv X₃ X₄ X₉).whiskerR X₁₀))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ ((wS₁Tgt X₃ X₄ X₉).whiskerR X₁₀))))))).comp ((((((((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assoc X₉ (X₃.tensor X₄) X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₉ (Word.assoc X₃ X₄ X₁₀))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₃.tensor (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ ((Word.braid X₂ X₉).whiskerR (X₃.tensor (X₄.tensor X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₃.tensor (X₄.tensor X₁₀)))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor (X₂.tensor
      (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp
      ((Word.braid X₁ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp ((((((Word.assoc X₅ (X₆.tensor
      X₇) X₁).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)).whiskerR (X₈.tensor (X₉.tensor
      (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp
      (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ ((Word.braid X₃ X₁₀).whiskerR X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₁₀ X₃ X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ ((Word.braid X₂ X₁₀).whiskerR (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid X₁
      X₈).whiskerR (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor
      (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))
abbrev xcLE2_wd2 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅
      (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor
      X₈))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ ((Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp ((((((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc
      X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor X₄)).whiskerR (X₉.tensor X₁₀)))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor
      X₈) (X₃.tensor X₄))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor
      X₄)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor
      X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇)
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ ((Word.braid X₂ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp
      (((((Word.whiskerL X₁ ((Word.assoc X₅ (X₆.tensor X₇) X₂).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ ((Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₂)).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂))
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid X₂ X₈).whiskerR (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ ((Word.assocInv X₃ X₄ X₉).whiskerR X₁₀))))))))
abbrev xcLE2_wd3 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL
      X₂ (Word.assoc X₉ (X₃.tensor X₄) X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL
      X₂ (Word.whiskerL X₉ (Word.assoc X₃ X₄ X₁₀))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv
      X₂ X₉ (X₃.tensor (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ ((Word.braid X₂ X₉).whiskerR
      (X₃.tensor (X₄.tensor X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₃.tensor
      (X₄.tensor X₁₀)))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂
      (Word.whiskerL X₃ (Word.braid X₄ X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor
      (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv
      X₁ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp ((Word.braid X₁ (X₅.tensor (X₆.tensor X₇))).whiskerR
      (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp ((((((Word.assoc X₅ (X₆.tensor X₇) X₁).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor
      (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.assoc
      X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor
      (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor
      (X₁₀.tensor X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL
      X₂ (Word.assocInv X₃ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL
      X₂ ((Word.braid X₃ X₁₀).whiskerR X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL
      X₉ (Word.whiskerL X₂ (Word.assoc X₁₀ X₃ X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL
      X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL
      X₉ ((Word.braid X₂ X₁₀).whiskerR (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL
      X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor
      (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid X₁ X₈).whiskerR (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor
      X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))
abbrev xcLE2_wd4 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅
      (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor
      X₈))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ ((Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp ((((((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc
      X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor X₄)).whiskerR (X₉.tensor X₁₀)))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor
      X₈) (X₃.tensor X₄))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor
      X₄)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor
      X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇)
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ ((Word.braid X₂ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp
      (((((Word.whiskerL X₁ ((Word.assoc X₅ (X₆.tensor X₇) X₂).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ ((Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₂)).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂))
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid X₂ X₈).whiskerR (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ ((Word.braid X₄ X₉).whiskerR X₁₀))))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₉ X₄ X₁₀)))))))))).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assocInv X₃ X₉ (X₄.tensor X₁₀)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ ((Word.braid X₃ X₉).whiskerR (X₄.tensor X₁₀))))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assoc X₉ X₃ (X₄.tensor X₁₀)))))))))).comp ((((((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₃.tensor (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₈ (X₂.tensor X₉) (X₃.tensor (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assocInv X₇ (X₈.tensor (X₂.tensor X₉)) (X₃.tensor (X₄.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₈.tensor
      (X₂.tensor X₉))) (X₃.tensor (X₄.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉)))) (X₃.tensor (X₄.tensor
      X₁₀))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉))))) (X₃.tensor (X₄.tensor X₁₀))))).comp ((icSrc (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid X₂ X₉)))))) (Word.whiskerL X₃ (Word.braid X₄ X₁₀))).comp ((((((((((Word.assoc
      X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₂))))) (X₃.tensor (X₁₀.tensor X₄))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor
      (X₈.tensor (X₉.tensor X₂)))) (X₃.tensor (X₁₀.tensor X₄))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₉.tensor X₂)))
      (X₃.tensor (X₁₀.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₉.tensor X₂)) (X₃.tensor (X₁₀.tensor
      X₄))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₉.tensor X₂) (X₃.tensor (X₁₀.tensor X₄)))))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₃.tensor (X₁₀.tensor X₄))))))))).comp (((((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor
      X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₂.tensor
      (X₃.tensor (X₁₀.tensor X₄))))))).comp ((Word.braid X₁ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp
      ((((((Word.assoc X₅ (X₆.tensor X₇) X₁).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ X₇
      X₁)).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor
      (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ ((Word.braid X₃ X₁₀).whiskerR X₄))))))))).comp (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₁₀ X₃ X₄)))))))))).comp (((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ ((Word.braid X₂ X₁₀).whiskerR (X₃.tensor X₄))))))))).comp (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ ((Word.braid X₁ X₈).whiskerR (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))
abbrev xcLE2_wd5 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅
      (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor
      X₈))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ ((Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp ((((((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc
      X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor X₄)).whiskerR (X₉.tensor X₁₀)))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor
      X₈) (X₃.tensor X₄))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor
      X₄)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor
      X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇)
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ ((Word.braid X₂ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp
      (((((Word.whiskerL X₁ ((Word.assoc X₅ (X₆.tensor X₇) X₂).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ ((Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₂)).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂))
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid X₂ X₈).whiskerR (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ ((Word.braid X₄ X₉).whiskerR X₁₀))))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₉ X₄ X₁₀)))))))))).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assocInv X₃ X₉ (X₄.tensor X₁₀)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ ((Word.braid X₃ X₉).whiskerR (X₄.tensor X₁₀))))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assoc X₉ X₃ (X₄.tensor X₁₀)))))))))).comp ((((((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₃.tensor (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₈ (X₂.tensor X₉) (X₃.tensor (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assocInv X₇ (X₈.tensor (X₂.tensor X₉)) (X₃.tensor (X₄.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₈.tensor
      (X₂.tensor X₉))) (X₃.tensor (X₄.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉)))) (X₃.tensor (X₄.tensor
      X₁₀))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉))))) (X₃.tensor (X₄.tensor X₁₀))))
abbrev xcLE2_wd6 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (((((((((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₂))))) (X₃.tensor (X₁₀.tensor
      X₄))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₂)))) (X₃.tensor (X₁₀.tensor X₄))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₉.tensor X₂))) (X₃.tensor (X₁₀.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc
      X₇ (X₈.tensor (X₉.tensor X₂)) (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈
      (X₉.tensor X₂) (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc
      X₉ X₂ (X₃.tensor (X₁₀.tensor X₄))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor
      X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv
      X₁ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp ((Word.braid X₁ (X₅.tensor (X₆.tensor X₇))).whiskerR
      (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp ((((((Word.assoc X₅ (X₆.tensor X₇) X₁).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor
      (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.assoc
      X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor
      (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor
      (X₁₀.tensor X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL
      X₂ (Word.assocInv X₃ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL
      X₂ ((Word.braid X₃ X₁₀).whiskerR X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL
      X₉ (Word.whiskerL X₂ (Word.assoc X₁₀ X₃ X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL
      X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL
      X₉ ((Word.braid X₂ X₁₀).whiskerR (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL
      X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor
      (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid X₁ X₈).whiskerR (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor
      X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))
abbrev xcLE2_wd7 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅
      (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor
      X₈))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ ((Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp ((((((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc
      X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor X₄)).whiskerR (X₉.tensor X₁₀)))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor
      X₈) (X₃.tensor X₄))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor
      X₄)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor
      X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇)
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ ((Word.braid X₂ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp
      (((((Word.whiskerL X₁ ((Word.assoc X₅ (X₆.tensor X₇) X₂).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ ((Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₂)).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂))
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid X₂ X₈).whiskerR (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ ((Word.braid X₄ X₉).whiskerR X₁₀))))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₉ X₄ X₁₀)))))))))).comp (((((((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assocInv X₃ X₉ (X₄.tensor X₁₀)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ (X₃.tensor X₉) (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₁
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₈ (X₂.tensor (X₃.tensor X₉)) (X₄.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₈.tensor (X₂.tensor (X₃.tensor X₉))) (X₄.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₈.tensor (X₂.tensor (X₃.tensor X₉)))) (X₄.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor
      (X₃.tensor X₉))))) (X₄.tensor X₁₀)))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor (X₃.tensor X₉)))))) (X₄.tensor X₁₀)))).comp ((icSrc
      (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.braid X₃ X₉))))))) (Word.braid X₄ X₁₀)).comp
      ((((((((((((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor X₃)))))) (X₁₀.tensor X₄)).comp (Word.whiskerL X₁ (Word.assoc X₅
      (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor X₃))))) (X₁₀.tensor X₄)))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor
      (X₂.tensor (X₉.tensor X₃)))) (X₁₀.tensor X₄))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₂.tensor (X₉.tensor
      X₃))) (X₁₀.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₂.tensor (X₉.tensor X₃)) (X₁₀.tensor
      X₄))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₂ (X₉.tensor X₃) (X₁₀.tensor X₄)))))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assoc X₉ X₃ (X₁₀.tensor X₄))))))))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ ((Word.braid X₂ X₉).whiskerR (X₃.tensor (X₁₀.tensor X₄))))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₃.tensor (X₁₀.tensor X₄)))))))))).comp (((((Word.whiskerL X₁
      (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor
      X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₂.tensor
      (X₃.tensor (X₁₀.tensor X₄))))))).comp ((Word.braid X₁ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp
      ((((((Word.assoc X₅ (X₆.tensor X₇) X₁).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ X₇
      X₁)).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor
      (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ ((Word.braid X₃ X₁₀).whiskerR X₄))))))))).comp (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₁₀ X₃ X₄)))))))))).comp (((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ ((Word.braid X₂ X₁₀).whiskerR (X₃.tensor X₄))))))))).comp (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ ((Word.braid X₁ X₈).whiskerR (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))
abbrev xcLE2_wd8 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅
      (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor
      X₈))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ ((Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp ((((((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc
      X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor X₄)).whiskerR (X₉.tensor X₁₀)))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor
      X₈) (X₃.tensor X₄))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor
      X₄)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor
      X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇)
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ ((Word.braid X₂ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp
      (((((Word.whiskerL X₁ ((Word.assoc X₅ (X₆.tensor X₇) X₂).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ ((Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₂)).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂))
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid X₂ X₈).whiskerR (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ ((Word.braid X₄ X₉).whiskerR X₁₀))))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₉ X₄ X₁₀)))))))))).comp (((((((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assocInv X₃ X₉ (X₄.tensor X₁₀)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ (X₃.tensor X₉) (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₁
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₈ (X₂.tensor (X₃.tensor X₉)) (X₄.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₈.tensor (X₂.tensor (X₃.tensor X₉))) (X₄.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₈.tensor (X₂.tensor (X₃.tensor X₉)))) (X₄.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor
      (X₃.tensor X₉))))) (X₄.tensor X₁₀)))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor (X₃.tensor X₉)))))) (X₄.tensor X₁₀)))
abbrev xcLE2_wd9 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (((((((((((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor X₃))))))
      (X₁₀.tensor X₄)).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor X₃))))) (X₁₀.tensor X₄)))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor X₃)))) (X₁₀.tensor X₄))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ (X₈.tensor (X₂.tensor (X₉.tensor X₃))) (X₁₀.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
      (Word.assoc X₈ (X₂.tensor (X₉.tensor X₃)) (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₈ (Word.assoc X₂ (X₉.tensor X₃) (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL
      X₂ (Word.assoc X₉ X₃ (X₁₀.tensor X₄))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv
      X₂ X₉ (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ ((Word.braid X₂ X₉).whiskerR
      (X₃.tensor (X₁₀.tensor X₄))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₃.tensor
      (X₁₀.tensor X₄)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp
      (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor
      X₇)) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp ((Word.braid X₁ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor
      (X₃.tensor (X₁₀.tensor X₄))))))).comp ((((((Word.assoc X₅ (X₆.tensor X₇) X₁).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))).comp
      ((Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor (X₇.tensor
      X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor
      (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))))))).comp
      (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))))))).comp
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ ((Word.braid X₃ X₁₀).whiskerR
      X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc
      X₁₀ X₃ X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀
      (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ ((Word.braid X₂ X₁₀).whiskerR
      (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ X₂
      (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid X₁ X₈).whiskerR (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))
abbrev xcLE2_wd10 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅
      (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor
      X₈))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ ((Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp ((((((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc
      X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor X₄)).whiskerR (X₉.tensor X₁₀)))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor
      X₈) (X₃.tensor X₄))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor
      X₄)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor
      X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇)
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ ((Word.braid X₂ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp
      (((((Word.whiskerL X₁ ((Word.assoc X₅ (X₆.tensor X₇) X₂).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ ((Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₂)).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂))
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid X₂ X₈).whiskerR (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₉.tensor X₁₀))))))))).comp (((((((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₉ X₁₀ X₄)))))))).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assocInv X₃ X₉ (X₁₀.tensor X₄)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ ((Word.braid X₃ X₉).whiskerR (X₁₀.tensor X₄))))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assoc X₉ X₃ (X₁₀.tensor X₄)))))))))).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ ((Word.braid X₂ X₉).whiskerR (X₃.tensor (X₁₀.tensor X₄))))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₃.tensor (X₁₀.tensor X₄)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₅
      (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor
      X₄))))))).comp ((Word.braid X₁ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp ((((((Word.assoc
      X₅ (X₆.tensor X₇) X₁).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)).whiskerR (X₈.tensor
      (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor
      X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ ((Word.braid X₃ X₁₀).whiskerR X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₁₀ X₃ X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ ((Word.braid X₂ X₁₀).whiskerR (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid X₁
      X₈).whiskerR (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor
      (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))
abbrev xcLE2_wd11 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅
      (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor
      X₈))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ ((Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp ((((((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc
      X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor X₄)).whiskerR (X₉.tensor X₁₀)))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor
      X₈) (X₃.tensor X₄))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor
      X₄)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor
      X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇)
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ ((Word.braid X₂ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp
      (((((Word.whiskerL X₁ ((Word.assoc X₅ (X₆.tensor X₇) X₂).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ ((Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₂)).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂))
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))))).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid X₂ X₈).whiskerR (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))
abbrev xcLE2_wd12 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.assoc X₉ X₁₀ X₄)))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL
      X₂ (Word.assocInv X₃ X₉ (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL
      X₂ ((Word.braid X₃ X₉).whiskerR (X₁₀.tensor X₄))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL
      X₂ (Word.assoc X₉ X₃ (X₁₀.tensor X₄)))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv
      X₂ X₉ (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ ((Word.braid X₂ X₉).whiskerR
      (X₃.tensor (X₁₀.tensor X₄))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₃.tensor
      (X₁₀.tensor X₄)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp
      (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor
      X₇)) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp ((Word.braid X₁ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor
      (X₃.tensor (X₁₀.tensor X₄))))))).comp ((((((Word.assoc X₅ (X₆.tensor X₇) X₁).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))).comp
      ((Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor (X₇.tensor
      X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor
      (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))))))).comp
      (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))))))).comp
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ ((Word.braid X₃ X₁₀).whiskerR
      X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc
      X₁₀ X₃ X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀
      (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ ((Word.braid X₂ X₁₀).whiskerR
      (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ X₂
      (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid X₁ X₈).whiskerR (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))
abbrev xcLE2_wd13 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅
      (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor
      X₈))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ ((Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp ((((((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc
      X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor X₄)).whiskerR (X₉.tensor X₁₀)))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor
      X₈) (X₃.tensor X₄))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor
      X₄)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor
      X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇)
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ ((Word.braid X₂ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp
      (((((Word.whiskerL X₁ ((Word.assoc X₅ (X₆.tensor X₇) X₂).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ ((Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₂)).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂))
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid X₂ X₈).whiskerR (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₉ X₁₀ X₄)))))))))).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assocInv X₃ X₉ (X₁₀.tensor X₄)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ ((Word.braid X₃ X₉).whiskerR (X₁₀.tensor X₄))))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assoc X₉ X₃ (X₁₀.tensor X₄)))))))))).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ ((Word.braid X₂ X₉).whiskerR (X₃.tensor (X₁₀.tensor X₄))))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₃.tensor (X₁₀.tensor X₄)))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅
      (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor
      X₄)))))))).comp ((icSrc ((Word.braid X₁ (X₅.tensor (X₆.tensor X₇))).comp ((Word.assoc X₅ (X₆.tensor X₇) X₁).comp (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁))))
      (((Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))).comp (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ ((Word.braid
      X₃ X₁₀).whiskerR X₄))))).comp (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₁₀ X₃ X₄)))))).comp (((((Word.assoc X₅ (X₆.tensor (X₇.tensor
      X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor
      (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))))).comp
      (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ ((Word.braid X₂ X₁₀).whiskerR (X₃.tensor X₄))))))))).comp
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))))).comp
      (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid X₁ X₈).whiskerR (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))
abbrev xcLE2_wd14 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅
      (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor
      X₈))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ ((Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp ((((((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc
      X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor X₄)).whiskerR (X₉.tensor X₁₀)))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor
      X₈) (X₃.tensor X₄))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor
      X₄)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor
      X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇)
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ ((Word.braid X₂ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp
      (((((Word.whiskerL X₁ ((Word.assoc X₅ (X₆.tensor X₇) X₂).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ ((Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₂)).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂))
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid X₂ X₈).whiskerR (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₉ X₁₀ X₄)))))))))).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assocInv X₃ X₉ (X₁₀.tensor X₄)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ ((Word.braid X₃ X₉).whiskerR (X₁₀.tensor X₄))))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assoc X₉ X₃ (X₁₀.tensor X₄)))))))))).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ ((Word.braid X₂ X₉).whiskerR (X₃.tensor (X₁₀.tensor X₄))))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₃.tensor (X₁₀.tensor X₄)))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅
      (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor
      X₄)))))))
abbrev xcLE2_wd15 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((((Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor
      X₄)))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ ((Word.braid X₂ X₁₀).whiskerR (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv
      X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid X₁ X₈).whiskerR (X₉.tensor
      (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor
      (X₃.tensor X₄)))))))))
abbrev xcLE2_wd16 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅
      (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor
      X₈))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ ((Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp ((((((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc
      X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor X₄)).whiskerR (X₉.tensor X₁₀)))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor
      X₈) (X₃.tensor X₄))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor
      X₄)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor
      X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇)
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ ((Word.braid X₂ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp
      (((((Word.whiskerL X₁ ((Word.assoc X₅ (X₆.tensor X₇) X₂).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ ((Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₂)).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂))
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid X₂ X₈).whiskerR (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₉ X₁₀ X₄)))))))))).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assocInv X₃ X₉ (X₁₀.tensor X₄)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ ((Word.braid X₃ X₉).whiskerR (X₁₀.tensor X₄))))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assoc X₉ X₃ (X₁₀.tensor X₄)))))))))).comp ((((((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₈ (X₂.tensor X₉) (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assocInv X₇ (X₈.tensor (X₂.tensor X₉)) (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₈.tensor
      (X₂.tensor X₉))) (X₃.tensor (X₁₀.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉)))) (X₃.tensor (X₁₀.tensor
      X₄))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉))))) (X₃.tensor (X₁₀.tensor X₄))))).comp ((icSrc (Word.whiskerL X₁
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid X₂ X₉)))))) (((Word.assocInv X₃ X₁₀ X₄).comp ((Word.braid X₃ X₁₀).whiskerR
      X₄)).comp (Word.assoc X₁₀ X₃ X₄))).comp (((((((((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₂))))) (X₁₀.tensor (X₃.tensor X₄))).comp
      (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₂)))) (X₁₀.tensor (X₃.tensor X₄))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅
      (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₉.tensor X₂))) (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc
      X₇ (X₈.tensor (X₉.tensor X₂)) (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈
      (X₉.tensor X₂) (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc
      X₉ X₂ (X₁₀.tensor (X₃.tensor X₄))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor
      X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.assocInv
      X₁ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.braid X₁ (X₅.tensor (X₆.tensor X₇))).whiskerR
      (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp ((((((Word.assoc X₅ (X₆.tensor X₇) X₁).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor
      (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.assoc
      X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor
      (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor
      (X₃.tensor X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv
      X₂ X₁₀ (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ ((Word.braid
      X₂ X₁₀).whiskerR (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc
      X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor
      X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid X₁ X₈).whiskerR (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))
abbrev xcLE2_wd17 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅
      (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor
      X₈))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ ((Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp ((((((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc
      X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor X₄)).whiskerR (X₉.tensor X₁₀)))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor
      X₈) (X₃.tensor X₄))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor
      X₄)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor
      X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇)
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ ((Word.braid X₂ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp
      (((((Word.whiskerL X₁ ((Word.assoc X₅ (X₆.tensor X₇) X₂).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ ((Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₂)).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂))
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid X₂ X₈).whiskerR (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₉ X₁₀ X₄)))))))))).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assocInv X₃ X₉ (X₁₀.tensor X₄)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ ((Word.braid X₃ X₉).whiskerR (X₁₀.tensor X₄))))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assoc X₉ X₃ (X₁₀.tensor X₄)))))))))).comp ((((((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₈ (X₂.tensor X₉) (X₃.tensor (X₁₀.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assocInv X₇ (X₈.tensor (X₂.tensor X₉)) (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₈.tensor
      (X₂.tensor X₉))) (X₃.tensor (X₁₀.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉)))) (X₃.tensor (X₁₀.tensor
      X₄))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉))))) (X₃.tensor (X₁₀.tensor X₄))))
abbrev xcLE2_wd18 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((((((((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₂))))) (X₁₀.tensor (X₃.tensor
      X₄))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₂)))) (X₁₀.tensor (X₃.tensor X₄))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₉.tensor X₂))) (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc
      X₇ (X₈.tensor (X₉.tensor X₂)) (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈
      (X₉.tensor X₂) (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc
      X₉ X₂ (X₁₀.tensor (X₃.tensor X₄))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor
      X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.assocInv
      X₁ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.braid X₁ (X₅.tensor (X₆.tensor X₇))).whiskerR
      (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp ((((((Word.assoc X₅ (X₆.tensor X₇) X₁).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor
      (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.assoc
      X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor
      (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor
      (X₃.tensor X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv
      X₂ X₁₀ (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ ((Word.braid
      X₂ X₁₀).whiskerR (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc
      X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor
      X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid X₁ X₈).whiskerR (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))
abbrev xcLE2_wd19 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅
      (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor
      X₈))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ ((Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp ((((((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc
      X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor X₄)).whiskerR (X₉.tensor X₁₀)))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor
      X₈) (X₃.tensor X₄))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor
      X₄)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor
      X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇)
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ ((Word.braid X₂ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp
      (((((Word.whiskerL X₁ ((Word.assoc X₅ (X₆.tensor X₇) X₂).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ ((Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₂)).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂))
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid X₂ X₈).whiskerR (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₉ X₁₀ X₄)))))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₉ X₁₀ X₄)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assocInv X₃ (X₉.tensor X₁₀) X₄))))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ ((Word.braid X₃ (X₉.tensor X₁₀)).whiskerR X₄))))))).comp (((((((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ ((Word.assoc X₉ X₁₀ X₃).whiskerR X₄))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assoc X₉ (X₁₀.tensor X₃) X₄)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₉ (Word.assoc X₁₀ X₃ X₄))))))))).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ ((Word.braid X₂ X₉).whiskerR (X₁₀.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₁₀.tensor (X₃.tensor X₄)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₅
      (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor
      X₄))))))).comp ((Word.braid X₁ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp ((((((Word.assoc
      X₅ (X₆.tensor X₇) X₁).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)).whiskerR (X₈.tensor
      (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor
      X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ ((Word.braid X₂ X₁₀).whiskerR (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv
      X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid X₁ X₈).whiskerR (X₉.tensor
      (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor
      (X₃.tensor X₄)))))))))))
abbrev xcLE2_wd20 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅
      (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor
      X₈))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ ((Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp ((((((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc
      X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor X₄)).whiskerR (X₉.tensor X₁₀)))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor
      X₈) (X₃.tensor X₄))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor
      X₄)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor
      X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇)
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ ((Word.braid X₂ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp
      (((((Word.whiskerL X₁ ((Word.assoc X₅ (X₆.tensor X₇) X₂).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ ((Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₂)).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂))
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid X₂ X₈).whiskerR (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₉ X₁₀ X₄)))))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₉ X₁₀ X₄)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assocInv X₃ (X₉.tensor X₁₀) X₄))))))))
abbrev xcLE2_wd21 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL
      X₂ ((Word.assoc X₉ X₁₀ X₃).whiskerR X₄))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL
      X₂ (Word.assoc X₉ (X₁₀.tensor X₃) X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL
      X₂ (Word.whiskerL X₉ (Word.assoc X₁₀ X₃ X₄))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv
      X₂ X₉ (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ ((Word.braid X₂ X₉).whiskerR
      (X₁₀.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₁₀.tensor
      (X₃.tensor X₄)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp
      (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor
      X₇)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.braid X₁ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor
      (X₁₀.tensor (X₃.tensor X₄))))))).comp ((((((Word.assoc X₅ (X₆.tensor X₇) X₁).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp
      ((Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor (X₇.tensor
      X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor
      (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))))))).comp
      (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ ((Word.braid X₂ X₁₀).whiskerR (X₃.tensor X₄))))))))).comp
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ ((Word.braid X₁ X₈).whiskerR (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))
abbrev xcLE2_wd22 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅
      (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor
      X₈))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ ((Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp ((((((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc
      X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor X₄)).whiskerR (X₉.tensor X₁₀)))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor
      X₈) (X₃.tensor X₄))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor
      X₄)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor
      X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇)
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ ((Word.braid X₂ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp
      (((((Word.whiskerL X₁ ((Word.assoc X₅ (X₆.tensor X₇) X₂).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ ((Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₂)).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂))
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid X₂ X₈).whiskerR (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₉.tensor X₁₀))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.braid (X₃.tensor X₄) (X₉.tensor X₁₀)))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assoc X₉ X₁₀ (X₃.tensor X₄)))))))).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ ((Word.braid X₂ X₉).whiskerR (X₁₀.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₁₀.tensor (X₃.tensor X₄)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆
      X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor (X₂.tensor
      (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp
      ((Word.braid X₁ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp ((((((Word.assoc X₅ (X₆.tensor
      X₇) X₁).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)).whiskerR (X₈.tensor (X₉.tensor
      (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp
      (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ ((Word.braid X₂ X₁₀).whiskerR (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv
      X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid X₁ X₈).whiskerR (X₉.tensor
      (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor
      (X₃.tensor X₄)))))))))))
abbrev xcLE2_wd23 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅
      (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor
      X₈))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ ((Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp ((((((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc
      X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor X₄)).whiskerR (X₉.tensor X₁₀)))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor
      X₈) (X₃.tensor X₄))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor
      X₄)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor
      X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇)
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ ((Word.braid X₂ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp
      (((((Word.whiskerL X₁ ((Word.assoc X₅ (X₆.tensor X₇) X₂).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ ((Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₂)).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂))
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid X₂ X₈).whiskerR (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₉.tensor X₁₀))))))))
abbrev xcLE2_wd24 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL
      X₂ (Word.assoc X₉ X₁₀ (X₃.tensor X₄)))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv
      X₂ X₉ (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ ((Word.braid X₂ X₉).whiskerR
      (X₁₀.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₁₀.tensor
      (X₃.tensor X₄)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp
      (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor
      X₇)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.braid X₁ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor
      (X₁₀.tensor (X₃.tensor X₄))))))).comp ((((((Word.assoc X₅ (X₆.tensor X₇) X₁).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp
      ((Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor (X₇.tensor
      X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor
      (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))))))).comp
      (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ ((Word.braid X₂ X₁₀).whiskerR (X₃.tensor X₄))))))))).comp
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ ((Word.braid X₁ X₈).whiskerR (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))
abbrev xcLE2_wd25 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅
      (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor
      X₈))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ ((Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp ((((((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc
      X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor X₄)).whiskerR (X₉.tensor X₁₀)))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor
      X₈) (X₃.tensor X₄))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor
      X₄)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor
      X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇)
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ ((Word.braid X₂ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp
      (((((Word.whiskerL X₁ ((Word.assoc X₅ (X₆.tensor X₇) X₂).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ ((Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₂)).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂))
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))))).comp
      (((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor X₈) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor X₈)) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor
      (X₂.tensor X₈))) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor X₈)))) (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀)))))).comp ((icSrc (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₂ X₈))))) (((Word.assocInv X₃ X₄ (X₉.tensor
      X₁₀)).comp (Word.braid (X₃.tensor X₄) (X₉.tensor X₁₀))).comp (Word.assoc X₉ X₁₀ (X₃.tensor X₄)))).comp (((((((((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor
      (X₈.tensor X₂)))) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor X₂))) (X₉.tensor (X₁₀.tensor
      (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor X₂)) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor X₂) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₈ ((Word.braid X₂ X₉).whiskerR (X₁₀.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₁₀.tensor (X₃.tensor X₄)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor
      (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor
      X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.braid X₁ (X₅.tensor
      (X₆.tensor X₇))).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp ((((((Word.assoc X₅ (X₆.tensor X₇) X₁).whiskerR (X₈.tensor
      (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor
      (X₃.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₈ (Word.whiskerL X₉ ((Word.braid X₂ X₁₀).whiskerR (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor
      (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid X₁ X₈).whiskerR (X₉.tensor (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor
      X₄)))))))))))
abbrev xcLE2_wd26 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅
      (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor
      X₈))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ ((Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp ((((((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc
      X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor X₄)).whiskerR (X₉.tensor X₁₀)))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor
      X₈) (X₃.tensor X₄))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor
      X₄)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor
      X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇)
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ ((Word.braid X₂ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp
      (((((Word.whiskerL X₁ ((Word.assoc X₅ (X₆.tensor X₇) X₂).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ ((Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₂)).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂))
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))))).comp (((((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor X₈) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₂.tensor X₈)) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor X₈)))
      (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor X₈)))) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))
abbrev xcLE2_wd27 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((((((((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor X₂)))) (X₉.tensor (X₁₀.tensor (X₃.tensor
      X₄)))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor X₂))) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor X₂)) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc
      X₇ (X₈.tensor X₂) (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈
      X₂ (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv
      X₂ X₉ (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ ((Word.braid X₂ X₉).whiskerR
      (X₁₀.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₁₀.tensor
      (X₃.tensor X₄)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp
      (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor
      X₇)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.braid X₁ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor
      (X₁₀.tensor (X₃.tensor X₄))))))).comp ((((((Word.assoc X₅ (X₆.tensor X₇) X₁).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp
      ((Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor (X₇.tensor
      X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor
      (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))))))).comp
      (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ ((Word.braid X₂ X₁₀).whiskerR (X₃.tensor X₄))))))))).comp
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ ((Word.braid X₁ X₈).whiskerR (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))
abbrev xcLE2_wd28 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := xcLE2_Wend X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀
abbrev xcLE2_wd29 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor X₈) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor (X₇.tensor
      X₈)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈))) (X₉.tensor
      X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ ((Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.braid
      (X₃.tensor X₄) (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp ((((((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc X₅ (X₆.tensor
      (X₇.tensor X₈)) (X₃.tensor X₄)).whiskerR (X₉.tensor X₁₀)))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₈) (X₃.tensor
      X₄))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor X₄)))).whiskerR
      (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₃.tensor
      (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp
      (Word.assocInv X₁ (X₂.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))
abbrev xcLE2_wd30 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((((((((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor X₂))) (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor
      X₄))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc
      X₇ X₂ (X₈.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv
      X₂ X₈ (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid X₂ X₈).whiskerR
      (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₉.tensor (X₁₀.tensor
      (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₁₀.tensor
      (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ ((Word.braid X₂ X₉).whiskerR (X₁₀.tensor
      (X₃.tensor X₄))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₁₀.tensor (X₃.tensor
      X₄)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL
      X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor
      (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.braid X₁ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor
      (X₃.tensor X₄))))))).comp ((((((Word.assoc X₅ (X₆.tensor X₇) X₁).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₁)).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor
      (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor
      X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))))))).comp (((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ ((Word.braid X₂ X₁₀).whiskerR (X₃.tensor X₄))))))))).comp (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ ((Word.braid X₁ X₈).whiskerR (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))
abbrev xcLE2_wd31 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅
      (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor
      X₈))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ ((Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp ((((((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc
      X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor X₄)).whiskerR (X₉.tensor X₁₀)))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor
      X₈) (X₃.tensor X₄))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor
      X₄)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor
      X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇)
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ ((Word.braid X₂ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp
      (((((Word.whiskerL X₁ ((Word.assoc X₅ (X₆.tensor X₇) X₂).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ ((Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₂)).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂))
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid X₂ X₈).whiskerR (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ ((Word.braid X₄ X₉).whiskerR X₁₀))))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₉ X₄ X₁₀)))))))))).comp (((((((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assocInv X₃ X₉ (X₄.tensor X₁₀)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ (X₃.tensor X₉) (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₁
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₈ (X₂.tensor (X₃.tensor X₉)) (X₄.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₈.tensor (X₂.tensor (X₃.tensor X₉))) (X₄.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₈.tensor (X₂.tensor (X₃.tensor X₉)))) (X₄.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor
      (X₃.tensor X₉))))) (X₄.tensor X₁₀)))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor (X₃.tensor X₉)))))) (X₄.tensor X₁₀)))).comp
      ((icTgt (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.braid X₃ X₉))))))) (Word.braid X₄
      X₁₀)).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor X₃)))))) (X₁₀.tensor X₄)).comp ((Word.whiskerL X₁ (Word.assoc
      X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor X₃))))) (X₁₀.tensor X₄))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor
      (X₂.tensor (X₉.tensor X₃)))) (X₁₀.tensor X₄)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₂.tensor (X₉.tensor
      X₃))) (X₁₀.tensor X₄))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₂.tensor (X₉.tensor X₃)) (X₁₀.tensor
      X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₂ (X₉.tensor X₃) (X₁₀.tensor X₄))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assoc X₉ X₃ (X₁₀.tensor X₄)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₃.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₈ (X₂.tensor X₉) (X₃.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₈.tensor (X₂.tensor X₉)) (X₃.tensor (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₈.tensor (X₂.tensor X₉))) (X₃.tensor (X₁₀.tensor X₄))))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor
      X₉)))) (X₃.tensor (X₁₀.tensor X₄)))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉))))) (X₃.tensor (X₁₀.tensor X₄))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid X₂ X₉)))))).whiskerR (X₃.tensor (X₁₀.tensor X₄))).comp
      ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₂))))) (X₃.tensor (X₁₀.tensor X₄))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor
      (X₇.tensor (X₈.tensor (X₉.tensor X₂)))) (X₃.tensor (X₁₀.tensor X₄)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₉.tensor
      X₂))) (X₃.tensor (X₁₀.tensor X₄))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₉.tensor X₂)) (X₃.tensor (X₁₀.tensor
      X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₉.tensor X₂) (X₃.tensor (X₁₀.tensor X₄))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₃.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor
      X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor
      (X₁₀.tensor X₄)))))))))))))))))))))))))))))).comp ((icSrc ((Word.braid X₁ (X₅.tensor (X₆.tensor X₇))).comp ((Word.assoc X₅ (X₆.tensor X₇) X₁).comp (Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₁)))) (((Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))).comp (Word.whiskerL X₈ (Word.whiskerL X₉
      (Word.whiskerL X₂ ((Word.braid X₃ X₁₀).whiskerR X₄))))).comp (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₁₀ X₃ X₄)))))).comp ((Word.assoc
      X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor
      (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor
      (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂
      X₁₀ (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.assocInv X₉ (X₂.tensor X₁₀)
      (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₈ (X₉.tensor (X₂.tensor X₁₀)) (X₃.tensor
      X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₈.tensor (X₉.tensor (X₂.tensor X₁₀))) (X₃.tensor X₄))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀)))) (X₃.tensor X₄)))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor
      (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀))))) (X₃.tensor X₄))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor
      X₁₀)))))) (X₃.tensor X₄)).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.braid X₂
      X₁₀))))))).whiskerR (X₃.tensor X₄)).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂)))))) (X₃.tensor X₄)).comp
      ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂))))) (X₃.tensor X₄))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂)))) (X₃.tensor X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc
      X₁ (X₈.tensor (X₉.tensor (X₁₀.tensor X₂))) (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₈
      (X₉.tensor (X₁₀.tensor X₂)) (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.assoc
      X₉ (X₁₀.tensor X₂) (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉
      (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor
      (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp
      ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor X₈)) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor
      (X₁.tensor X₈))) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₁ X₈)))).whiskerR
      (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor X₁))) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor
      X₄))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor X₁)) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ (X₈.tensor X₁) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc
      X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))))))))))))))))))))))))))
abbrev xcLE2_wd32 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅
      (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor
      X₈))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ ((Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp ((((((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc
      X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor X₄)).whiskerR (X₉.tensor X₁₀)))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor
      X₈) (X₃.tensor X₄))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor
      X₄)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor
      X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇)
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ ((Word.braid X₂ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp
      (((((Word.whiskerL X₁ ((Word.assoc X₅ (X₆.tensor X₇) X₂).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ ((Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₂)).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂))
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid X₂ X₈).whiskerR (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ ((Word.braid X₄ X₉).whiskerR X₁₀))))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₉ X₄ X₁₀)))))))))).comp (((((((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assocInv X₃ X₉ (X₄.tensor X₁₀)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ (X₃.tensor X₉) (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₁
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₈ (X₂.tensor (X₃.tensor X₉)) (X₄.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₈.tensor (X₂.tensor (X₃.tensor X₉))) (X₄.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₈.tensor (X₂.tensor (X₃.tensor X₉)))) (X₄.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor
      (X₃.tensor X₉))))) (X₄.tensor X₁₀)))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor (X₃.tensor X₉)))))) (X₄.tensor X₁₀)))).comp ((icTgt
      (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.braid X₃ X₉))))))) (Word.braid X₄ X₁₀)).comp
      ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor X₃)))))) (X₁₀.tensor X₄)).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor
      (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor X₃))))) (X₁₀.tensor X₄))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₂.tensor
      (X₉.tensor X₃)))) (X₁₀.tensor X₄)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₂.tensor (X₉.tensor X₃))) (X₁₀.tensor
      X₄))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₂.tensor (X₉.tensor X₃)) (X₁₀.tensor X₄)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₂ (X₉.tensor X₃) (X₁₀.tensor X₄))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assoc X₉ X₃ (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₃.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₈ (X₂.tensor X₉) (X₃.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₈.tensor (X₂.tensor X₉)) (X₃.tensor (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₈.tensor (X₂.tensor X₉))) (X₃.tensor (X₁₀.tensor X₄))))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor
      X₉)))) (X₃.tensor (X₁₀.tensor X₄)))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉))))) (X₃.tensor (X₁₀.tensor X₄))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid X₂ X₉)))))).whiskerR (X₃.tensor (X₁₀.tensor X₄))).comp
      ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₂))))) (X₃.tensor (X₁₀.tensor X₄))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor
      (X₇.tensor (X₈.tensor (X₉.tensor X₂)))) (X₃.tensor (X₁₀.tensor X₄)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₉.tensor
      X₂))) (X₃.tensor (X₁₀.tensor X₄))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₉.tensor X₂)) (X₃.tensor (X₁₀.tensor
      X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₉.tensor X₂) (X₃.tensor (X₁₀.tensor X₄))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₃.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor
      X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor
      (X₁₀.tensor X₄)))))))))))))))))))))))))))))
abbrev xcLE2_wd33 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor
      X₄)))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₈ (Word.assocInv X₉ (X₂.tensor X₁₀) (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
      (Word.assocInv X₈ (X₉.tensor (X₂.tensor X₁₀)) (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₈.tensor
      (X₉.tensor (X₂.tensor X₁₀))) (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀))))
      (X₃.tensor X₄)))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀))))) (X₃.tensor X₄))).comp ((Word.assocInv
      X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀)))))) (X₃.tensor X₄)).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
      (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.braid X₂ X₁₀))))))).whiskerR (X₃.tensor X₄)).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor
      (X₈.tensor (X₉.tensor (X₁₀.tensor X₂)))))) (X₃.tensor X₄)).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor
      X₂))))) (X₃.tensor X₄))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂)))) (X₃.tensor X₄)))).comp
      ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ (X₈.tensor (X₉.tensor (X₁₀.tensor X₂))) (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₈ (X₉.tensor (X₁₀.tensor X₂)) (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.assoc X₉ (X₁₀.tensor X₂) (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv
      X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor X₈) (X₉.tensor (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor X₈)) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp
      ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor X₈))) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.braid X₁ X₈)))).whiskerR (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor
      X₁))) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor X₁)) (X₉.tensor (X₁₀.tensor (X₂.tensor
      (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor X₁) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))))))))))))))))))))))))
abbrev xcLE2_wd34 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅
      (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor
      X₈))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ ((Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp ((((((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc
      X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor X₄)).whiskerR (X₉.tensor X₁₀)))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor
      X₈) (X₃.tensor X₄))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor
      X₄)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor
      X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇)
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ ((Word.braid X₂ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp
      (((((Word.whiskerL X₁ ((Word.assoc X₅ (X₆.tensor X₇) X₂).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ ((Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₂)).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂))
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid X₂ X₈).whiskerR (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ ((Word.braid X₄ X₉).whiskerR X₁₀))))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₉ X₄ X₁₀)))))))))).comp (((((((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assocInv X₃ X₉ (X₄.tensor X₁₀)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ (X₃.tensor X₉) (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₁
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₈ (X₂.tensor (X₃.tensor X₉)) (X₄.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₈.tensor (X₂.tensor (X₃.tensor X₉))) (X₄.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₈.tensor (X₂.tensor (X₃.tensor X₉)))) (X₄.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor
      (X₃.tensor X₉))))) (X₄.tensor X₁₀)))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor (X₃.tensor X₉)))))) (X₄.tensor X₁₀)))).comp ((icSrc
      (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.braid X₃ X₉))))))) (Word.braid X₄ X₁₀)).comp
      (((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor X₃)))))) (X₁₀.tensor X₄)).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor
      (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor X₃))))) (X₁₀.tensor X₄))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₂.tensor
      (X₉.tensor X₃)))) (X₁₀.tensor X₄)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₂.tensor (X₉.tensor X₃))) (X₁₀.tensor
      X₄))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₂.tensor (X₉.tensor X₃)) (X₁₀.tensor X₄)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₂ (X₉.tensor X₃) (X₁₀.tensor X₄))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assoc X₉ X₃ (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₃.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₈ (X₂.tensor X₉) (X₃.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₈.tensor (X₂.tensor X₉)) (X₃.tensor (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₈.tensor (X₂.tensor X₉))) (X₃.tensor (X₁₀.tensor X₄))))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor
      X₉)))) (X₃.tensor (X₁₀.tensor X₄)))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉))))) (X₃.tensor (X₁₀.tensor X₄))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid X₂ X₉)))))).whiskerR (X₃.tensor (X₁₀.tensor X₄))).comp
      ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₂))))) (X₃.tensor (X₁₀.tensor X₄))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor
      (X₇.tensor (X₈.tensor (X₉.tensor X₂)))) (X₃.tensor (X₁₀.tensor X₄)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₉.tensor
      X₂))) (X₃.tensor (X₁₀.tensor X₄))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₉.tensor X₂)) (X₃.tensor (X₁₀.tensor
      X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₉.tensor X₂) (X₃.tensor (X₁₀.tensor X₄))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₃.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor
      X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor
      (X₁₀.tensor X₄)))))))))))))))))))))))))))).comp ((icSrc ((Word.braid X₁ (X₅.tensor (X₆.tensor X₇))).comp ((Word.assoc X₅ (X₆.tensor X₇) X₁).comp (Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₁)))) (((Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))).comp (Word.whiskerL X₈ (Word.whiskerL X₉
      (Word.whiskerL X₂ ((Word.braid X₃ X₁₀).whiskerR X₄))))).comp (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₁₀ X₃ X₄)))))).comp ((Word.assoc
      X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor
      (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor
      (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂
      X₁₀ (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.assocInv X₉ (X₂.tensor X₁₀)
      (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₈ (X₉.tensor (X₂.tensor X₁₀)) (X₃.tensor
      X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₈.tensor (X₉.tensor (X₂.tensor X₁₀))) (X₃.tensor X₄))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀)))) (X₃.tensor X₄)))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor
      (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀))))) (X₃.tensor X₄))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor
      X₁₀)))))) (X₃.tensor X₄)).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.braid X₂
      X₁₀))))))).whiskerR (X₃.tensor X₄)).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂)))))) (X₃.tensor X₄)).comp
      ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂))))) (X₃.tensor X₄))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂)))) (X₃.tensor X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc
      X₁ (X₈.tensor (X₉.tensor (X₁₀.tensor X₂))) (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₈
      (X₉.tensor (X₁₀.tensor X₂)) (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.assoc
      X₉ (X₁₀.tensor X₂) (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉
      (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor
      (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp
      ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor X₈)) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor
      (X₁.tensor X₈))) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₁ X₈)))).whiskerR
      (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor X₁))) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor
      X₄))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor X₁)) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ (X₈.tensor X₁) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc
      X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))))))))))))))))))))))))))))
abbrev xcLE2_wd35 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor X₃)))))) (X₁₀.tensor
      X₄)).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor X₃))))) (X₁₀.tensor X₄))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor X₃)))) (X₁₀.tensor X₄)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc
      X₇ (X₈.tensor (X₂.tensor (X₉.tensor X₃))) (X₁₀.tensor X₄))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈
      (X₂.tensor (X₉.tensor X₃)) (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc
      X₂ (X₉.tensor X₃) (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂
      (Word.assoc X₉ X₃ (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂
      X₉ (X₃.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₈ (X₂.tensor X₉) (X₃.tensor
      (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₈.tensor (X₂.tensor X₉)) (X₃.tensor (X₁₀.tensor X₄)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₈.tensor (X₂.tensor X₉))) (X₃.tensor (X₁₀.tensor X₄))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉)))) (X₃.tensor (X₁₀.tensor X₄)))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor
      X₉))))) (X₃.tensor (X₁₀.tensor X₄))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid X₂ X₉)))))).whiskerR
      (X₃.tensor (X₁₀.tensor X₄))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₂))))) (X₃.tensor (X₁₀.tensor X₄))).comp ((Word.whiskerL
      X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₂)))) (X₃.tensor (X₁₀.tensor X₄)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆
      (X₇.tensor (X₈.tensor (X₉.tensor X₂))) (X₃.tensor (X₁₀.tensor X₄))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor
      (X₉.tensor X₂)) (X₃.tensor (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₉.tensor X₂)
      (X₃.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₃.tensor
      (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp
      ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor
      X₇)) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))))))))))))))))))))))).comp ((icSrc ((Word.braid X₁ (X₅.tensor (X₆.tensor X₇))).comp
      ((Word.assoc X₅ (X₆.tensor X₇) X₁).comp (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)))) (((Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv
      X₃ X₁₀ X₄)))).comp (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ ((Word.braid X₃ X₁₀).whiskerR X₄))))).comp (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL
      X₂ (Word.assoc X₁₀ X₃ X₄)))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₈ (Word.assocInv X₉ (X₂.tensor X₁₀) (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₈
      (X₉.tensor (X₂.tensor X₁₀)) (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₈.tensor (X₉.tensor (X₂.tensor
      X₁₀))) (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀)))) (X₃.tensor X₄)))).comp
      ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀))))) (X₃.tensor X₄))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor
      (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀)))))) (X₃.tensor X₄)).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₈ (Word.whiskerL X₉ (Word.braid X₂ X₁₀))))))).whiskerR (X₃.tensor X₄)).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor
      X₂)))))) (X₃.tensor X₄)).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂))))) (X₃.tensor X₄))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂)))) (X₃.tensor X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assoc X₁ (X₈.tensor (X₉.tensor (X₁₀.tensor X₂))) (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
      (Word.assoc X₈ (X₉.tensor (X₁₀.tensor X₂)) (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₈ (Word.assoc X₉ (X₁₀.tensor X₂) (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL
      X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor
      (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp
      ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor X₈)) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor
      (X₁.tensor X₈))) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₁ X₈)))).whiskerR
      (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor X₁))) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor
      X₄))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor X₁)) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ (X₈.tensor X₁) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc
      X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))))))))))))))))))))))))))
abbrev xcLE2_wd36 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅
      (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor
      X₈))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ ((Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp ((((((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc
      X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor X₄)).whiskerR (X₉.tensor X₁₀)))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor
      X₈) (X₃.tensor X₄))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor
      X₄)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor
      X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇)
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ ((Word.braid X₂ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp
      (((((Word.whiskerL X₁ ((Word.assoc X₅ (X₆.tensor X₇) X₂).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ ((Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₂)).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂))
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid X₂ X₈).whiskerR (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₉.tensor X₁₀))))))))).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₉ X₁₀ X₄)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assocInv X₃ X₉ (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ (X₃.tensor X₉) (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₈ (X₂.tensor (X₃.tensor X₉)) (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₈.tensor (X₂.tensor (X₃.tensor X₉))) (X₁₀.tensor X₄))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₈.tensor (X₂.tensor (X₃.tensor X₉)))) (X₁₀.tensor X₄)))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor
      (X₃.tensor X₉))))) (X₁₀.tensor X₄))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor (X₃.tensor X₉)))))) (X₁₀.tensor X₄)).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.braid X₃ X₉))))))).whiskerR (X₁₀.tensor
      X₄)).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor X₃)))))) (X₁₀.tensor X₄)).comp ((Word.whiskerL X₁ (Word.assoc
      X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor X₃))))) (X₁₀.tensor X₄))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor
      (X₂.tensor (X₉.tensor X₃)))) (X₁₀.tensor X₄)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₂.tensor (X₉.tensor
      X₃))) (X₁₀.tensor X₄))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₂.tensor (X₉.tensor X₃)) (X₁₀.tensor
      X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₂ (X₉.tensor X₃) (X₁₀.tensor X₄))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assoc X₉ X₃ (X₁₀.tensor X₄)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₃.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₈ (X₂.tensor X₉) (X₃.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₈.tensor (X₂.tensor X₉)) (X₃.tensor (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₈.tensor (X₂.tensor X₉))) (X₃.tensor (X₁₀.tensor X₄))))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor
      X₉)))) (X₃.tensor (X₁₀.tensor X₄)))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉))))) (X₃.tensor (X₁₀.tensor X₄))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid X₂ X₉)))))).whiskerR (X₃.tensor (X₁₀.tensor X₄))).comp
      ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₂))))) (X₃.tensor (X₁₀.tensor X₄))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor
      (X₇.tensor (X₈.tensor (X₉.tensor X₂)))) (X₃.tensor (X₁₀.tensor X₄)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₉.tensor
      X₂))) (X₃.tensor (X₁₀.tensor X₄))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₉.tensor X₂)) (X₃.tensor (X₁₀.tensor
      X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₉.tensor X₂) (X₃.tensor (X₁₀.tensor X₄))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₃.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor
      X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor
      (X₁₀.tensor X₄))))))))))))))))))))))))))))))))))))).comp ((icSrc ((Word.braid X₁ (X₅.tensor (X₆.tensor X₇))).comp ((Word.assoc X₅ (X₆.tensor X₇) X₁).comp
      (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)))) (((Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))).comp (Word.whiskerL X₈ (Word.whiskerL
      X₉ (Word.whiskerL X₂ ((Word.braid X₃ X₁₀).whiskerR X₄))))).comp (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₁₀ X₃ X₄)))))).comp ((Word.assoc
      X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor
      (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor
      (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂
      X₁₀ (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.assocInv X₉ (X₂.tensor X₁₀)
      (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₈ (X₉.tensor (X₂.tensor X₁₀)) (X₃.tensor
      X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₈.tensor (X₉.tensor (X₂.tensor X₁₀))) (X₃.tensor X₄))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀)))) (X₃.tensor X₄)))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor
      (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀))))) (X₃.tensor X₄))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor
      X₁₀)))))) (X₃.tensor X₄)).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.braid X₂
      X₁₀))))))).whiskerR (X₃.tensor X₄)).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂)))))) (X₃.tensor X₄)).comp
      ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂))))) (X₃.tensor X₄))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂)))) (X₃.tensor X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc
      X₁ (X₈.tensor (X₉.tensor (X₁₀.tensor X₂))) (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₈
      (X₉.tensor (X₁₀.tensor X₂)) (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.assoc
      X₉ (X₁₀.tensor X₂) (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉
      (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor
      (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp
      ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor X₈)) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor
      (X₁.tensor X₈))) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₁ X₈)))).whiskerR
      (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor X₁))) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor
      X₄))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor X₁)) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ (X₈.tensor X₁) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc
      X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))))))))))))))))))))))))))))
abbrev xcLE2_wd37 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.assoc X₉ X₁₀ X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL
      X₂ (Word.assocInv X₃ X₉ (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv
      X₂ (X₃.tensor X₉) (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₈ (X₂.tensor (X₃.tensor
      X₉)) (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₈.tensor (X₂.tensor (X₃.tensor X₉))) (X₁₀.tensor
      X₄))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₈.tensor (X₂.tensor (X₃.tensor X₉)))) (X₁₀.tensor X₄)))).comp ((Word.whiskerL
      X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor (X₃.tensor X₉))))) (X₁₀.tensor X₄))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor
      (X₈.tensor (X₂.tensor (X₃.tensor X₉)))))) (X₁₀.tensor X₄)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈
      (Word.whiskerL X₂ (Word.braid X₃ X₉))))))).whiskerR (X₁₀.tensor X₄)).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor
      X₃)))))) (X₁₀.tensor X₄)).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor X₃))))) (X₁₀.tensor X₄))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor X₃)))) (X₁₀.tensor X₄)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ (X₈.tensor (X₂.tensor (X₉.tensor X₃))) (X₁₀.tensor X₄))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
      (Word.assoc X₈ (X₂.tensor (X₉.tensor X₃)) (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₈ (Word.assoc X₂ (X₉.tensor X₃) (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL
      X₂ (Word.assoc X₉ X₃ (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv
      X₂ X₉ (X₃.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₈ (X₂.tensor X₉) (X₃.tensor
      (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₈.tensor (X₂.tensor X₉)) (X₃.tensor (X₁₀.tensor X₄)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₈.tensor (X₂.tensor X₉))) (X₃.tensor (X₁₀.tensor X₄))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉)))) (X₃.tensor (X₁₀.tensor X₄)))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor
      X₉))))) (X₃.tensor (X₁₀.tensor X₄))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid X₂ X₉)))))).whiskerR
      (X₃.tensor (X₁₀.tensor X₄))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₂))))) (X₃.tensor (X₁₀.tensor X₄))).comp ((Word.whiskerL
      X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₂)))) (X₃.tensor (X₁₀.tensor X₄)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆
      (X₇.tensor (X₈.tensor (X₉.tensor X₂))) (X₃.tensor (X₁₀.tensor X₄))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor
      (X₉.tensor X₂)) (X₃.tensor (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₉.tensor X₂)
      (X₃.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₃.tensor
      (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp
      ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor
      X₇)) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄))))))))))))))))))))))))))))))))))))).comp ((icSrc ((Word.braid X₁ (X₅.tensor (X₆.tensor X₇))).comp
      ((Word.assoc X₅ (X₆.tensor X₇) X₁).comp (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)))) (((Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv
      X₃ X₁₀ X₄)))).comp (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ ((Word.braid X₃ X₁₀).whiskerR X₄))))).comp (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL
      X₂ (Word.assoc X₁₀ X₃ X₄)))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₈ (Word.assocInv X₉ (X₂.tensor X₁₀) (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₈
      (X₉.tensor (X₂.tensor X₁₀)) (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₈.tensor (X₉.tensor (X₂.tensor
      X₁₀))) (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀)))) (X₃.tensor X₄)))).comp
      ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀))))) (X₃.tensor X₄))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor
      (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀)))))) (X₃.tensor X₄)).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₈ (Word.whiskerL X₉ (Word.braid X₂ X₁₀))))))).whiskerR (X₃.tensor X₄)).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor
      X₂)))))) (X₃.tensor X₄)).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂))))) (X₃.tensor X₄))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂)))) (X₃.tensor X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assoc X₁ (X₈.tensor (X₉.tensor (X₁₀.tensor X₂))) (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
      (Word.assoc X₈ (X₉.tensor (X₁₀.tensor X₂)) (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₈ (Word.assoc X₉ (X₁₀.tensor X₂) (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL
      X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor
      (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp
      ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor X₈)) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor
      (X₁.tensor X₈))) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₁ X₈)))).whiskerR
      (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor X₁))) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor
      X₄))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor X₁)) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ (X₈.tensor X₁) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc
      X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))))))))))))))))))))))))))
abbrev xcLE2_wd38 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅
      (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor
      X₈))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ ((Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp ((((((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc
      X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor X₄)).whiskerR (X₉.tensor X₁₀)))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor
      X₈) (X₃.tensor X₄))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor
      X₄)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor
      X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇)
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ ((Word.braid X₂ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp
      (((((Word.whiskerL X₁ ((Word.assoc X₅ (X₆.tensor X₇) X₂).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ ((Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₂)).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂))
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid X₂ X₈).whiskerR (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ ((Word.assocInv X₃ X₄ X₉).whiskerR X₁₀))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ ((Word.braid (X₃.tensor X₄) X₉).whiskerR X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assoc X₉ (X₃.tensor X₄) X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₉ (Word.assoc X₃ X₄ X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₃.tensor (X₄.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₈ (X₂.tensor X₉) (X₃.tensor (X₄.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assocInv X₇ (X₈.tensor (X₂.tensor X₉)) (X₃.tensor (X₄.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₈.tensor
      (X₂.tensor X₉))) (X₃.tensor (X₄.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉)))) (X₃.tensor (X₄.tensor
      X₁₀)))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉))))) (X₃.tensor (X₄.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid X₂ X₉)))))).whiskerR (X₃.tensor (X₄.tensor X₁₀))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor
      (X₇.tensor (X₈.tensor (X₉.tensor X₂))))) (X₃.tensor (X₄.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₂))))
      (X₃.tensor (X₄.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₉.tensor X₂))) (X₃.tensor (X₄.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₉.tensor X₂)) (X₃.tensor (X₄.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₉.tensor X₂) (X₃.tensor (X₄.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₃.tensor (X₄.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ X₁₀))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor (X₂.tensor
      (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))))))))))))))))))))).comp ((icSrc
      ((Word.braid X₁ (X₅.tensor (X₆.tensor X₇))).comp ((Word.assoc X₅ (X₆.tensor X₇) X₁).comp (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)))) (((Word.whiskerL X₈ (Word.whiskerL
      X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))).comp (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ ((Word.braid X₃ X₁₀).whiskerR X₄))))).comp (Word.whiskerL
      X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₁₀ X₃ X₄)))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor
      (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.assocInv X₉ (X₂.tensor X₁₀) (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
      (Word.whiskerL X₁ (Word.assocInv X₈ (X₉.tensor (X₂.tensor X₁₀)) (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv
      X₁ (X₈.tensor (X₉.tensor (X₂.tensor X₁₀))) (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₈.tensor (X₉.tensor
      (X₂.tensor X₁₀)))) (X₃.tensor X₄)))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀))))) (X₃.tensor
      X₄))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀)))))) (X₃.tensor X₄)).comp (((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.braid X₂ X₁₀))))))).whiskerR (X₃.tensor X₄)).comp ((Word.assoc X₅ (X₆.tensor
      (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂)))))) (X₃.tensor X₄)).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor
      (X₁₀.tensor X₂))))) (X₃.tensor X₄))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂)))) (X₃.tensor
      X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ (X₈.tensor (X₉.tensor (X₁₀.tensor X₂))) (X₃.tensor X₄))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₈ (X₉.tensor (X₁₀.tensor X₂)) (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.assoc X₉ (X₁₀.tensor X₂) (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor X₈)
      (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor X₈)) (X₉.tensor (X₁₀.tensor (X₂.tensor
      (X₃.tensor X₄)))))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor X₈))) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp (((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₁ X₈)))).whiskerR (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor
      (X₇.tensor (X₈.tensor X₁))) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor X₁)) (X₉.tensor
      (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor X₁) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor
      X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))))))))))))))))))))))))))
abbrev xcLE2_wd39 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅
      (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor
      X₈))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ ((Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp ((((((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc
      X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor X₄)).whiskerR (X₉.tensor X₁₀)))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor
      X₈) (X₃.tensor X₄))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor
      X₄)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor
      X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇)
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ ((Word.braid X₂ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp
      (((((Word.whiskerL X₁ ((Word.assoc X₅ (X₆.tensor X₇) X₂).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ ((Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₂)).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂))
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid X₂ X₈).whiskerR (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ ((Word.assocInv X₃ X₄ X₉).whiskerR X₁₀))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ ((Word.braid (X₃.tensor X₄) X₉).whiskerR X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assoc X₉ (X₃.tensor X₄) X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₉ (Word.assoc X₃ X₄ X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₃.tensor (X₄.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₈ (X₂.tensor X₉) (X₃.tensor (X₄.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assocInv X₇ (X₈.tensor (X₂.tensor X₉)) (X₃.tensor (X₄.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₈.tensor
      (X₂.tensor X₉))) (X₃.tensor (X₄.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉)))) (X₃.tensor (X₄.tensor
      X₁₀)))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉))))) (X₃.tensor (X₄.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid X₂ X₉)))))).whiskerR (X₃.tensor (X₄.tensor X₁₀))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor
      (X₇.tensor (X₈.tensor (X₉.tensor X₂))))) (X₃.tensor (X₄.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₂))))
      (X₃.tensor (X₄.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₉.tensor X₂))) (X₃.tensor (X₄.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₉.tensor X₂)) (X₃.tensor (X₄.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₉.tensor X₂) (X₃.tensor (X₄.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₃.tensor (X₄.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ X₁₀))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor (X₂.tensor
      (X₃.tensor (X₁₀.tensor X₄))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₁₀.tensor X₄)))))))))))))))))))))))))

end TwoDualizableData

end Cattrace
