import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_AZ.Defs2

/-!
# The left core `XiCoreL_AZ`: the stations of the chain derivation (3 of 4)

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

abbrev xcLAZ_wd80 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor
      X₇))))) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₈.tensor (X₉.tensor
      X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc
      X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ ((X₅.tensor (X₆.tensor
      X₇)).tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc (X₅.tensor (X₆.tensor X₇)) (X₃.tensor X₄)
      (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) ((X₃.tensor X₄).tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ ((X₃.tensor X₄).tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₃.tensor X₄) (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor
      (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₈.tensor (X₉.tensor
      X₁₀)))).comp (Word.assocInv X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₈.tensor (X₉.tensor X₁₀)))))))))))))))))))).comp ((Word.id
      ((X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))).tensor (X₈.tensor (X₉.tensor X₁₀)))).comp (Word.assoc X₁ (X₂.tensor (X₅.tensor
      (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₈.tensor (X₉.tensor X₁₀))))
abbrev xcLAZ_wd81 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (Word.id (X₁.tensor ((X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))).tensor (X₈.tensor
      (X₉.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL
      (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.assocInv X₈ X₉ X₁₀)).comp ((Word.assocInv (X₁.tensor (X₂.tensor (X₅.tensor
      (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (X₈.tensor X₉) X₁₀).comp (((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))))
      (Word.braid X₈ X₉)).whiskerR X₁₀).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (X₉.tensor X₈) X₁₀).comp ((Word.whiskerL
      (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.assoc X₉ X₈ X₁₀)).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor
      (X₃.tensor X₄))))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₉.tensor (X₈.tensor
      X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇)
      ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) (X₃.tensor X₄)
      (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp
      ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.assocInv (X₅.tensor (X₆.tensor X₇)) X₃ X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (((X₅.tensor (X₆.tensor X₇)).tensor
      X₃).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄) (X₉.tensor (X₈.tensor
      X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc ((X₅.tensor (X₆.tensor X₇)).tensor X₃) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL
      X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor
      X₇)).tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃))) X₄ (X₉.tensor
      (X₈.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₅.tensor (X₆.tensor X₇)) X₃))).whiskerR X₄).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp
      ((Word.assoc (X₁.tensor (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇))))) X₄ (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₃.tensor (X₅.tensor
      (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₃.tensor (X₅.tensor (X₆.tensor X₇))) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₃.tensor
      (X₅.tensor (X₆.tensor X₇))).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor X₇))
      X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp
      ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assoc X₃ ((X₅.tensor (X₆.tensor X₇)).tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc
      (X₅.tensor (X₆.tensor X₇)) X₄ (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp
      ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assocInv X₂
      X₃ (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.braid (X₂.tensor X₃) (X₅.tensor (X₆.tensor
      X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor X₇) (X₂.tensor X₃))).whiskerR (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₂.tensor X₃)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assoc
      X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor X₃)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor
      (X₂.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor X₃)) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor (X₄.tensor X₉))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor
      (X₄.tensor X₉))))) (X₈.tensor X₁₀))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))))) (X₈.tensor X₁₀)).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉)))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor X₄) X₉))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor X₄)) X₉)))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) X₉))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor
      X₄)))) X₉)).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.braid (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) X₉)).whiskerR (X₈.tensor
      X₁₀)).comp ((Word.assoc X₁ (X₉.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))))) (X₈.tensor X₁₀)).comp ((Word.whiskerL X₁ (Word.assoc
      X₉ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₅ (X₆.tensor (X₇.tensor
      (X₂.tensor (X₃.tensor X₄)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor (X₃.tensor
      X₄))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₈.tensor X₁₀))))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₁₀ X₄)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁
      (Word.whiskerL X₉ (Word.assocInv X₅ (X₆.tensor X₇) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₉ (X₅.tensor
      (X₆.tensor X₇)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.assocInv X₁ (X₉.tensor (X₅.tensor (X₆.tensor X₇))) (X₂.tensor (X₃.tensor
      (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assocInv X₁ X₉ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp
      (((Word.braid (X₁.tensor X₉) (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assoc X₅ (X₆.tensor X₇)
      (X₁.tensor X₉)).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₁.tensor X₉))).whiskerR (X₂.tensor
      (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor X₉))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp
      ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor X₉)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ (X₁.tensor X₉) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc
      X₁ X₉ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor X₁₀) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assocInv X₂ (X₃.tensor (X₈.tensor X₁₀)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉
      (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor (X₂.tensor (X₃.tensor
      (X₈.tensor X₁₀)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))) X₄))).comp
      ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀)))))) X₄)).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor
      (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))))) X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assocInv X₂ X₃ (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
      (Word.braid (X₂.tensor X₃) (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assoc X₈ X₁₀ (X₂.tensor X₃))))))).whiskerR X₄).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor
      X₃))))))) X₄).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))))) X₄)).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))))) X₄))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assoc X₁ (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
      (Word.assoc X₉ (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assoc X₈ (X₁₀.tensor (X₂.tensor X₃)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₈ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₈ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor
      X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor X₈)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor X₈))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor
      (X₉.tensor X₈)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₉ X₈)))).whiskerR
      (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid (X₁.tensor X₉) X₈)))).whiskerR (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₁.tensor X₉)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp ((Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₁.tensor X₉))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      (X₈.tensor (X₁.tensor X₉)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor
      X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd82 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor
      X₇))))) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₈.tensor (X₉.tensor
      X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc
      X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ ((X₅.tensor (X₆.tensor
      X₇)).tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc (X₅.tensor (X₆.tensor X₇)) (X₃.tensor X₄)
      (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) ((X₃.tensor X₄).tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ ((X₃.tensor X₄).tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₃.tensor X₄) (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor
      (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₈.tensor (X₉.tensor
      X₁₀)))))))))))))))))))).comp (Word.whiskerL X₁ ((Word.id ((X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))).tensor (X₈.tensor (X₉.tensor X₁₀)))).comp
      (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.id (X₃.tensor X₄))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.id (X₂.tensor ((X₅.tensor
      (X₆.tensor (X₇.tensor (X₃.tensor X₄)))).tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor
      (X₃.tensor X₄)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₈.tensor (X₉.tensor
      X₁₀))).comp ((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.assocInv X₈ X₉ X₁₀)).comp ((Word.assocInv (X₁.tensor
      (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (X₈.tensor X₉) X₁₀).comp (((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor
      (X₃.tensor X₄)))))) (Word.braid X₈ X₉)).whiskerR X₁₀).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (X₉.tensor
      X₈) X₁₀).comp ((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.assoc X₉ X₈ X₁₀)).comp ((Word.assoc X₁ (X₂.tensor
      (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor
      X₄)))) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor
      X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      X₅ (X₆.tensor X₇) ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇))
      (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor
      X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) X₃ X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (((X₅.tensor (X₆.tensor X₇)).tensor
      X₃).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄) (X₉.tensor (X₈.tensor
      X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc ((X₅.tensor (X₆.tensor X₇)).tensor X₃) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL
      X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor
      X₇)).tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃))) X₄ (X₉.tensor
      (X₈.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₅.tensor (X₆.tensor X₇)) X₃))).whiskerR X₄).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp
      ((Word.assoc (X₁.tensor (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇))))) X₄ (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₃.tensor (X₅.tensor
      (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₃.tensor (X₅.tensor (X₆.tensor X₇))) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₃.tensor
      (X₅.tensor (X₆.tensor X₇))).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor X₇))
      X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp
      ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assoc X₃ ((X₅.tensor (X₆.tensor X₇)).tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc
      (X₅.tensor (X₆.tensor X₇)) X₄ (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp
      ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assocInv X₂
      X₃ (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.braid (X₂.tensor X₃) (X₅.tensor (X₆.tensor
      X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor X₇) (X₂.tensor X₃))).whiskerR (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₂.tensor X₃)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assoc
      X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor X₃)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor
      (X₂.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor X₃)) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor (X₄.tensor X₉))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor
      (X₄.tensor X₉))))) (X₈.tensor X₁₀))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))))) (X₈.tensor X₁₀)).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉)))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor X₄) X₉))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor X₄)) X₉)))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) X₉))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor
      X₄)))) X₉)).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.braid (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) X₉)).whiskerR (X₈.tensor
      X₁₀)).comp ((Word.assoc X₁ (X₉.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))))) (X₈.tensor X₁₀)).comp ((Word.whiskerL X₁ (Word.assoc
      X₉ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₅ (X₆.tensor (X₇.tensor
      (X₂.tensor (X₃.tensor X₄)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor (X₃.tensor
      X₄))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₈.tensor X₁₀))))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₁₀ X₄)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁
      (Word.whiskerL X₉ (Word.assocInv X₅ (X₆.tensor X₇) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₉ (X₅.tensor
      (X₆.tensor X₇)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.assocInv X₁ (X₉.tensor (X₅.tensor (X₆.tensor X₇))) (X₂.tensor (X₃.tensor
      (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assocInv X₁ X₉ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp
      (((Word.braid (X₁.tensor X₉) (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assoc X₅ (X₆.tensor X₇)
      (X₁.tensor X₉)).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₁.tensor X₉))).whiskerR (X₂.tensor
      (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor X₉))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp
      ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor X₉)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ (X₁.tensor X₉) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc
      X₁ X₉ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor X₁₀) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assocInv X₂ (X₃.tensor (X₈.tensor X₁₀)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉
      (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor (X₂.tensor (X₃.tensor
      (X₈.tensor X₁₀)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))) X₄))).comp
      ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀)))))) X₄)).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor
      (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))))) X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assocInv X₂ X₃ (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
      (Word.braid (X₂.tensor X₃) (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assoc X₈ X₁₀ (X₂.tensor X₃))))))).whiskerR X₄).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor
      X₃))))))) X₄).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))))) X₄)).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))))) X₄))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assoc X₁ (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
      (Word.assoc X₉ (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assoc X₈ (X₁₀.tensor (X₂.tensor X₃)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₈ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₈ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor
      X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor X₈)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor X₈))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor
      (X₉.tensor X₈)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₉ X₈)))).whiskerR
      (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid (X₁.tensor X₉) X₈)))).whiskerR (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₁.tensor X₉)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp ((Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₁.tensor X₉))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      (X₈.tensor (X₁.tensor X₉)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor
      X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd83 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor
      X₇))))) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₈.tensor (X₉.tensor
      X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc
      X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ ((X₅.tensor (X₆.tensor
      X₇)).tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc (X₅.tensor (X₆.tensor X₇)) (X₃.tensor X₄)
      (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) ((X₃.tensor X₄).tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ ((X₃.tensor X₄).tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₃.tensor X₄) (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor
      (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₈.tensor (X₉.tensor
      X₁₀)))))))))))))))))))).comp (Word.whiskerL X₁ ((Word.id ((X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))).tensor (X₈.tensor (X₉.tensor X₁₀)))).comp
      (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₈.tensor (X₉.tensor X₁₀)))))
abbrev xcLAZ_wd84 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (Word.whiskerL X₁ (Word.id (X₂.tensor ((X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))).tensor (X₈.tensor
      (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv
      X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor
      (X₇.tensor (X₃.tensor X₄)))))) (Word.assocInv X₈ X₉ X₁₀)).comp ((Word.assocInv (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))))
      (X₈.tensor X₉) X₁₀).comp (((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.braid X₈ X₉)).whiskerR X₁₀).comp
      ((Word.assoc (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (X₉.tensor X₈) X₁₀).comp ((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor
      (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.assoc X₉ X₈ X₁₀)).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₉.tensor
      (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.assoc X₇ (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ ((X₃.tensor
      X₄).tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL
      X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor
      X₇)).tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) X₃ X₄))).whiskerR
      (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL
      X₁ (Word.assoc X₂ (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc ((X₅.tensor
      (X₆.tensor X₇)).tensor X₃) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor X₃) (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv
      (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃))) X₄ (X₉.tensor (X₈.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₅.tensor
      (X₆.tensor X₇)) X₃))).whiskerR X₄).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))))
      X₄ (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL
      X₁ (Word.assoc X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      (X₃.tensor (X₅.tensor (X₆.tensor X₇))) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor
      X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor X₇)) X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor
      (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor ((X₅.tensor (X₆.tensor
      X₇)).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ ((X₅.tensor (X₆.tensor X₇)).tensor X₄) (X₉.tensor
      (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc (X₅.tensor (X₆.tensor X₇)) X₄ (X₉.tensor (X₈.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇))))
      (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assocInv X₂ X₃ (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀)))).comp (((Word.whiskerL X₁ (Word.braid (X₂.tensor X₃) (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL
      X₁ (Word.assoc X₅ (X₆.tensor X₇) (X₂.tensor X₃))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc
      X₆ X₇ (X₂.tensor X₃)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor X₃)))) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₂.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.assoc X₂ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
      (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor
      (X₃.tensor (X₄.tensor X₉))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉))))
      (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉))))) (X₈.tensor X₁₀))).comp ((Word.assocInv
      X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))))) (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉)))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assocInv X₂ (X₃.tensor X₄) X₉))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor
      (X₃.tensor X₄)) X₉)))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) X₉))).whiskerR
      (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))) X₉)).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL
      X₁ (Word.braid (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) X₉)).whiskerR (X₈.tensor X₁₀)).comp ((Word.assoc X₁ (X₉.tensor (X₅.tensor (X₆.tensor
      (X₇.tensor (X₂.tensor (X₃.tensor X₄)))))) (X₈.tensor X₁₀)).comp ((Word.whiskerL X₁ (Word.assoc X₉ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))))
      (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₈.tensor X₁₀))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₁₀ X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₅ (X₆.tensor X₇)
      (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₉ (X₅.tensor (X₆.tensor X₇)) (X₂.tensor (X₃.tensor (X₈.tensor
      (X₁₀.tensor X₄)))))).comp ((Word.assocInv X₁ (X₉.tensor (X₅.tensor (X₆.tensor X₇))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assocInv
      X₁ X₉ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.braid (X₁.tensor X₉) (X₅.tensor (X₆.tensor X₇))).whiskerR
      (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assoc X₅ (X₆.tensor X₇) (X₁.tensor X₉)).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor
      X₄))))).comp (((Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₁.tensor X₉))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor
      (X₇.tensor (X₁.tensor X₉))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor X₉)) (X₂.tensor
      (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor X₉) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor
      X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ X₉ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor X₁₀) X₄))))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor (X₈.tensor X₁₀)) X₄)))))).comp ((Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv
      X₇ (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))) X₄))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor
      (X₃.tensor (X₈.tensor X₁₀)))))) X₄)).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))))) X₄).comp
      (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₂ X₃ (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.braid (X₂.tensor X₃) (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ X₁₀ (X₂.tensor X₃))))))).whiskerR X₄).comp ((Word.assoc X₅ (X₆.tensor
      (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))))))) X₄).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor
      (X₁₀.tensor (X₂.tensor X₃)))))) X₄)).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))))
      X₄))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))) X₄)))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₉ (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ (X₁₀.tensor (X₂.tensor X₃)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv
      X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor X₈)) (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor X₈))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp
      ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor X₈)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.assocInv X₁ X₉ X₈)))).whiskerR (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.braid (X₁.tensor X₉) X₈)))).whiskerR (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₁.tensor X₉))))
      (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₁.tensor X₉))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp
      ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₁.tensor X₉)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
      (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd85 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor
      X₇))))) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₈.tensor (X₉.tensor
      X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc
      X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ ((X₅.tensor (X₆.tensor
      X₇)).tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc (X₅.tensor (X₆.tensor X₇)) (X₃.tensor X₄)
      (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) ((X₃.tensor X₄).tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv (X₆.tensor X₇) (X₃.tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁
      (Word.whiskerL X₂ (Word.assocInv X₅ ((X₆.tensor X₇).tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀)))))))))))))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ ((Word.whiskerL X₅ (Word.id ((X₆.tensor X₇).tensor (X₃.tensor X₄)))).whiskerR (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂
      ((Word.whiskerL X₅ (Word.whiskerL (X₆.tensor X₇) (Word.id (X₃.tensor X₄)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ ((Word.whiskerL X₅ ((Word.assoc X₆ X₇ (X₃.tensor X₄)).comp (Word.id (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (X₅.tensor
      (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor
      X₄)))))) (Word.assocInv X₈ X₉ X₁₀)).comp ((Word.assocInv (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (X₈.tensor X₉) X₁₀).comp
      (((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.braid X₈ X₉)).whiskerR X₁₀).comp ((Word.assoc (X₁.tensor
      (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (X₉.tensor X₈) X₁₀).comp ((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor
      (X₃.tensor X₄)))))) (Word.assoc X₉ X₈ X₁₀)).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₉.tensor (X₈.tensor X₁₀))).comp
      ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc
      X₆ (X₇.tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ ((X₃.tensor X₄).tensor (X₉.tensor
      (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor
      (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) X₃ X₄))).whiskerR (X₉.tensor
      (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁
      (Word.assoc X₂ (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc ((X₅.tensor
      (X₆.tensor X₇)).tensor X₃) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor X₃) (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv
      (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃))) X₄ (X₉.tensor (X₈.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₅.tensor
      (X₆.tensor X₇)) X₃))).whiskerR X₄).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))))
      X₄ (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL
      X₁ (Word.assoc X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      (X₃.tensor (X₅.tensor (X₆.tensor X₇))) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor
      X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor X₇)) X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor
      (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor ((X₅.tensor (X₆.tensor
      X₇)).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ ((X₅.tensor (X₆.tensor X₇)).tensor X₄) (X₉.tensor
      (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc (X₅.tensor (X₆.tensor X₇)) X₄ (X₉.tensor (X₈.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇))))
      (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assocInv X₂ X₃ (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀)))).comp (((Word.whiskerL X₁ (Word.braid (X₂.tensor X₃) (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL
      X₁ (Word.assoc X₅ (X₆.tensor X₇) (X₂.tensor X₃))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc
      X₆ X₇ (X₂.tensor X₃)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor X₃)))) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₂.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.assoc X₂ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
      (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor
      (X₃.tensor (X₄.tensor X₉))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉))))
      (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉))))) (X₈.tensor X₁₀))).comp ((Word.assocInv
      X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))))) (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉)))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assocInv X₂ (X₃.tensor X₄) X₉))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor
      (X₃.tensor X₄)) X₉)))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) X₉))).whiskerR
      (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))) X₉)).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL
      X₁ (Word.braid (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) X₉)).whiskerR (X₈.tensor X₁₀)).comp ((Word.assoc X₁ (X₉.tensor (X₅.tensor (X₆.tensor
      (X₇.tensor (X₂.tensor (X₃.tensor X₄)))))) (X₈.tensor X₁₀)).comp ((Word.whiskerL X₁ (Word.assoc X₉ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))))
      (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₈.tensor X₁₀))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₁₀ X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₅ (X₆.tensor X₇)
      (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₉ (X₅.tensor (X₆.tensor X₇)) (X₂.tensor (X₃.tensor (X₈.tensor
      (X₁₀.tensor X₄)))))).comp ((Word.assocInv X₁ (X₉.tensor (X₅.tensor (X₆.tensor X₇))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assocInv
      X₁ X₉ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.braid (X₁.tensor X₉) (X₅.tensor (X₆.tensor X₇))).whiskerR
      (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assoc X₅ (X₆.tensor X₇) (X₁.tensor X₉)).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor
      X₄))))).comp (((Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₁.tensor X₉))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor
      (X₇.tensor (X₁.tensor X₉))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor X₉)) (X₂.tensor
      (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor X₉) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor
      X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ X₉ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor X₁₀) X₄))))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor (X₈.tensor X₁₀)) X₄)))))).comp ((Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv
      X₇ (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))) X₄))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor
      (X₃.tensor (X₈.tensor X₁₀)))))) X₄)).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))))) X₄).comp
      (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₂ X₃ (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.braid (X₂.tensor X₃) (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ X₁₀ (X₂.tensor X₃))))))).whiskerR X₄).comp ((Word.assoc X₅ (X₆.tensor
      (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))))))) X₄).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor
      (X₁₀.tensor (X₂.tensor X₃)))))) X₄)).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))))
      X₄))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))) X₄)))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₉ (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ (X₁₀.tensor (X₂.tensor X₃)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv
      X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor X₈)) (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor X₈))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp
      ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor X₈)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.assocInv X₁ X₉ X₈)))).whiskerR (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.braid (X₁.tensor X₉) X₈)))).whiskerR (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₁.tensor X₉))))
      (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₁.tensor X₉))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp
      ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₁.tensor X₉)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
      (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd86 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor
      X₇))))) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₈.tensor (X₉.tensor
      X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc
      X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ ((X₅.tensor (X₆.tensor
      X₇)).tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc (X₅.tensor (X₆.tensor X₇)) (X₃.tensor X₄)
      (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) ((X₃.tensor X₄).tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv (X₆.tensor X₇) (X₃.tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁
      (Word.whiskerL X₂ (Word.assocInv X₅ ((X₆.tensor X₇).tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀)))))))))))))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ ((Word.whiskerL X₅ (Word.id ((X₆.tensor X₇).tensor (X₃.tensor X₄)))).whiskerR (X₈.tensor (X₉.tensor X₁₀)))))
abbrev xcLAZ_wd87 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ ((Word.assoc X₆ X₇ (X₃.tensor X₄)).comp (Word.id
      (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor
      (X₃.tensor X₄)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₈.tensor (X₉.tensor
      X₁₀))).comp ((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.assocInv X₈ X₉ X₁₀)).comp ((Word.assocInv (X₁.tensor
      (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (X₈.tensor X₉) X₁₀).comp (((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor
      (X₃.tensor X₄)))))) (Word.braid X₈ X₉)).whiskerR X₁₀).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (X₉.tensor
      X₈) X₁₀).comp ((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.assoc X₉ X₈ X₁₀)).comp ((Word.assoc X₁ (X₂.tensor
      (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor
      X₄)))) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor
      X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      X₅ (X₆.tensor X₇) ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇))
      (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor
      X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) X₃ X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (((X₅.tensor (X₆.tensor X₇)).tensor
      X₃).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄) (X₉.tensor (X₈.tensor
      X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc ((X₅.tensor (X₆.tensor X₇)).tensor X₃) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL
      X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor
      X₇)).tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃))) X₄ (X₉.tensor
      (X₈.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₅.tensor (X₆.tensor X₇)) X₃))).whiskerR X₄).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp
      ((Word.assoc (X₁.tensor (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇))))) X₄ (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₃.tensor (X₅.tensor
      (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₃.tensor (X₅.tensor (X₆.tensor X₇))) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₃.tensor
      (X₅.tensor (X₆.tensor X₇))).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor X₇))
      X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp
      ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assoc X₃ ((X₅.tensor (X₆.tensor X₇)).tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc
      (X₅.tensor (X₆.tensor X₇)) X₄ (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp
      ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assocInv X₂
      X₃ (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.braid (X₂.tensor X₃) (X₅.tensor (X₆.tensor
      X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor X₇) (X₂.tensor X₃))).whiskerR (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₂.tensor X₃)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assoc
      X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor X₃)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor
      (X₂.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor X₃)) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor (X₄.tensor X₉))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor
      (X₄.tensor X₉))))) (X₈.tensor X₁₀))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))))) (X₈.tensor X₁₀)).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉)))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor X₄) X₉))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor X₄)) X₉)))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) X₉))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor
      X₄)))) X₉)).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.braid (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) X₉)).whiskerR (X₈.tensor
      X₁₀)).comp ((Word.assoc X₁ (X₉.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))))) (X₈.tensor X₁₀)).comp ((Word.whiskerL X₁ (Word.assoc
      X₉ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₅ (X₆.tensor (X₇.tensor
      (X₂.tensor (X₃.tensor X₄)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor (X₃.tensor
      X₄))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₈.tensor X₁₀))))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₁₀ X₄)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁
      (Word.whiskerL X₉ (Word.assocInv X₅ (X₆.tensor X₇) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₉ (X₅.tensor
      (X₆.tensor X₇)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.assocInv X₁ (X₉.tensor (X₅.tensor (X₆.tensor X₇))) (X₂.tensor (X₃.tensor
      (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assocInv X₁ X₉ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp
      (((Word.braid (X₁.tensor X₉) (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assoc X₅ (X₆.tensor X₇)
      (X₁.tensor X₉)).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₁.tensor X₉))).whiskerR (X₂.tensor
      (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor X₉))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp
      ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor X₉)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ (X₁.tensor X₉) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc
      X₁ X₉ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor X₁₀) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assocInv X₂ (X₃.tensor (X₈.tensor X₁₀)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉
      (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor (X₂.tensor (X₃.tensor
      (X₈.tensor X₁₀)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))) X₄))).comp
      ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀)))))) X₄)).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor
      (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))))) X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assocInv X₂ X₃ (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
      (Word.braid (X₂.tensor X₃) (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assoc X₈ X₁₀ (X₂.tensor X₃))))))).whiskerR X₄).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor
      X₃))))))) X₄).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))))) X₄)).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))))) X₄))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assoc X₁ (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
      (Word.assoc X₉ (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assoc X₈ (X₁₀.tensor (X₂.tensor X₃)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₈ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₈ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor
      X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor X₈)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor X₈))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor
      (X₉.tensor X₈)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₉ X₈)))).whiskerR
      (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid (X₁.tensor X₉) X₈)))).whiskerR (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₁.tensor X₉)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp ((Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₁.tensor X₉))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      (X₈.tensor (X₁.tensor X₉)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor
      X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd88 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor
      X₇))))) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₈.tensor (X₉.tensor
      X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc
      X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀))).comp (Word.whiskerL X₁ (Word.assoc X₂ ((X₅.tensor (X₆.tensor
      X₇)).tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.id ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor
      X₄))).whiskerR (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL (X₅.tensor (X₆.tensor X₇)) (Word.id (X₃.tensor X₄))).whiskerR
      (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (((Word.assoc X₅ (X₆.tensor X₇) (X₃.tensor X₄)).comp (Word.id (X₅.tensor ((X₆.tensor
      X₇).tensor (X₃.tensor X₄))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor ((X₆.tensor X₇).tensor (X₃.tensor
      X₄))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (X₅.tensor ((X₆.tensor X₇).tensor (X₃.tensor X₄)))) (X₈.tensor (X₉.tensor X₁₀))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₃.tensor X₄))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL (X₁.tensor
      (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.assocInv X₈ X₉ X₁₀)).comp ((Word.assocInv (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor
      (X₇.tensor (X₃.tensor X₄)))))) (X₈.tensor X₉) X₁₀).comp (((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.braid
      X₈ X₉)).whiskerR X₁₀).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (X₉.tensor X₈) X₁₀).comp ((Word.whiskerL
      (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.assoc X₉ X₈ X₁₀)).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor
      (X₃.tensor X₄))))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₉.tensor (X₈.tensor
      X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇)
      ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) (X₃.tensor X₄)
      (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp
      ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.assocInv (X₅.tensor (X₆.tensor X₇)) X₃ X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (((X₅.tensor (X₆.tensor X₇)).tensor
      X₃).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄) (X₉.tensor (X₈.tensor
      X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc ((X₅.tensor (X₆.tensor X₇)).tensor X₃) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL
      X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor
      X₇)).tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃))) X₄ (X₉.tensor
      (X₈.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₅.tensor (X₆.tensor X₇)) X₃))).whiskerR X₄).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp
      ((Word.assoc (X₁.tensor (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇))))) X₄ (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₃.tensor (X₅.tensor
      (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₃.tensor (X₅.tensor (X₆.tensor X₇))) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₃.tensor
      (X₅.tensor (X₆.tensor X₇))).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor X₇))
      X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp
      ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assoc X₃ ((X₅.tensor (X₆.tensor X₇)).tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc
      (X₅.tensor (X₆.tensor X₇)) X₄ (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp
      ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assocInv X₂
      X₃ (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.braid (X₂.tensor X₃) (X₅.tensor (X₆.tensor
      X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor X₇) (X₂.tensor X₃))).whiskerR (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₂.tensor X₃)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assoc
      X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor X₃)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor
      (X₂.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor X₃)) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor (X₄.tensor X₉))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor
      (X₄.tensor X₉))))) (X₈.tensor X₁₀))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))))) (X₈.tensor X₁₀)).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉)))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor X₄) X₉))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor X₄)) X₉)))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) X₉))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor
      X₄)))) X₉)).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.braid (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) X₉)).whiskerR (X₈.tensor
      X₁₀)).comp ((Word.assoc X₁ (X₉.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))))) (X₈.tensor X₁₀)).comp ((Word.whiskerL X₁ (Word.assoc
      X₉ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₅ (X₆.tensor (X₇.tensor
      (X₂.tensor (X₃.tensor X₄)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor (X₃.tensor
      X₄))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₈.tensor X₁₀))))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₁₀ X₄)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁
      (Word.whiskerL X₉ (Word.assocInv X₅ (X₆.tensor X₇) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₉ (X₅.tensor
      (X₆.tensor X₇)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.assocInv X₁ (X₉.tensor (X₅.tensor (X₆.tensor X₇))) (X₂.tensor (X₃.tensor
      (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assocInv X₁ X₉ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp
      (((Word.braid (X₁.tensor X₉) (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assoc X₅ (X₆.tensor X₇)
      (X₁.tensor X₉)).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₁.tensor X₉))).whiskerR (X₂.tensor
      (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor X₉))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp
      ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor X₉)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ (X₁.tensor X₉) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc
      X₁ X₉ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor X₁₀) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assocInv X₂ (X₃.tensor (X₈.tensor X₁₀)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉
      (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor (X₂.tensor (X₃.tensor
      (X₈.tensor X₁₀)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))) X₄))).comp
      ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀)))))) X₄)).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor
      (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))))) X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assocInv X₂ X₃ (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
      (Word.braid (X₂.tensor X₃) (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assoc X₈ X₁₀ (X₂.tensor X₃))))))).whiskerR X₄).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor
      X₃))))))) X₄).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))))) X₄)).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))))) X₄))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assoc X₁ (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
      (Word.assoc X₉ (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assoc X₈ (X₁₀.tensor (X₂.tensor X₃)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₈ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₈ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor
      X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor X₈)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor X₈))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor
      (X₉.tensor X₈)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₉ X₈)))).whiskerR
      (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid (X₁.tensor X₉) X₈)))).whiskerR (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₁.tensor X₉)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp ((Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₁.tensor X₉))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      (X₈.tensor (X₁.tensor X₉)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor
      X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd89 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor
      X₇))))) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₈.tensor (X₉.tensor
      X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc
      X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀))).comp (Word.whiskerL X₁ (Word.assoc X₂ ((X₅.tensor (X₆.tensor
      X₇)).tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.id ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor
      X₄))).whiskerR (X₈.tensor (X₉.tensor X₁₀)))))
abbrev xcLAZ_wd90 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (Word.whiskerL X₁ (Word.whiskerL X₂ (((Word.assoc X₅ (X₆.tensor X₇) (X₃.tensor X₄)).comp (Word.id
      (X₅.tensor ((X₆.tensor X₇).tensor (X₃.tensor X₄))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor ((X₆.tensor
      X₇).tensor (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (X₅.tensor ((X₆.tensor X₇).tensor (X₃.tensor X₄)))) (X₈.tensor
      (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₃.tensor X₄))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp
      ((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.assocInv X₈ X₉ X₁₀)).comp ((Word.assocInv (X₁.tensor (X₂.tensor
      (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (X₈.tensor X₉) X₁₀).comp (((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor
      X₄)))))) (Word.braid X₈ X₉)).whiskerR X₁₀).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (X₉.tensor X₈) X₁₀).comp
      ((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.assoc X₉ X₈ X₁₀)).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor
      (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))
      (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇)
      ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) (X₃.tensor X₄)
      (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp
      ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.assocInv (X₅.tensor (X₆.tensor X₇)) X₃ X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (((X₅.tensor (X₆.tensor X₇)).tensor
      X₃).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄) (X₉.tensor (X₈.tensor
      X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc ((X₅.tensor (X₆.tensor X₇)).tensor X₃) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL
      X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor
      X₇)).tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃))) X₄ (X₉.tensor
      (X₈.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₅.tensor (X₆.tensor X₇)) X₃))).whiskerR X₄).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp
      ((Word.assoc (X₁.tensor (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇))))) X₄ (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₃.tensor (X₅.tensor
      (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₃.tensor (X₅.tensor (X₆.tensor X₇))) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₃.tensor
      (X₅.tensor (X₆.tensor X₇))).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor X₇))
      X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp
      ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assoc X₃ ((X₅.tensor (X₆.tensor X₇)).tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc
      (X₅.tensor (X₆.tensor X₇)) X₄ (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp
      ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assocInv X₂
      X₃ (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.braid (X₂.tensor X₃) (X₅.tensor (X₆.tensor
      X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor X₇) (X₂.tensor X₃))).whiskerR (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₂.tensor X₃)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assoc
      X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor X₃)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor
      (X₂.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor X₃)) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor (X₄.tensor X₉))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor
      (X₄.tensor X₉))))) (X₈.tensor X₁₀))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))))) (X₈.tensor X₁₀)).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉)))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor X₄) X₉))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor X₄)) X₉)))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) X₉))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor
      X₄)))) X₉)).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.braid (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) X₉)).whiskerR (X₈.tensor
      X₁₀)).comp ((Word.assoc X₁ (X₉.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))))) (X₈.tensor X₁₀)).comp ((Word.whiskerL X₁ (Word.assoc
      X₉ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₅ (X₆.tensor (X₇.tensor
      (X₂.tensor (X₃.tensor X₄)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor (X₃.tensor
      X₄))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₈.tensor X₁₀))))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₁₀ X₄)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁
      (Word.whiskerL X₉ (Word.assocInv X₅ (X₆.tensor X₇) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₉ (X₅.tensor
      (X₆.tensor X₇)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.assocInv X₁ (X₉.tensor (X₅.tensor (X₆.tensor X₇))) (X₂.tensor (X₃.tensor
      (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assocInv X₁ X₉ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp
      (((Word.braid (X₁.tensor X₉) (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assoc X₅ (X₆.tensor X₇)
      (X₁.tensor X₉)).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₁.tensor X₉))).whiskerR (X₂.tensor
      (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor X₉))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp
      ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor X₉)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ (X₁.tensor X₉) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc
      X₁ X₉ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor X₁₀) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assocInv X₂ (X₃.tensor (X₈.tensor X₁₀)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉
      (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor (X₂.tensor (X₃.tensor
      (X₈.tensor X₁₀)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))) X₄))).comp
      ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀)))))) X₄)).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor
      (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))))) X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assocInv X₂ X₃ (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
      (Word.braid (X₂.tensor X₃) (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assoc X₈ X₁₀ (X₂.tensor X₃))))))).whiskerR X₄).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor
      X₃))))))) X₄).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))))) X₄)).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))))) X₄))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assoc X₁ (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
      (Word.assoc X₉ (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assoc X₈ (X₁₀.tensor (X₂.tensor X₃)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₈ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₈ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor
      X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor X₈)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor X₈))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor
      (X₉.tensor X₈)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₉ X₈)))).whiskerR
      (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid (X₁.tensor X₉) X₈)))).whiskerR (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₁.tensor X₉)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp ((Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₁.tensor X₉))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      (X₈.tensor (X₁.tensor X₉)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor
      X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd91 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor
      X₇))))) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₈.tensor (X₉.tensor
      X₁₀))).comp ((Word.assoc X₁ (X₂.tensor ((X₃.tensor X₄).tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀))).comp (Word.whiskerL X₁ (Word.assoc
      X₂ ((X₃.tensor X₄).tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.id ((X₃.tensor
      X₄).tensor (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ ((((Word.braid X₃ X₄).whiskerR
      (X₅.tensor (X₆.tensor X₇))).comp (Word.braid (X₄.tensor X₃) (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (((Word.whiskerL (X₅.tensor (X₆.tensor X₇)) (Word.braid X₄ X₃)).comp (Word.id ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)))).whiskerR (X₈.tensor
      (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv
      X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor
      X₇) (X₃.tensor X₄)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₃.tensor X₄))))).whiskerR
      (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.assocInv X₈ X₉ X₁₀)).comp
      ((Word.assocInv (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (X₈.tensor X₉) X₁₀).comp (((Word.whiskerL (X₁.tensor (X₂.tensor
      (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.braid X₈ X₉)).whiskerR X₁₀).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor
      (X₃.tensor X₄)))))) (X₉.tensor X₈) X₁₀).comp ((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.assoc X₉ X₈
      X₁₀)).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc
      X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor
      (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₃.tensor X₄)) (X₉.tensor
      (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁
      (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      (X₅.tensor (X₆.tensor X₇)) (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor
      X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) X₃ X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor
      (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (((X₅.tensor (X₆.tensor X₇)).tensor
      X₃).tensor X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc ((X₅.tensor (X₆.tensor X₇)).tensor X₃) X₄ (X₉.tensor (X₈.tensor
      X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁
      (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor
      X₇)).tensor X₃))) X₄ (X₉.tensor (X₈.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₅.tensor (X₆.tensor X₇)) X₃))).whiskerR X₄).whiskerR
      (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇))))) X₄ (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc
      X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor (X₅.tensor
      (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₃.tensor (X₅.tensor (X₆.tensor X₇)))
      X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp
      ((Word.assocInv X₁ (X₂.tensor ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.assoc X₃ (X₅.tensor (X₆.tensor X₇)) X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor
      X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ ((X₅.tensor (X₆.tensor X₇)).tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.assoc (X₅.tensor (X₆.tensor X₇)) X₄ (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃
      (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL
      X₁ (Word.assocInv X₂ X₃ (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.braid (X₂.tensor X₃)
      (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor X₇) (X₂.tensor X₃))).whiskerR
      (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₂.tensor X₃)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀)))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor X₃)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc
      X₅ (X₆.tensor (X₇.tensor (X₂.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor
      X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor X₃) (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor (X₄.tensor X₉))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor
      (X₄.tensor X₉))))) (X₈.tensor X₁₀))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))))) (X₈.tensor X₁₀)).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉)))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor X₄) X₉))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor X₄)) X₉)))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) X₉))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor
      X₄)))) X₉)).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.braid (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) X₉)).whiskerR (X₈.tensor
      X₁₀)).comp ((Word.assoc X₁ (X₉.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))))) (X₈.tensor X₁₀)).comp ((Word.whiskerL X₁ (Word.assoc
      X₉ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₅ (X₆.tensor (X₇.tensor
      (X₂.tensor (X₃.tensor X₄)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor (X₃.tensor
      X₄))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₈.tensor X₁₀))))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₁₀ X₄)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁
      (Word.whiskerL X₉ (Word.assocInv X₅ (X₆.tensor X₇) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₉ (X₅.tensor
      (X₆.tensor X₇)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.assocInv X₁ (X₉.tensor (X₅.tensor (X₆.tensor X₇))) (X₂.tensor (X₃.tensor
      (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assocInv X₁ X₉ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp
      (((Word.braid (X₁.tensor X₉) (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assoc X₅ (X₆.tensor X₇)
      (X₁.tensor X₉)).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₁.tensor X₉))).whiskerR (X₂.tensor
      (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor X₉))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp
      ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor X₉)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ (X₁.tensor X₉) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc
      X₁ X₉ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor X₁₀) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assocInv X₂ (X₃.tensor (X₈.tensor X₁₀)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉
      (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor (X₂.tensor (X₃.tensor
      (X₈.tensor X₁₀)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))) X₄))).comp
      ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀)))))) X₄)).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor
      (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))))) X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assocInv X₂ X₃ (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
      (Word.braid (X₂.tensor X₃) (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assoc X₈ X₁₀ (X₂.tensor X₃))))))).whiskerR X₄).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor
      X₃))))))) X₄).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))))) X₄)).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))))) X₄))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assoc X₁ (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
      (Word.assoc X₉ (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assoc X₈ (X₁₀.tensor (X₂.tensor X₃)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₈ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₈ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor
      X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor X₈)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor X₈))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor
      (X₉.tensor X₈)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₉ X₈)))).whiskerR
      (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid (X₁.tensor X₉) X₈)))).whiskerR (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₁.tensor X₉)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp ((Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₁.tensor X₉))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      (X₈.tensor (X₁.tensor X₉)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor
      X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd92 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor
      X₇))))) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₈.tensor (X₉.tensor
      X₁₀))).comp ((Word.assoc X₁ (X₂.tensor ((X₃.tensor X₄).tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀))).comp (Word.whiskerL X₁ (Word.assoc
      X₂ ((X₃.tensor X₄).tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.id ((X₃.tensor
      X₄).tensor (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₈.tensor (X₉.tensor X₁₀)))))
abbrev xcLAZ_wd93 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (Word.whiskerL X₁ (Word.whiskerL X₂ (((Word.whiskerL (X₅.tensor (X₆.tensor X₇)) (Word.braid X₄ X₃)).comp
      (Word.id ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor
      (X₆.tensor X₇)).tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)))
      (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) (X₃.tensor X₄)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₃.tensor X₄))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL (X₁.tensor
      (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.assocInv X₈ X₉ X₁₀)).comp ((Word.assocInv (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor
      (X₇.tensor (X₃.tensor X₄)))))) (X₈.tensor X₉) X₁₀).comp (((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.braid
      X₈ X₉)).whiskerR X₁₀).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (X₉.tensor X₈) X₁₀).comp ((Word.whiskerL
      (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.assoc X₉ X₈ X₁₀)).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor
      (X₃.tensor X₄))))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₉.tensor (X₈.tensor
      X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇)
      ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) (X₃.tensor X₄)
      (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp
      ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.assocInv (X₅.tensor (X₆.tensor X₇)) X₃ X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (((X₅.tensor (X₆.tensor X₇)).tensor
      X₃).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄) (X₉.tensor (X₈.tensor
      X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc ((X₅.tensor (X₆.tensor X₇)).tensor X₃) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL
      X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor
      X₇)).tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃))) X₄ (X₉.tensor
      (X₈.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₅.tensor (X₆.tensor X₇)) X₃))).whiskerR X₄).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp
      ((Word.assoc (X₁.tensor (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇))))) X₄ (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₃.tensor (X₅.tensor
      (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₃.tensor (X₅.tensor (X₆.tensor X₇))) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₃.tensor
      (X₅.tensor (X₆.tensor X₇))).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor X₇))
      X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp
      ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assoc X₃ ((X₅.tensor (X₆.tensor X₇)).tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc
      (X₅.tensor (X₆.tensor X₇)) X₄ (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp
      ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assocInv X₂
      X₃ (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.braid (X₂.tensor X₃) (X₅.tensor (X₆.tensor
      X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor X₇) (X₂.tensor X₃))).whiskerR (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₂.tensor X₃)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assoc
      X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor X₃)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor
      (X₂.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor X₃)) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor (X₄.tensor X₉))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor
      (X₄.tensor X₉))))) (X₈.tensor X₁₀))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))))) (X₈.tensor X₁₀)).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉)))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor X₄) X₉))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor X₄)) X₉)))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) X₉))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor
      X₄)))) X₉)).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.braid (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) X₉)).whiskerR (X₈.tensor
      X₁₀)).comp ((Word.assoc X₁ (X₉.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))))) (X₈.tensor X₁₀)).comp ((Word.whiskerL X₁ (Word.assoc
      X₉ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₅ (X₆.tensor (X₇.tensor
      (X₂.tensor (X₃.tensor X₄)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor (X₃.tensor
      X₄))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₈.tensor X₁₀))))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₁₀ X₄)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁
      (Word.whiskerL X₉ (Word.assocInv X₅ (X₆.tensor X₇) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₉ (X₅.tensor
      (X₆.tensor X₇)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.assocInv X₁ (X₉.tensor (X₅.tensor (X₆.tensor X₇))) (X₂.tensor (X₃.tensor
      (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assocInv X₁ X₉ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp
      (((Word.braid (X₁.tensor X₉) (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assoc X₅ (X₆.tensor X₇)
      (X₁.tensor X₉)).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₁.tensor X₉))).whiskerR (X₂.tensor
      (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor X₉))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp
      ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor X₉)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ (X₁.tensor X₉) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc
      X₁ X₉ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor X₁₀) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assocInv X₂ (X₃.tensor (X₈.tensor X₁₀)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉
      (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor (X₂.tensor (X₃.tensor
      (X₈.tensor X₁₀)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))) X₄))).comp
      ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀)))))) X₄)).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor
      (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))))) X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assocInv X₂ X₃ (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
      (Word.braid (X₂.tensor X₃) (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assoc X₈ X₁₀ (X₂.tensor X₃))))))).whiskerR X₄).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor
      X₃))))))) X₄).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))))) X₄)).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))))) X₄))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assoc X₁ (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
      (Word.assoc X₉ (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assoc X₈ (X₁₀.tensor (X₂.tensor X₃)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₈ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₈ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor
      X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor X₈)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor X₈))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor
      (X₉.tensor X₈)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₉ X₈)))).whiskerR
      (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid (X₁.tensor X₉) X₈)))).whiskerR (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₁.tensor X₉)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp ((Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₁.tensor X₉))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      (X₈.tensor (X₁.tensor X₉)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor
      X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd94 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor
      X₇))))) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₈.tensor (X₉.tensor
      X₁₀))).comp ((Word.assoc X₁ (X₂.tensor ((X₃.tensor X₄).tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀))).comp (Word.whiskerL X₁ (Word.assoc
      X₂ ((X₃.tensor X₄).tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (((Word.id ((X₃.tensor
      X₄).tensor (X₅.tensor (X₆.tensor X₇)))).comp ((Word.braid X₃ X₄).whiskerR (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ ((((Word.braid X₄ X₃).whiskerR (X₅.tensor (X₆.tensor X₇))).comp (Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₈.tensor
      (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.id ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄))).whiskerR (X₈.tensor (X₉.tensor
      X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁
      (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor
      X₇) (X₃.tensor X₄)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₃.tensor X₄))))).whiskerR
      (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.assocInv X₈ X₉ X₁₀)).comp
      ((Word.assocInv (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (X₈.tensor X₉) X₁₀).comp (((Word.whiskerL (X₁.tensor (X₂.tensor
      (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.braid X₈ X₉)).whiskerR X₁₀).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor
      (X₃.tensor X₄)))))) (X₉.tensor X₈) X₁₀).comp ((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.assoc X₉ X₈
      X₁₀)).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc
      X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor
      (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₃.tensor X₄)) (X₉.tensor
      (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁
      (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      (X₅.tensor (X₆.tensor X₇)) (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor
      X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) X₃ X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor
      (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (((X₅.tensor (X₆.tensor X₇)).tensor
      X₃).tensor X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc ((X₅.tensor (X₆.tensor X₇)).tensor X₃) X₄ (X₉.tensor (X₈.tensor
      X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁
      (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor
      X₇)).tensor X₃))) X₄ (X₉.tensor (X₈.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₅.tensor (X₆.tensor X₇)) X₃))).whiskerR X₄).whiskerR
      (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇))))) X₄ (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc
      X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor (X₅.tensor
      (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₃.tensor (X₅.tensor (X₆.tensor X₇)))
      X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp
      ((Word.assocInv X₁ (X₂.tensor ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.assoc X₃ (X₅.tensor (X₆.tensor X₇)) X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor
      X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ ((X₅.tensor (X₆.tensor X₇)).tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.assoc (X₅.tensor (X₆.tensor X₇)) X₄ (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃
      (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL
      X₁ (Word.assocInv X₂ X₃ (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.braid (X₂.tensor X₃)
      (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor X₇) (X₂.tensor X₃))).whiskerR
      (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₂.tensor X₃)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀)))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor X₃)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc
      X₅ (X₆.tensor (X₇.tensor (X₂.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor
      X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor X₃) (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor (X₄.tensor X₉))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor
      (X₄.tensor X₉))))) (X₈.tensor X₁₀))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))))) (X₈.tensor X₁₀)).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉)))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor X₄) X₉))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor X₄)) X₉)))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) X₉))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor
      X₄)))) X₉)).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.braid (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) X₉)).whiskerR (X₈.tensor
      X₁₀)).comp ((Word.assoc X₁ (X₉.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))))) (X₈.tensor X₁₀)).comp ((Word.whiskerL X₁ (Word.assoc
      X₉ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₅ (X₆.tensor (X₇.tensor
      (X₂.tensor (X₃.tensor X₄)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor (X₃.tensor
      X₄))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₈.tensor X₁₀))))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₁₀ X₄)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁
      (Word.whiskerL X₉ (Word.assocInv X₅ (X₆.tensor X₇) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₉ (X₅.tensor
      (X₆.tensor X₇)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.assocInv X₁ (X₉.tensor (X₅.tensor (X₆.tensor X₇))) (X₂.tensor (X₃.tensor
      (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assocInv X₁ X₉ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp
      (((Word.braid (X₁.tensor X₉) (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assoc X₅ (X₆.tensor X₇)
      (X₁.tensor X₉)).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₁.tensor X₉))).whiskerR (X₂.tensor
      (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor X₉))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp
      ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor X₉)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ (X₁.tensor X₉) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc
      X₁ X₉ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor X₁₀) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assocInv X₂ (X₃.tensor (X₈.tensor X₁₀)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉
      (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor (X₂.tensor (X₃.tensor
      (X₈.tensor X₁₀)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))) X₄))).comp
      ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀)))))) X₄)).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor
      (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))))) X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assocInv X₂ X₃ (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
      (Word.braid (X₂.tensor X₃) (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assoc X₈ X₁₀ (X₂.tensor X₃))))))).whiskerR X₄).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor
      X₃))))))) X₄).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))))) X₄)).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))))) X₄))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assoc X₁ (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
      (Word.assoc X₉ (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assoc X₈ (X₁₀.tensor (X₂.tensor X₃)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₈ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₈ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor
      X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor X₈)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor X₈))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor
      (X₉.tensor X₈)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₉ X₈)))).whiskerR
      (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid (X₁.tensor X₉) X₈)))).whiskerR (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₁.tensor X₉)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp ((Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₁.tensor X₉))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      (X₈.tensor (X₁.tensor X₉)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor
      X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd95 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor
      X₇))))) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₈.tensor (X₉.tensor
      X₁₀))).comp ((Word.assoc X₁ (X₂.tensor ((X₃.tensor X₄).tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀))).comp (Word.whiskerL X₁ (Word.assoc
      X₂ ((X₃.tensor X₄).tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (((Word.id ((X₃.tensor
      X₄).tensor (X₅.tensor (X₆.tensor X₇)))).comp ((Word.braid X₃ X₄).whiskerR (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₈.tensor (X₉.tensor X₁₀)))))
abbrev xcLAZ_wd96 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.id ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄))).whiskerR
      (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀)))).comp
      ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.assoc X₅ (X₆.tensor X₇) (X₃.tensor X₄)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc
      X₆ X₇ (X₃.tensor X₄))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))))
      (Word.assocInv X₈ X₉ X₁₀)).comp ((Word.assocInv (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (X₈.tensor X₉) X₁₀).comp (((Word.whiskerL
      (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.braid X₈ X₉)).whiskerR X₁₀).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₅.tensor
      (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (X₉.tensor X₈) X₁₀).comp ((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))))
      (Word.assoc X₉ X₈ X₁₀)).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL
      X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅
      (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor
      (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₃.tensor X₄)
      (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor
      X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor
      (X₆.tensor X₇)).tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)))
      (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) X₃ X₄))).whiskerR (X₉.tensor (X₈.tensor
      X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc
      X₂ (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc ((X₅.tensor (X₆.tensor
      X₇)).tensor X₃) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv (X₁.tensor
      (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃))) X₄ (X₉.tensor (X₈.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₅.tensor (X₆.tensor
      X₇)) X₃))).whiskerR X₄).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇))))) X₄ (X₉.tensor
      (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁
      (Word.assoc X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₃.tensor
      (X₅.tensor (X₆.tensor X₇))) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₄)
      (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor X₇)) X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₃.tensor ((X₅.tensor
      (X₆.tensor X₇)).tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄)) (X₉.tensor
      (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ ((X₅.tensor (X₆.tensor X₇)).tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc (X₅.tensor (X₆.tensor X₇)) X₄ (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₅.tensor (X₆.tensor
      X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀)))).comp (((Word.whiskerL X₁ (Word.assocInv X₂ X₃ (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL
      X₁ (Word.braid (X₂.tensor X₃) (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor
      X₇) (X₂.tensor X₃))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₂.tensor X₃)))).whiskerR
      (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor X₃)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp
      ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₂.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc
      X₇ (X₂.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂
      X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL
      X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv
      X₃ (X₄.tensor X₉) (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor
      X₉)) (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor (X₄.tensor X₉))) (X₈.tensor
      X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL
      X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉))))) (X₈.tensor X₁₀))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor
      (X₂.tensor (X₃.tensor (X₄.tensor X₉)))))) (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂
      (Word.assocInv X₃ X₄ X₉)))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor
      X₄) X₉))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor X₄)) X₉)))).whiskerR
      (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) X₉))).whiskerR (X₈.tensor X₁₀)).comp
      (((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))) X₉)).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.braid
      (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) X₉)).whiskerR (X₈.tensor X₁₀)).comp ((Word.assoc X₁ (X₉.tensor (X₅.tensor (X₆.tensor (X₇.tensor
      (X₂.tensor (X₃.tensor X₄)))))) (X₈.tensor X₁₀)).comp ((Word.whiskerL X₁ (Word.assoc X₉ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) (X₈.tensor
      X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₈.tensor X₁₀))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₁₀ X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₅ (X₆.tensor X₇)
      (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₉ (X₅.tensor (X₆.tensor X₇)) (X₂.tensor (X₃.tensor (X₈.tensor
      (X₁₀.tensor X₄)))))).comp ((Word.assocInv X₁ (X₉.tensor (X₅.tensor (X₆.tensor X₇))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assocInv
      X₁ X₉ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.braid (X₁.tensor X₉) (X₅.tensor (X₆.tensor X₇))).whiskerR
      (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assoc X₅ (X₆.tensor X₇) (X₁.tensor X₉)).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor
      X₄))))).comp (((Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₁.tensor X₉))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor
      (X₇.tensor (X₁.tensor X₉))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor X₉)) (X₂.tensor
      (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor X₉) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor
      X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ X₉ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor X₁₀) X₄))))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor (X₈.tensor X₁₀)) X₄)))))).comp ((Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv
      X₇ (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))) X₄))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor
      (X₃.tensor (X₈.tensor X₁₀)))))) X₄)).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))))) X₄).comp
      (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₂ X₃ (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.braid (X₂.tensor X₃) (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ X₁₀ (X₂.tensor X₃))))))).whiskerR X₄).comp ((Word.assoc X₅ (X₆.tensor
      (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))))))) X₄).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor
      (X₁₀.tensor (X₂.tensor X₃)))))) X₄)).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))))
      X₄))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))) X₄)))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₉ (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ (X₁₀.tensor (X₂.tensor X₃)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv
      X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor X₈)) (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor X₈))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp
      ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor X₈)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.assocInv X₁ X₉ X₈)))).whiskerR (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.braid (X₁.tensor X₉) X₈)))).whiskerR (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₁.tensor X₉))))
      (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₁.tensor X₉))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp
      ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₁.tensor X₉)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
      (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd97 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor
      X₇))))) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₈.tensor (X₉.tensor
      X₁₀))).comp ((Word.assoc X₁ (X₂.tensor ((X₃.tensor X₄).tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀))).comp (Word.whiskerL X₁ (Word.assoc
      X₂ ((X₃.tensor X₄).tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.id ((X₃.tensor
      X₄).tensor (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (((Word.id (X₃.tensor X₄)).whiskerR
      (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (((Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor
      X₇))).comp (Word.id ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂
      ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor
      X₄))) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) (X₃.tensor X₄)))).whiskerR (X₈.tensor (X₉.tensor
      X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₃.tensor X₄))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL
      (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.assocInv X₈ X₉ X₁₀)).comp ((Word.assocInv (X₁.tensor (X₂.tensor (X₅.tensor
      (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (X₈.tensor X₉) X₁₀).comp (((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))))
      (Word.braid X₈ X₉)).whiskerR X₁₀).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (X₉.tensor X₈) X₁₀).comp ((Word.whiskerL
      (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.assoc X₉ X₈ X₁₀)).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor
      (X₃.tensor X₄))))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₉.tensor (X₈.tensor
      X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇)
      ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) (X₃.tensor X₄)
      (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp
      ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.assocInv (X₅.tensor (X₆.tensor X₇)) X₃ X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (((X₅.tensor (X₆.tensor X₇)).tensor
      X₃).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄) (X₉.tensor (X₈.tensor
      X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc ((X₅.tensor (X₆.tensor X₇)).tensor X₃) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL
      X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor
      X₇)).tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃))) X₄ (X₉.tensor
      (X₈.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₅.tensor (X₆.tensor X₇)) X₃))).whiskerR X₄).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp
      ((Word.assoc (X₁.tensor (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇))))) X₄ (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₃.tensor (X₅.tensor
      (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₃.tensor (X₅.tensor (X₆.tensor X₇))) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₃.tensor
      (X₅.tensor (X₆.tensor X₇))).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor X₇))
      X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp
      ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assoc X₃ ((X₅.tensor (X₆.tensor X₇)).tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc
      (X₅.tensor (X₆.tensor X₇)) X₄ (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp
      ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assocInv X₂
      X₃ (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.braid (X₂.tensor X₃) (X₅.tensor (X₆.tensor
      X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor X₇) (X₂.tensor X₃))).whiskerR (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₂.tensor X₃)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assoc
      X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor X₃)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor
      (X₂.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor X₃)) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor (X₄.tensor X₉))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor
      (X₄.tensor X₉))))) (X₈.tensor X₁₀))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))))) (X₈.tensor X₁₀)).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉)))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor X₄) X₉))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor X₄)) X₉)))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) X₉))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor
      X₄)))) X₉)).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.braid (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) X₉)).whiskerR (X₈.tensor
      X₁₀)).comp ((Word.assoc X₁ (X₉.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))))) (X₈.tensor X₁₀)).comp ((Word.whiskerL X₁ (Word.assoc
      X₉ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₅ (X₆.tensor (X₇.tensor
      (X₂.tensor (X₃.tensor X₄)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor (X₃.tensor
      X₄))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₈.tensor X₁₀))))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₁₀ X₄)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁
      (Word.whiskerL X₉ (Word.assocInv X₅ (X₆.tensor X₇) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₉ (X₅.tensor
      (X₆.tensor X₇)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.assocInv X₁ (X₉.tensor (X₅.tensor (X₆.tensor X₇))) (X₂.tensor (X₃.tensor
      (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assocInv X₁ X₉ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp
      (((Word.braid (X₁.tensor X₉) (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assoc X₅ (X₆.tensor X₇)
      (X₁.tensor X₉)).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₁.tensor X₉))).whiskerR (X₂.tensor
      (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor X₉))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp
      ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor X₉)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ (X₁.tensor X₉) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc
      X₁ X₉ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor X₁₀) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assocInv X₂ (X₃.tensor (X₈.tensor X₁₀)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉
      (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor (X₂.tensor (X₃.tensor
      (X₈.tensor X₁₀)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))) X₄))).comp
      ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀)))))) X₄)).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor
      (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))))) X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assocInv X₂ X₃ (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
      (Word.braid (X₂.tensor X₃) (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assoc X₈ X₁₀ (X₂.tensor X₃))))))).whiskerR X₄).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor
      X₃))))))) X₄).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))))) X₄)).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))))) X₄))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assoc X₁ (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
      (Word.assoc X₉ (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assoc X₈ (X₁₀.tensor (X₂.tensor X₃)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₈ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₈ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor
      X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor X₈)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor X₈))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor
      (X₉.tensor X₈)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₉ X₈)))).whiskerR
      (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid (X₁.tensor X₉) X₈)))).whiskerR (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₁.tensor X₉)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp ((Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₁.tensor X₉))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      (X₈.tensor (X₁.tensor X₉)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor
      X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd98 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (Word.whiskerL X₁ (Word.whiskerL X₂ (((Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor X₇))).comp
      (Word.id ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor
      (X₆.tensor X₇)).tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)))
      (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) (X₃.tensor X₄)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₃.tensor X₄))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL (X₁.tensor
      (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.assocInv X₈ X₉ X₁₀)).comp ((Word.assocInv (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor
      (X₇.tensor (X₃.tensor X₄)))))) (X₈.tensor X₉) X₁₀).comp (((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.braid
      X₈ X₉)).whiskerR X₁₀).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (X₉.tensor X₈) X₁₀).comp ((Word.whiskerL
      (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.assoc X₉ X₈ X₁₀)).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor
      (X₃.tensor X₄))))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₉.tensor (X₈.tensor
      X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇)
      ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) (X₃.tensor X₄)
      (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp
      ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.assocInv (X₅.tensor (X₆.tensor X₇)) X₃ X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (((X₅.tensor (X₆.tensor X₇)).tensor
      X₃).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄) (X₉.tensor (X₈.tensor
      X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc ((X₅.tensor (X₆.tensor X₇)).tensor X₃) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL
      X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor
      X₇)).tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃))) X₄ (X₉.tensor
      (X₈.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₅.tensor (X₆.tensor X₇)) X₃))).whiskerR X₄).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp
      ((Word.assoc (X₁.tensor (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇))))) X₄ (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₃.tensor (X₅.tensor
      (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₃.tensor (X₅.tensor (X₆.tensor X₇))) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₃.tensor
      (X₅.tensor (X₆.tensor X₇))).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor X₇))
      X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp
      ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assoc X₃ ((X₅.tensor (X₆.tensor X₇)).tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc
      (X₅.tensor (X₆.tensor X₇)) X₄ (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp
      ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assocInv X₂
      X₃ (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.braid (X₂.tensor X₃) (X₅.tensor (X₆.tensor
      X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor X₇) (X₂.tensor X₃))).whiskerR (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₂.tensor X₃)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assoc
      X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor X₃)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor
      (X₂.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor X₃)) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor (X₄.tensor X₉))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor
      (X₄.tensor X₉))))) (X₈.tensor X₁₀))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))))) (X₈.tensor X₁₀)).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉)))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor X₄) X₉))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor X₄)) X₉)))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) X₉))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor
      X₄)))) X₉)).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.braid (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) X₉)).whiskerR (X₈.tensor
      X₁₀)).comp ((Word.assoc X₁ (X₉.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))))) (X₈.tensor X₁₀)).comp ((Word.whiskerL X₁ (Word.assoc
      X₉ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₅ (X₆.tensor (X₇.tensor
      (X₂.tensor (X₃.tensor X₄)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor (X₃.tensor
      X₄))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₈.tensor X₁₀))))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₁₀ X₄)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁
      (Word.whiskerL X₉ (Word.assocInv X₅ (X₆.tensor X₇) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₉ (X₅.tensor
      (X₆.tensor X₇)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.assocInv X₁ (X₉.tensor (X₅.tensor (X₆.tensor X₇))) (X₂.tensor (X₃.tensor
      (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assocInv X₁ X₉ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp
      (((Word.braid (X₁.tensor X₉) (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assoc X₅ (X₆.tensor X₇)
      (X₁.tensor X₉)).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₁.tensor X₉))).whiskerR (X₂.tensor
      (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor X₉))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp
      ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor X₉)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ (X₁.tensor X₉) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc
      X₁ X₉ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor X₁₀) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assocInv X₂ (X₃.tensor (X₈.tensor X₁₀)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉
      (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor (X₂.tensor (X₃.tensor
      (X₈.tensor X₁₀)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))) X₄))).comp
      ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀)))))) X₄)).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor
      (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))))) X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assocInv X₂ X₃ (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
      (Word.braid (X₂.tensor X₃) (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assoc X₈ X₁₀ (X₂.tensor X₃))))))).whiskerR X₄).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor
      X₃))))))) X₄).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))))) X₄)).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))))) X₄))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assoc X₁ (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
      (Word.assoc X₉ (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assoc X₈ (X₁₀.tensor (X₂.tensor X₃)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₈ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₈ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor
      X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor X₈)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor X₈))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor
      (X₉.tensor X₈)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₉ X₈)))).whiskerR
      (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid (X₁.tensor X₉) X₈)))).whiskerR (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₁.tensor X₉)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp ((Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₁.tensor X₉))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      (X₈.tensor (X₁.tensor X₉)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor
      X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd99 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor
      X₇))))) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₈.tensor (X₉.tensor
      X₁₀))).comp ((Word.assoc X₁ (X₂.tensor ((X₃.tensor X₄).tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀))).comp (Word.whiskerL X₁ (Word.assoc
      X₂ ((X₃.tensor X₄).tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.id ((X₃.tensor
      X₄).tensor (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ ((((Word.braid X₃ X₄).comp (Word.braid
      X₄ X₃)).whiskerR (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))).comp (Word.id (X₁.tensor (X₂.tensor (((X₃.tensor X₄).tensor (X₅.tensor
      (X₆.tensor X₇))).tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ ((wS₁Tgt X₃ X₄ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor
      (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv
      X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor
      X₇) (X₃.tensor X₄)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₃.tensor X₄))))).whiskerR
      (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.assocInv X₈ X₉ X₁₀)).comp
      ((Word.assocInv (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (X₈.tensor X₉) X₁₀).comp (((Word.whiskerL (X₁.tensor (X₂.tensor
      (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.braid X₈ X₉)).whiskerR X₁₀).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor
      (X₃.tensor X₄)))))) (X₉.tensor X₈) X₁₀).comp ((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.assoc X₉ X₈
      X₁₀)).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc
      X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor
      (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₃.tensor X₄)) (X₉.tensor
      (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁
      (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      (X₅.tensor (X₆.tensor X₇)) (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor
      X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) X₃ X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor
      (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (((X₅.tensor (X₆.tensor X₇)).tensor
      X₃).tensor X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc ((X₅.tensor (X₆.tensor X₇)).tensor X₃) X₄ (X₉.tensor (X₈.tensor
      X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁
      (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor
      X₇)).tensor X₃))) X₄ (X₉.tensor (X₈.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₅.tensor (X₆.tensor X₇)) X₃))).whiskerR X₄).whiskerR
      (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇))))) X₄ (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc
      X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor (X₅.tensor
      (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₃.tensor (X₅.tensor (X₆.tensor X₇)))
      X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp
      ((Word.assocInv X₁ (X₂.tensor ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.assoc X₃ (X₅.tensor (X₆.tensor X₇)) X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor
      X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ ((X₅.tensor (X₆.tensor X₇)).tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.assoc (X₅.tensor (X₆.tensor X₇)) X₄ (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃
      (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL
      X₁ (Word.assocInv X₂ X₃ (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.braid (X₂.tensor X₃)
      (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor X₇) (X₂.tensor X₃))).whiskerR
      (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₂.tensor X₃)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀)))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor X₃)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc
      X₅ (X₆.tensor (X₇.tensor (X₂.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor
      X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor X₃) (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor (X₄.tensor X₉))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor
      (X₄.tensor X₉))))) (X₈.tensor X₁₀))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))))) (X₈.tensor X₁₀)).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉)))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor X₄) X₉))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor X₄)) X₉)))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) X₉))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor
      X₄)))) X₉)).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.braid (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) X₉)).whiskerR (X₈.tensor
      X₁₀)).comp ((Word.assoc X₁ (X₉.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))))) (X₈.tensor X₁₀)).comp ((Word.whiskerL X₁ (Word.assoc
      X₉ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₅ (X₆.tensor (X₇.tensor
      (X₂.tensor (X₃.tensor X₄)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor (X₃.tensor
      X₄))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₈.tensor X₁₀))))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₁₀ X₄)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁
      (Word.whiskerL X₉ (Word.assocInv X₅ (X₆.tensor X₇) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₉ (X₅.tensor
      (X₆.tensor X₇)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.assocInv X₁ (X₉.tensor (X₅.tensor (X₆.tensor X₇))) (X₂.tensor (X₃.tensor
      (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assocInv X₁ X₉ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp
      (((Word.braid (X₁.tensor X₉) (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assoc X₅ (X₆.tensor X₇)
      (X₁.tensor X₉)).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₁.tensor X₉))).whiskerR (X₂.tensor
      (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor X₉))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp
      ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor X₉)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ (X₁.tensor X₉) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc
      X₁ X₉ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor X₁₀) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assocInv X₂ (X₃.tensor (X₈.tensor X₁₀)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉
      (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor (X₂.tensor (X₃.tensor
      (X₈.tensor X₁₀)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))) X₄))).comp
      ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀)))))) X₄)).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor
      (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))))) X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assocInv X₂ X₃ (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
      (Word.braid (X₂.tensor X₃) (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assoc X₈ X₁₀ (X₂.tensor X₃))))))).whiskerR X₄).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor
      X₃))))))) X₄).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))))) X₄)).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))))) X₄))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assoc X₁ (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
      (Word.assoc X₉ (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assoc X₈ (X₁₀.tensor (X₂.tensor X₃)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₈ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₈ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor
      X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor X₈)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor X₈))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor
      (X₉.tensor X₈)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₉ X₈)))).whiskerR
      (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid (X₁.tensor X₉) X₈)))).whiskerR (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₁.tensor X₉)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp ((Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₁.tensor X₉))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      (X₈.tensor (X₁.tensor X₉)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor
      X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd100 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor
      X₇))))) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₈.tensor (X₉.tensor
      X₁₀))).comp ((Word.assoc X₁ (X₂.tensor ((X₃.tensor X₄).tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀))).comp (Word.whiskerL X₁ (Word.assoc
      X₂ ((X₃.tensor X₄).tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.id ((X₃.tensor
      X₄).tensor (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ ((((Word.braid X₃ X₄).comp (Word.braid
      X₄ X₃)).whiskerR (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))).comp (Word.id (X₁.tensor (X₂.tensor (((X₃.tensor X₄).tensor (X₅.tensor
      (X₆.tensor X₇))).tensor (X₈.tensor (X₉.tensor X₁₀)))))))
abbrev xcLAZ_wd101 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)) (X₈.tensor
      (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) (X₃.tensor X₄)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assoc X₆ X₇ (X₃.tensor X₄))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor
      (X₃.tensor X₄)))))) (Word.assocInv X₈ X₉ X₁₀)).comp ((Word.assocInv (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (X₈.tensor
      X₉) X₁₀).comp (((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.braid X₈ X₉)).whiskerR X₁₀).comp ((Word.assoc
      (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (X₉.tensor X₈) X₁₀).comp ((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor
      (X₇.tensor (X₃.tensor X₄)))))) (Word.assoc X₉ X₈ X₁₀)).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₉.tensor (X₈.tensor
      X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc
      X₆ (X₇.tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ ((X₃.tensor X₄).tensor (X₉.tensor
      (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor
      (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) X₃ X₄))).whiskerR (X₉.tensor
      (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁
      (Word.assoc X₂ (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc ((X₅.tensor
      (X₆.tensor X₇)).tensor X₃) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor X₃) (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv
      (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃))) X₄ (X₉.tensor (X₈.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₅.tensor
      (X₆.tensor X₇)) X₃))).whiskerR X₄).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))))
      X₄ (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL
      X₁ (Word.assoc X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      (X₃.tensor (X₅.tensor (X₆.tensor X₇))) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor
      X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor X₇)) X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor
      (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor ((X₅.tensor (X₆.tensor
      X₇)).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ ((X₅.tensor (X₆.tensor X₇)).tensor X₄) (X₉.tensor
      (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc (X₅.tensor (X₆.tensor X₇)) X₄ (X₉.tensor (X₈.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇))))
      (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assocInv X₂ X₃ (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀)))).comp (((Word.whiskerL X₁ (Word.braid (X₂.tensor X₃) (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL
      X₁ (Word.assoc X₅ (X₆.tensor X₇) (X₂.tensor X₃))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc
      X₆ X₇ (X₂.tensor X₃)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor X₃)))) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₂.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.assoc X₂ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
      (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor
      (X₃.tensor (X₄.tensor X₉))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉))))
      (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉))))) (X₈.tensor X₁₀))).comp ((Word.assocInv
      X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))))) (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉)))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assocInv X₂ (X₃.tensor X₄) X₉))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor
      (X₃.tensor X₄)) X₉)))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) X₉))).whiskerR
      (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))) X₉)).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL
      X₁ (Word.braid (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) X₉)).whiskerR (X₈.tensor X₁₀)).comp ((Word.assoc X₁ (X₉.tensor (X₅.tensor (X₆.tensor
      (X₇.tensor (X₂.tensor (X₃.tensor X₄)))))) (X₈.tensor X₁₀)).comp ((Word.whiskerL X₁ (Word.assoc X₉ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))))
      (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₈.tensor X₁₀))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₁₀ X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₅ (X₆.tensor X₇)
      (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₉ (X₅.tensor (X₆.tensor X₇)) (X₂.tensor (X₃.tensor (X₈.tensor
      (X₁₀.tensor X₄)))))).comp ((Word.assocInv X₁ (X₉.tensor (X₅.tensor (X₆.tensor X₇))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assocInv
      X₁ X₉ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.braid (X₁.tensor X₉) (X₅.tensor (X₆.tensor X₇))).whiskerR
      (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assoc X₅ (X₆.tensor X₇) (X₁.tensor X₉)).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor
      X₄))))).comp (((Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₁.tensor X₉))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor
      (X₇.tensor (X₁.tensor X₉))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor X₉)) (X₂.tensor
      (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor X₉) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor
      X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ X₉ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor X₁₀) X₄))))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor (X₈.tensor X₁₀)) X₄)))))).comp ((Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv
      X₇ (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))) X₄))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor
      (X₃.tensor (X₈.tensor X₁₀)))))) X₄)).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))))) X₄).comp
      (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₂ X₃ (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.braid (X₂.tensor X₃) (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ X₁₀ (X₂.tensor X₃))))))).whiskerR X₄).comp ((Word.assoc X₅ (X₆.tensor
      (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))))))) X₄).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor
      (X₁₀.tensor (X₂.tensor X₃)))))) X₄)).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))))
      X₄))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))) X₄)))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₉ (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ (X₁₀.tensor (X₂.tensor X₃)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv
      X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor X₈)) (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor X₈))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp
      ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor X₈)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.assocInv X₁ X₉ X₈)))).whiskerR (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.braid (X₁.tensor X₉) X₈)))).whiskerR (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₁.tensor X₉))))
      (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₁.tensor X₉))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp
      ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₁.tensor X₉)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
      (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd102 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (Word.id (X₁.tensor (X₂.tensor (((X₃.tensor X₄).tensor (X₅.tensor (X₆.tensor X₇))).tensor (X₈.tensor
      (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ ((wS₁Tgt X₃ X₄ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL
      X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor
      X₇)).tensor (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) (X₃.tensor X₄)))).whiskerR
      (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₃.tensor X₄))))).whiskerR (X₈.tensor (X₉.tensor
      X₁₀))).comp ((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.assocInv X₈ X₉ X₁₀)).comp ((Word.assocInv (X₁.tensor
      (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (X₈.tensor X₉) X₁₀).comp (((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor
      (X₃.tensor X₄)))))) (Word.braid X₈ X₉)).whiskerR X₁₀).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (X₉.tensor
      X₈) X₁₀).comp ((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.assoc X₉ X₈ X₁₀)).comp ((Word.assoc X₁ (X₂.tensor
      (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor
      X₄)))) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor
      X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      X₅ (X₆.tensor X₇) ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇))
      (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor
      X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) X₃ X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (((X₅.tensor (X₆.tensor X₇)).tensor
      X₃).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄) (X₉.tensor (X₈.tensor
      X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc ((X₅.tensor (X₆.tensor X₇)).tensor X₃) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL
      X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor
      X₇)).tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃))) X₄ (X₉.tensor
      (X₈.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₅.tensor (X₆.tensor X₇)) X₃))).whiskerR X₄).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp
      ((Word.assoc (X₁.tensor (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇))))) X₄ (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₃.tensor (X₅.tensor
      (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₃.tensor (X₅.tensor (X₆.tensor X₇))) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₃.tensor
      (X₅.tensor (X₆.tensor X₇))).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor X₇))
      X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp
      ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assoc X₃ ((X₅.tensor (X₆.tensor X₇)).tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc
      (X₅.tensor (X₆.tensor X₇)) X₄ (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp
      ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assocInv X₂
      X₃ (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.braid (X₂.tensor X₃) (X₅.tensor (X₆.tensor
      X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor X₇) (X₂.tensor X₃))).whiskerR (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₂.tensor X₃)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assoc
      X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor X₃)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor
      (X₂.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor X₃)) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor (X₄.tensor X₉))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor
      (X₄.tensor X₉))))) (X₈.tensor X₁₀))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))))) (X₈.tensor X₁₀)).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉)))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor X₄) X₉))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor X₄)) X₉)))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) X₉))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor
      X₄)))) X₉)).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.braid (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) X₉)).whiskerR (X₈.tensor
      X₁₀)).comp ((Word.assoc X₁ (X₉.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))))) (X₈.tensor X₁₀)).comp ((Word.whiskerL X₁ (Word.assoc
      X₉ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₅ (X₆.tensor (X₇.tensor
      (X₂.tensor (X₃.tensor X₄)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor (X₃.tensor
      X₄))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₈.tensor X₁₀))))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₁₀ X₄)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁
      (Word.whiskerL X₉ (Word.assocInv X₅ (X₆.tensor X₇) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₉ (X₅.tensor
      (X₆.tensor X₇)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.assocInv X₁ (X₉.tensor (X₅.tensor (X₆.tensor X₇))) (X₂.tensor (X₃.tensor
      (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assocInv X₁ X₉ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp
      (((Word.braid (X₁.tensor X₉) (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assoc X₅ (X₆.tensor X₇)
      (X₁.tensor X₉)).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₁.tensor X₉))).whiskerR (X₂.tensor
      (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor X₉))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp
      ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor X₉)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ (X₁.tensor X₉) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc
      X₁ X₉ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor X₁₀) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assocInv X₂ (X₃.tensor (X₈.tensor X₁₀)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉
      (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor (X₂.tensor (X₃.tensor
      (X₈.tensor X₁₀)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))) X₄))).comp
      ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀)))))) X₄)).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor
      (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))))) X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assocInv X₂ X₃ (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
      (Word.braid (X₂.tensor X₃) (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assoc X₈ X₁₀ (X₂.tensor X₃))))))).whiskerR X₄).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor
      X₃))))))) X₄).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))))) X₄)).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))))) X₄))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assoc X₁ (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
      (Word.assoc X₉ (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assoc X₈ (X₁₀.tensor (X₂.tensor X₃)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₈ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₈ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor
      X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor X₈)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor X₈))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor
      (X₉.tensor X₈)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₉ X₈)))).whiskerR
      (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid (X₁.tensor X₉) X₈)))).whiskerR (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₁.tensor X₉)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp ((Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₁.tensor X₉))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      (X₈.tensor (X₁.tensor X₉)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor
      X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd103 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor
      X₇))))) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₈.tensor (X₉.tensor
      X₁₀))).comp ((Word.assoc X₁ (X₂.tensor ((X₃.tensor X₄).tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc
      X₂ ((X₃.tensor X₄).tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc (X₃.tensor X₄) (X₅.tensor
      (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ X₄ ((X₅.tensor (X₆.tensor X₇)).tensor (X₈.tensor (X₉.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₅.tensor ((X₆.tensor X₇).tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assocInv (X₃.tensor X₄) X₅ ((X₆.tensor X₇).tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv ((X₃.tensor
      X₄).tensor X₅) (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀))))))))))))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.id (((X₃.tensor X₄).tensor X₅).tensor
      (X₆.tensor X₇))).whiskerR (X₈.tensor (X₉.tensor X₁₀)))))
abbrev xcLAZ_wd104 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (Word.whiskerL X₁ (Word.whiskerL X₂ (((Word.assoc (X₃.tensor X₄) X₅ (X₆.tensor X₇)).comp (Word.id
      ((X₃.tensor X₄).tensor (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₃.tensor X₄).tensor
      (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₃.tensor X₄).tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor
      (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₅.tensor (X₆.tensor X₇)))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) X₄))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor ((X₃.tensor (X₅.tensor (X₆.tensor
      X₇))).tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₄) (X₈.tensor (X₉.tensor
      X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc (X₃.tensor (X₅.tensor (X₆.tensor X₇))) X₄ (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL
      X₁ (Word.assocInv X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₅.tensor
      (X₆.tensor X₇)))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv (X₁.tensor (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇))))) X₄ (X₈.tensor
      (X₉.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))))).whiskerR X₄).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp
      ((Word.assoc (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃))) X₄ (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor ((X₅.tensor (X₆.tensor
      X₇)).tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₂ ((X₅.tensor (X₆.tensor X₇)).tensor X₃) (X₄.tensor (X₈.tensor
      (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv ((X₅.tensor (X₆.tensor X₇)).tensor X₃) X₄ (X₈.tensor (X₉.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.assocInv X₂ (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (((X₅.tensor
      (X₆.tensor X₇)).tensor X₃).tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc (X₅.tensor (X₆.tensor X₇)) X₃ X₄))).whiskerR
      (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) (X₃.tensor X₄)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₃.tensor X₄))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL (X₁.tensor
      (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.assocInv X₈ X₉ X₁₀)).comp ((Word.assocInv (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor
      (X₇.tensor (X₃.tensor X₄)))))) (X₈.tensor X₉) X₁₀).comp (((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.braid
      X₈ X₉)).whiskerR X₁₀).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (X₉.tensor X₈) X₁₀).comp ((Word.whiskerL
      (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.assoc X₉ X₈ X₁₀)).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor
      (X₃.tensor X₄))))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₉.tensor (X₈.tensor
      X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇)
      ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) (X₃.tensor X₄)
      (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp
      ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.assocInv (X₅.tensor (X₆.tensor X₇)) X₃ X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (((X₅.tensor (X₆.tensor X₇)).tensor
      X₃).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄) (X₉.tensor (X₈.tensor
      X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc ((X₅.tensor (X₆.tensor X₇)).tensor X₃) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL
      X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor
      X₇)).tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃))) X₄ (X₉.tensor
      (X₈.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₅.tensor (X₆.tensor X₇)) X₃))).whiskerR X₄).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp
      ((Word.assoc (X₁.tensor (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇))))) X₄ (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₃.tensor (X₅.tensor
      (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₃.tensor (X₅.tensor (X₆.tensor X₇))) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₃.tensor
      (X₅.tensor (X₆.tensor X₇))).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor X₇))
      X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp
      ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assoc X₃ ((X₅.tensor (X₆.tensor X₇)).tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc
      (X₅.tensor (X₆.tensor X₇)) X₄ (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp
      ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assocInv X₂
      X₃ (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.braid (X₂.tensor X₃) (X₅.tensor (X₆.tensor
      X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor X₇) (X₂.tensor X₃))).whiskerR (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₂.tensor X₃)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assoc
      X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor X₃)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor
      (X₂.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor X₃)) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor (X₄.tensor X₉))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor
      (X₄.tensor X₉))))) (X₈.tensor X₁₀))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))))) (X₈.tensor X₁₀)).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉)))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor X₄) X₉))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor X₄)) X₉)))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) X₉))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor
      X₄)))) X₉)).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.braid (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) X₉)).whiskerR (X₈.tensor
      X₁₀)).comp ((Word.assoc X₁ (X₉.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))))) (X₈.tensor X₁₀)).comp ((Word.whiskerL X₁ (Word.assoc
      X₉ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₅ (X₆.tensor (X₇.tensor
      (X₂.tensor (X₃.tensor X₄)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor (X₃.tensor
      X₄))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₈.tensor X₁₀))))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₁₀ X₄)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁
      (Word.whiskerL X₉ (Word.assocInv X₅ (X₆.tensor X₇) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₉ (X₅.tensor
      (X₆.tensor X₇)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.assocInv X₁ (X₉.tensor (X₅.tensor (X₆.tensor X₇))) (X₂.tensor (X₃.tensor
      (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assocInv X₁ X₉ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp
      (((Word.braid (X₁.tensor X₉) (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assoc X₅ (X₆.tensor X₇)
      (X₁.tensor X₉)).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₁.tensor X₉))).whiskerR (X₂.tensor
      (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor X₉))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp
      ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor X₉)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ (X₁.tensor X₉) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc
      X₁ X₉ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor X₁₀) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assocInv X₂ (X₃.tensor (X₈.tensor X₁₀)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉
      (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor (X₂.tensor (X₃.tensor
      (X₈.tensor X₁₀)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))) X₄))).comp
      ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀)))))) X₄)).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor
      (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))))) X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assocInv X₂ X₃ (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
      (Word.braid (X₂.tensor X₃) (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assoc X₈ X₁₀ (X₂.tensor X₃))))))).whiskerR X₄).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor
      X₃))))))) X₄).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))))) X₄)).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))))) X₄))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assoc X₁ (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
      (Word.assoc X₉ (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assoc X₈ (X₁₀.tensor (X₂.tensor X₃)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₈ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₈ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor
      X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor X₈)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor X₈))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor
      (X₉.tensor X₈)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₉ X₈)))).whiskerR
      (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid (X₁.tensor X₉) X₈)))).whiskerR (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₁.tensor X₉)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp ((Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₁.tensor X₉))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      (X₈.tensor (X₁.tensor X₉)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor
      X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd105 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor
      X₇))))) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₈.tensor (X₉.tensor
      X₁₀))).comp ((Word.assoc X₁ (X₂.tensor ((X₃.tensor X₄).tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc
      X₂ ((X₃.tensor X₄).tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc (X₃.tensor X₄) (X₅.tensor
      (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ X₄ ((X₅.tensor (X₆.tensor X₇)).tensor (X₈.tensor (X₉.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      (X₃.tensor X₄) X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv ((X₃.tensor X₄).tensor X₅)
      X₆ (X₇.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (((X₃.tensor X₄).tensor X₅).tensor X₆) X₇ (X₈.tensor
      (X₉.tensor X₁₀))))))))))))))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.id ((((X₃.tensor X₄).tensor X₅).tensor X₆).tensor X₇)).whiskerR (X₈.tensor
      (X₉.tensor X₁₀)))))
abbrev xcLAZ_wd106 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (Word.whiskerL X₁ (Word.whiskerL X₂ (((Word.assoc ((X₃.tensor X₄).tensor X₅) X₆ X₇).comp (Word.id
      (((X₃.tensor X₄).tensor X₅).tensor (X₆.tensor X₇)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (((X₃.tensor X₄).tensor
      X₅).tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (((X₃.tensor X₄).tensor X₅).tensor (X₆.tensor X₇))) (X₈.tensor
      (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc (X₃.tensor X₄) X₅ (X₆.tensor X₇)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₃ (Word.braid X₄ (X₅.tensor (X₆.tensor X₇)))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor
      (X₆.tensor X₇)) X₄))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₄)) (X₈.tensor
      (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assoc (X₃.tensor (X₅.tensor (X₆.tensor X₇))) X₄ (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor
      (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor
      (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv (X₁.tensor (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇))))) X₄ (X₈.tensor (X₉.tensor X₁₀))).comp ((((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))))).whiskerR X₄).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc (X₁.tensor (X₂.tensor
      ((X₅.tensor (X₆.tensor X₇)).tensor X₃))) X₄ (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃)) (X₄.tensor
      (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₂ ((X₅.tensor (X₆.tensor X₇)).tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv ((X₅.tensor (X₆.tensor X₇)).tensor X₃) X₄ (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (((X₅.tensor (X₆.tensor X₇)).tensor
      X₃).tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc (X₅.tensor (X₆.tensor X₇)) X₃ X₄))).whiskerR (X₈.tensor
      (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) (X₃.tensor X₄)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₃.tensor X₄))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL (X₁.tensor (X₂.tensor
      (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.assocInv X₈ X₉ X₁₀)).comp ((Word.assocInv (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor
      (X₃.tensor X₄)))))) (X₈.tensor X₉) X₁₀).comp (((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.braid X₈ X₉)).whiskerR
      X₁₀).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (X₉.tensor X₈) X₁₀).comp ((Word.whiskerL (X₁.tensor (X₂.tensor
      (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.assoc X₉ X₈ X₁₀)).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))
      (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₉.tensor (X₈.tensor X₁₀)))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.assoc X₇ (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) ((X₃.tensor X₄).tensor
      (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor
      (X₆.tensor X₇)).tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇))
      X₃ X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp
      ((Word.whiskerL X₁ (Word.assoc X₂ (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assoc ((X₅.tensor (X₆.tensor X₇)).tensor X₃) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor
      X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀)))).comp ((Word.assocInv (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃))) X₄ (X₉.tensor (X₈.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.braid (X₅.tensor (X₆.tensor X₇)) X₃))).whiskerR X₄).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₃.tensor (X₅.tensor
      (X₆.tensor X₇))))) X₄ (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assocInv (X₃.tensor (X₅.tensor (X₆.tensor X₇))) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₃.tensor (X₅.tensor
      (X₆.tensor X₇))).tensor X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₄)) (X₉.tensor
      (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor X₇)) X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc
      X₁ (X₂.tensor (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor ((X₅.tensor
      (X₆.tensor X₇)).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ ((X₅.tensor (X₆.tensor X₇)).tensor X₄)
      (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc (X₅.tensor (X₆.tensor X₇)) X₄ (X₉.tensor (X₈.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL
      X₁ (Word.assocInv X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₅.tensor
      (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assocInv X₂ X₃ (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.braid (X₂.tensor X₃) (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp
      (((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor X₇) (X₂.tensor X₃))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.assoc X₆ X₇ (X₂.tensor X₃)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor
      X₃)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₂.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv
      X₇ (X₂.tensor (X₃.tensor (X₄.tensor X₉))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor (X₃.tensor
      (X₄.tensor X₉)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉))))) (X₈.tensor X₁₀))).comp
      ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))))) (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉)))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor X₄) X₉))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv
      X₇ (X₂.tensor (X₃.tensor X₄)) X₉)))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor (X₃.tensor
      X₄))) X₉))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))) X₉)).whiskerR (X₈.tensor
      X₁₀)).comp (((Word.whiskerL X₁ (Word.braid (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) X₉)).whiskerR (X₈.tensor X₁₀)).comp ((Word.assoc
      X₁ (X₉.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))))) (X₈.tensor X₁₀)).comp ((Word.whiskerL X₁ (Word.assoc X₉ (X₅.tensor (X₆.tensor
      (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor
      X₄)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) (X₈.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀)))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₈.tensor X₁₀))))))))).comp ((Word.whiskerL X₁
      (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₁₀ X₄)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assocInv X₅ (X₆.tensor X₇) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₉ (X₅.tensor (X₆.tensor
      X₇)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.assocInv X₁ (X₉.tensor (X₅.tensor (X₆.tensor X₇))) (X₂.tensor (X₃.tensor (X₈.tensor
      (X₁₀.tensor X₄))))).comp (((Word.assocInv X₁ X₉ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.braid
      (X₁.tensor X₉) (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assoc X₅ (X₆.tensor X₇) (X₁.tensor X₉)).whiskerR
      (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₁.tensor X₉))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor
      (X₁₀.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor X₉))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor X₉)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      (X₁.tensor X₉) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ X₉ (X₂.tensor
      (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₂ (Word.assocInv X₃ (X₈.tensor X₁₀) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv
      X₂ (X₃.tensor (X₈.tensor X₁₀)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ (X₂.tensor (X₃.tensor
      (X₈.tensor X₁₀))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))
      X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))) X₄))).comp ((Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀)))))) X₄)).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor
      (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))))) X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
      (Word.assocInv X₂ X₃ (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.braid
      (X₂.tensor X₃) (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc
      X₈ X₁₀ (X₂.tensor X₃))))))).whiskerR X₄).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))))))) X₄).comp
      ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))))) X₄)).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))))) X₄))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc
      X₁ (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₉
      (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc
      X₈ (X₁₀.tensor (X₂.tensor X₃)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈
      (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈
      (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor
      X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor X₈)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor X₈))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor
      (X₉.tensor X₈)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₉ X₈)))).whiskerR
      (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid (X₁.tensor X₉) X₈)))).whiskerR (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₁.tensor X₉)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp ((Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₁.tensor X₉))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      (X₈.tensor (X₁.tensor X₉)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor
      X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd107 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor
      X₇))))) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₈.tensor (X₉.tensor
      X₁₀))).comp ((Word.assoc X₁ (X₂.tensor ((X₃.tensor X₄).tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc
      X₂ ((X₃.tensor X₄).tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc (X₃.tensor X₄) (X₅.tensor
      (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ X₄ ((X₅.tensor (X₆.tensor X₇)).tensor (X₈.tensor (X₉.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      (X₃.tensor X₄) X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv ((X₃.tensor X₄).tensor X₅)
      X₆ (X₇.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (((X₃.tensor X₄).tensor X₅).tensor X₆) X₇ (X₈.tensor
      (X₉.tensor X₁₀))))))))))))))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.id (((((X₃.tensor X₄).tensor X₅).tensor X₆).tensor X₇).tensor (X₈.tensor
      (X₉.tensor X₁₀)))).comp (Word.assoc (((X₃.tensor X₄).tensor X₅).tensor X₆) X₇ (X₈.tensor (X₉.tensor X₁₀))))))
abbrev xcLAZ_wd108 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.id ((((X₃.tensor X₄).tensor X₅).tensor X₆).tensor (X₇.tensor
      (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (((X₃.tensor X₄).tensor X₅).tensor X₆) X₇ (X₈.tensor (X₉.tensor
      X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((((X₃.tensor X₄).tensor X₅).tensor X₆).tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁
      (X₂.tensor ((((X₃.tensor X₄).tensor X₅).tensor X₆).tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc ((X₃.tensor
      X₄).tensor X₅) X₆ X₇))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc (X₃.tensor X₄) X₅ (X₆.tensor X₇)))).whiskerR
      (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₅.tensor (X₆.tensor X₇)))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) X₄))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor ((X₃.tensor
      (X₅.tensor (X₆.tensor X₇))).tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor
      X₄) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc (X₃.tensor (X₅.tensor (X₆.tensor X₇))) X₄ (X₈.tensor (X₉.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor
      (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv (X₁.tensor (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))))
      X₄ (X₈.tensor (X₉.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))))).whiskerR X₄).whiskerR (X₈.tensor
      (X₉.tensor X₁₀))).comp ((Word.assoc (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃))) X₄ (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor
      ((X₅.tensor (X₆.tensor X₇)).tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₂ ((X₅.tensor (X₆.tensor X₇)).tensor
      X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv ((X₅.tensor (X₆.tensor X₇)).tensor X₃) X₄ (X₈.tensor
      (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv
      X₁ (X₂.tensor (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc (X₅.tensor
      (X₆.tensor X₇)) X₃ X₄))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) (X₃.tensor X₄)))).whiskerR
      (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₃.tensor X₄))))).whiskerR (X₈.tensor (X₉.tensor
      X₁₀))).comp ((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.assocInv X₈ X₉ X₁₀)).comp ((Word.assocInv (X₁.tensor
      (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (X₈.tensor X₉) X₁₀).comp (((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor
      (X₃.tensor X₄)))))) (Word.braid X₈ X₉)).whiskerR X₁₀).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (X₉.tensor
      X₈) X₁₀).comp ((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.assoc X₉ X₈ X₁₀)).comp ((Word.assoc X₁ (X₂.tensor
      (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor
      X₄)))) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor
      X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      X₅ (X₆.tensor X₇) ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇))
      (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor
      X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) X₃ X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (((X₅.tensor (X₆.tensor X₇)).tensor
      X₃).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄) (X₉.tensor (X₈.tensor
      X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc ((X₅.tensor (X₆.tensor X₇)).tensor X₃) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL
      X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor
      X₇)).tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃))) X₄ (X₉.tensor
      (X₈.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₅.tensor (X₆.tensor X₇)) X₃))).whiskerR X₄).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp
      ((Word.assoc (X₁.tensor (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇))))) X₄ (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₃.tensor (X₅.tensor
      (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₃.tensor (X₅.tensor (X₆.tensor X₇))) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₃.tensor
      (X₅.tensor (X₆.tensor X₇))).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor X₇))
      X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp
      ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assoc X₃ ((X₅.tensor (X₆.tensor X₇)).tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc
      (X₅.tensor (X₆.tensor X₇)) X₄ (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp
      ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assocInv X₂
      X₃ (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.braid (X₂.tensor X₃) (X₅.tensor (X₆.tensor
      X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor X₇) (X₂.tensor X₃))).whiskerR (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₂.tensor X₃)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assoc
      X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor X₃)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor
      (X₂.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor X₃)) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor (X₄.tensor X₉))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor
      (X₄.tensor X₉))))) (X₈.tensor X₁₀))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))))) (X₈.tensor X₁₀)).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉)))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor X₄) X₉))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor X₄)) X₉)))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) X₉))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor
      X₄)))) X₉)).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.braid (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) X₉)).whiskerR (X₈.tensor
      X₁₀)).comp ((Word.assoc X₁ (X₉.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))))) (X₈.tensor X₁₀)).comp ((Word.whiskerL X₁ (Word.assoc
      X₉ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₅ (X₆.tensor (X₇.tensor
      (X₂.tensor (X₃.tensor X₄)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor (X₃.tensor
      X₄))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₈.tensor X₁₀))))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₁₀ X₄)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁
      (Word.whiskerL X₉ (Word.assocInv X₅ (X₆.tensor X₇) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₉ (X₅.tensor
      (X₆.tensor X₇)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.assocInv X₁ (X₉.tensor (X₅.tensor (X₆.tensor X₇))) (X₂.tensor (X₃.tensor
      (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assocInv X₁ X₉ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp
      (((Word.braid (X₁.tensor X₉) (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assoc X₅ (X₆.tensor X₇)
      (X₁.tensor X₉)).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₁.tensor X₉))).whiskerR (X₂.tensor
      (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor X₉))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp
      ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor X₉)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ (X₁.tensor X₉) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc
      X₁ X₉ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor X₁₀) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assocInv X₂ (X₃.tensor (X₈.tensor X₁₀)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉
      (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor (X₂.tensor (X₃.tensor
      (X₈.tensor X₁₀)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))) X₄))).comp
      ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀)))))) X₄)).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor
      (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))))) X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assocInv X₂ X₃ (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
      (Word.braid (X₂.tensor X₃) (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assoc X₈ X₁₀ (X₂.tensor X₃))))))).whiskerR X₄).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor
      X₃))))))) X₄).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))))) X₄)).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))))) X₄))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assoc X₁ (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
      (Word.assoc X₉ (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assoc X₈ (X₁₀.tensor (X₂.tensor X₃)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₈ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₈ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor
      X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor X₈)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor X₈))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor
      (X₉.tensor X₈)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₉ X₈)))).whiskerR
      (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid (X₁.tensor X₉) X₈)))).whiskerR (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₁.tensor X₉)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp ((Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₁.tensor X₉))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      (X₈.tensor (X₁.tensor X₉)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor
      X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd109 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor
      X₇))))) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₈.tensor (X₉.tensor
      X₁₀))).comp ((Word.assoc X₁ (X₂.tensor ((X₃.tensor X₄).tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc
      X₂ ((X₃.tensor X₄).tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc (X₃.tensor X₄) (X₅.tensor
      (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ X₄ ((X₅.tensor (X₆.tensor X₇)).tensor (X₈.tensor (X₉.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      (X₃.tensor X₄) X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv ((X₃.tensor X₄).tensor X₅)
      X₆ (X₇.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))))))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.id ((((X₃.tensor X₄).tensor X₅).tensor X₆).tensor
      (X₇.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp (Word.assoc ((X₃.tensor X₄).tensor X₅) X₆ (X₇.tensor (X₈.tensor (X₉.tensor X₁₀)))))))
abbrev xcLAZ_wd110 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.id (((X₃.tensor X₄).tensor X₅).tensor (X₆.tensor (X₇.tensor
      (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv ((X₃.tensor X₄).tensor X₅) X₆ (X₇.tensor (X₈.tensor (X₉.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (((X₃.tensor X₄).tensor X₅).tensor X₆) X₇ (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL
      X₁ (Word.assocInv X₂ ((((X₃.tensor X₄).tensor X₅).tensor X₆).tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((((X₃.tensor X₄).tensor
      X₅).tensor X₆).tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc ((X₃.tensor X₄).tensor X₅) X₆ X₇))).whiskerR
      (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc (X₃.tensor X₄) X₅ (X₆.tensor X₇)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₅.tensor (X₆.tensor X₇)))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      X₃ (X₅.tensor (X₆.tensor X₇)) X₄))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₄))
      (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc (X₃.tensor (X₅.tensor (X₆.tensor X₇))) X₄ (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇))))
      (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv (X₁.tensor (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇))))) X₄ (X₈.tensor (X₉.tensor X₁₀))).comp
      ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))))).whiskerR X₄).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc (X₁.tensor
      (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃))) X₄ (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃))
      (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₂ ((X₅.tensor (X₆.tensor X₇)).tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv ((X₅.tensor (X₆.tensor X₇)).tensor X₃) X₄ (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (((X₅.tensor (X₆.tensor X₇)).tensor
      X₃).tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc (X₅.tensor (X₆.tensor X₇)) X₃ X₄))).whiskerR (X₈.tensor
      (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) (X₃.tensor X₄)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₃.tensor X₄))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL (X₁.tensor (X₂.tensor
      (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.assocInv X₈ X₉ X₁₀)).comp ((Word.assocInv (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor
      (X₃.tensor X₄)))))) (X₈.tensor X₉) X₁₀).comp (((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.braid X₈ X₉)).whiskerR
      X₁₀).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (X₉.tensor X₈) X₁₀).comp ((Word.whiskerL (X₁.tensor (X₂.tensor
      (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.assoc X₉ X₈ X₁₀)).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))
      (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₉.tensor (X₈.tensor X₁₀)))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.assoc X₇ (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) ((X₃.tensor X₄).tensor
      (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor
      (X₆.tensor X₇)).tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇))
      X₃ X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp
      ((Word.whiskerL X₁ (Word.assoc X₂ (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assoc ((X₅.tensor (X₆.tensor X₇)).tensor X₃) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor
      X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀)))).comp ((Word.assocInv (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃))) X₄ (X₉.tensor (X₈.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.braid (X₅.tensor (X₆.tensor X₇)) X₃))).whiskerR X₄).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₃.tensor (X₅.tensor
      (X₆.tensor X₇))))) X₄ (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assocInv (X₃.tensor (X₅.tensor (X₆.tensor X₇))) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₃.tensor (X₅.tensor
      (X₆.tensor X₇))).tensor X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₄)) (X₉.tensor
      (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor X₇)) X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc
      X₁ (X₂.tensor (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor ((X₅.tensor
      (X₆.tensor X₇)).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ ((X₅.tensor (X₆.tensor X₇)).tensor X₄)
      (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc (X₅.tensor (X₆.tensor X₇)) X₄ (X₉.tensor (X₈.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL
      X₁ (Word.assocInv X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₅.tensor
      (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assocInv X₂ X₃ (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.braid (X₂.tensor X₃) (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp
      (((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor X₇) (X₂.tensor X₃))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.assoc X₆ X₇ (X₂.tensor X₃)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor
      X₃)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₂.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv
      X₇ (X₂.tensor (X₃.tensor (X₄.tensor X₉))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor (X₃.tensor
      (X₄.tensor X₉)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉))))) (X₈.tensor X₁₀))).comp
      ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))))) (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉)))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor X₄) X₉))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv
      X₇ (X₂.tensor (X₃.tensor X₄)) X₉)))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor (X₃.tensor
      X₄))) X₉))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))) X₉)).whiskerR (X₈.tensor
      X₁₀)).comp (((Word.whiskerL X₁ (Word.braid (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) X₉)).whiskerR (X₈.tensor X₁₀)).comp ((Word.assoc
      X₁ (X₉.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))))) (X₈.tensor X₁₀)).comp ((Word.whiskerL X₁ (Word.assoc X₉ (X₅.tensor (X₆.tensor
      (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor
      X₄)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) (X₈.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀)))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₈.tensor X₁₀))))))))).comp ((Word.whiskerL X₁
      (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₁₀ X₄)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assocInv X₅ (X₆.tensor X₇) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₉ (X₅.tensor (X₆.tensor
      X₇)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.assocInv X₁ (X₉.tensor (X₅.tensor (X₆.tensor X₇))) (X₂.tensor (X₃.tensor (X₈.tensor
      (X₁₀.tensor X₄))))).comp (((Word.assocInv X₁ X₉ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.braid
      (X₁.tensor X₉) (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assoc X₅ (X₆.tensor X₇) (X₁.tensor X₉)).whiskerR
      (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₁.tensor X₉))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor
      (X₁₀.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor X₉))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor X₉)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      (X₁.tensor X₉) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ X₉ (X₂.tensor
      (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₂ (Word.assocInv X₃ (X₈.tensor X₁₀) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv
      X₂ (X₃.tensor (X₈.tensor X₁₀)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ (X₂.tensor (X₃.tensor
      (X₈.tensor X₁₀))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))
      X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))) X₄))).comp ((Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀)))))) X₄)).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor
      (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))))) X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉
      (Word.assocInv X₂ X₃ (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.braid
      (X₂.tensor X₃) (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc
      X₈ X₁₀ (X₂.tensor X₃))))))).whiskerR X₄).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))))))) X₄).comp
      ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))))) X₄)).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))))) X₄))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc
      X₁ (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₉
      (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc
      X₈ (X₁₀.tensor (X₂.tensor X₃)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈
      (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈
      (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor
      X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor X₈)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor X₈))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor
      (X₉.tensor X₈)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₉ X₈)))).whiskerR
      (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid (X₁.tensor X₉) X₈)))).whiskerR (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₁.tensor X₉)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp ((Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₁.tensor X₉))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      (X₈.tensor (X₁.tensor X₉)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor
      X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd111 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor
      X₇))))) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₈.tensor (X₉.tensor
      X₁₀))).comp ((Word.assoc X₁ (X₂.tensor ((X₃.tensor X₄).tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc
      X₂ ((X₃.tensor X₄).tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc (X₃.tensor X₄) (X₅.tensor
      (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ X₄ ((X₅.tensor (X₆.tensor X₇)).tensor (X₈.tensor (X₉.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      (X₃.tensor X₄) X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))))))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.id (((X₃.tensor X₄).tensor
      X₅).tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.assoc (X₃.tensor X₄) X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀))))))))
abbrev xcLAZ_wd112 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.id ((X₃.tensor X₄).tensor (X₅.tensor (X₆.tensor (X₇.tensor
      (X₈.tensor (X₉.tensor X₁₀))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₃.tensor X₄) X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor
      X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv ((X₃.tensor X₄).tensor X₅) X₆ (X₇.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assocInv (((X₃.tensor X₄).tensor X₅).tensor X₆) X₇ (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((((X₃.tensor
      X₄).tensor X₅).tensor X₆).tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((((X₃.tensor X₄).tensor X₅).tensor X₆).tensor X₇))
      (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc ((X₃.tensor X₄).tensor X₅) X₆ X₇))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc (X₃.tensor X₄) X₅ (X₆.tensor X₇)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assoc X₃ X₄ (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid
      X₄ (X₅.tensor (X₆.tensor X₇)))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor
      X₇)) X₄))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₄)) (X₈.tensor (X₉.tensor
      X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assoc (X₃.tensor (X₅.tensor (X₆.tensor X₇))) X₄ (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₅.tensor (X₆.tensor
      X₇))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₈.tensor (X₉.tensor
      X₁₀)))).comp ((Word.assocInv (X₁.tensor (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇))))) X₄ (X₈.tensor (X₉.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))))).whiskerR X₄).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor
      X₇)).tensor X₃))) X₄ (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor
      X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₂ ((X₅.tensor (X₆.tensor X₇)).tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assocInv ((X₅.tensor (X₆.tensor X₇)).tensor X₃) X₄ (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (((X₅.tensor (X₆.tensor
      X₇)).tensor X₃).tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄)) (X₈.tensor
      (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc (X₅.tensor (X₆.tensor X₇)) X₃ X₄))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) (X₃.tensor X₄)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assoc X₆ X₇ (X₃.tensor X₄))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor
      (X₃.tensor X₄)))))) (Word.assocInv X₈ X₉ X₁₀)).comp ((Word.assocInv (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (X₈.tensor
      X₉) X₁₀).comp (((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.braid X₈ X₉)).whiskerR X₁₀).comp ((Word.assoc
      (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (X₉.tensor X₈) X₁₀).comp ((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor
      (X₇.tensor (X₃.tensor X₄)))))) (Word.assoc X₉ X₈ X₁₀)).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₉.tensor (X₈.tensor
      X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc
      X₆ (X₇.tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ ((X₃.tensor X₄).tensor (X₉.tensor
      (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor
      (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) X₃ X₄))).whiskerR (X₉.tensor
      (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁
      (Word.assoc X₂ (((X₅.tensor (X₆.tensor X₇)).tensor X₃).tensor X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc ((X₅.tensor
      (X₆.tensor X₇)).tensor X₃) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor X₃) (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv
      (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₃))) X₄ (X₉.tensor (X₈.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₅.tensor
      (X₆.tensor X₇)) X₃))).whiskerR X₄).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))))
      X₄ (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL
      X₁ (Word.assoc X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      (X₃.tensor (X₅.tensor (X₆.tensor X₇))) X₄ (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor
      X₄) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₃.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor X₇)) X₄))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor
      (X₃.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor ((X₅.tensor (X₆.tensor
      X₇)).tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ ((X₅.tensor (X₆.tensor X₇)).tensor X₄) (X₉.tensor
      (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc (X₅.tensor (X₆.tensor X₇)) X₄ (X₉.tensor (X₈.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇))))
      (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assocInv X₂ X₃ (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀)))).comp (((Word.whiskerL X₁ (Word.braid (X₂.tensor X₃) (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL
      X₁ (Word.assoc X₅ (X₆.tensor X₇) (X₂.tensor X₃))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc
      X₆ X₇ (X₂.tensor X₃)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor X₃)))) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₂.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.assoc X₂ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
      (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor
      (X₃.tensor (X₄.tensor X₉))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉))))
      (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉))))) (X₈.tensor X₁₀))).comp ((Word.assocInv
      X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))))) (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉)))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assocInv X₂ (X₃.tensor X₄) X₉))))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor
      (X₃.tensor X₄)) X₉)))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) X₉))).whiskerR
      (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))) X₉)).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL
      X₁ (Word.braid (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) X₉)).whiskerR (X₈.tensor X₁₀)).comp ((Word.assoc X₁ (X₉.tensor (X₅.tensor (X₆.tensor
      (X₇.tensor (X₂.tensor (X₃.tensor X₄)))))) (X₈.tensor X₁₀)).comp ((Word.whiskerL X₁ (Word.assoc X₉ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))))
      (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₈.tensor X₁₀))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₁₀ X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₅ (X₆.tensor X₇)
      (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₉ (X₅.tensor (X₆.tensor X₇)) (X₂.tensor (X₃.tensor (X₈.tensor
      (X₁₀.tensor X₄)))))).comp ((Word.assocInv X₁ (X₉.tensor (X₅.tensor (X₆.tensor X₇))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assocInv
      X₁ X₉ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.braid (X₁.tensor X₉) (X₅.tensor (X₆.tensor X₇))).whiskerR
      (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assoc X₅ (X₆.tensor X₇) (X₁.tensor X₉)).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor
      X₄))))).comp (((Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₁.tensor X₉))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor
      (X₇.tensor (X₁.tensor X₉))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor X₉)) (X₂.tensor
      (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor X₉) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor
      X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ X₉ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor X₁₀) X₄))))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor (X₈.tensor X₁₀)) X₄)))))).comp ((Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv
      X₇ (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))) X₄))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor
      (X₃.tensor (X₈.tensor X₁₀)))))) X₄)).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))))) X₄).comp
      (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₂ X₃ (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.braid (X₂.tensor X₃) (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ X₁₀ (X₂.tensor X₃))))))).whiskerR X₄).comp ((Word.assoc X₅ (X₆.tensor
      (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))))))) X₄).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor
      (X₁₀.tensor (X₂.tensor X₃)))))) X₄)).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))))
      X₄))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))) X₄)))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₉ (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ (X₁₀.tensor (X₂.tensor X₃)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv
      X₁ (X₉.tensor X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor X₈)) (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor X₈))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp
      ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor X₈)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.assocInv X₁ X₉ X₈)))).whiskerR (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.braid (X₁.tensor X₉) X₈)))).whiskerR (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₁.tensor X₉))))
      (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₁.tensor X₉))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp
      ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₁.tensor X₉)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₁.tensor X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
      (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd113 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ ((wR₁Tgt X₃ X₄ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))).comp ((((((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc
      X₄ (X₅.tensor (X₆.tensor X₇)) X₃).whiskerR (X₈.tensor (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₄ (Word.assoc X₅ (X₆.tensor
      X₇) X₃)).whiskerR (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃))).whiskerR
      (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₃))) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₄ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₈.tensor (X₉.tensor X₁₀))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄
      (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ (Word.assocInv
      X₅ (X₆.tensor X₇) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₃.tensor
      (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.braid X₄ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₃.tensor (X₈.tensor (X₉.tensor
      X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc X₅ (X₆.tensor X₇) X₄).whiskerR (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)).whiskerR (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc
      X₆ (X₇.tensor X₄) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      X₄ (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₄ (Word.whiskerL X₃ (Word.assocInv X₈ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₄ (Word.whiskerL X₃ ((Word.braid X₈ X₉).whiskerR X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₄ (Word.whiskerL X₃ (Word.assoc X₉ X₈ X₁₀)))))))))).comp (((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.assocInv X₄ X₃ (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv
      X₇ (X₄.tensor X₃) (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₄.tensor X₃))
      (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₄.tensor X₃))) (X₉.tensor (X₈.tensor X₁₀)))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₄ X₃))).whiskerR (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₄) X₃)).whiskerR (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ ((Word.assocInv X₅ (X₆.tensor (X₇.tensor X₄)) X₃).whiskerR (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.braid (X₅.tensor
      (X₆.tensor (X₇.tensor X₄))) X₃).whiskerR (X₉.tensor (X₈.tensor X₁₀)))))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor
      (X₇.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) (X₉.tensor
      (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) (X₉.tensor (X₈.tensor X₁₀)))))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (((((((Word.whiskerL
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
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))))
abbrev xcLAZ_wd114 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (((((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc X₄ (X₅.tensor (X₆.tensor X₇)) X₃).whiskerR
      (X₈.tensor (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₄ (Word.assoc X₅ (X₆.tensor X₇) X₃)).whiskerR (X₈.tensor (X₉.tensor
      X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃))).whiskerR (X₈.tensor (X₉.tensor X₁₀)))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₃))) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₄ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄
      (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₈.tensor (X₉.tensor X₁₀))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ (Word.whiskerL X₅
      (Word.assocInv X₆ X₇ (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor
      X₇) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₃.tensor (X₈.tensor
      (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.braid X₄ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp
      (((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc X₅ (X₆.tensor X₇) X₄).whiskerR (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ ((Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)).whiskerR (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅
      (X₆.tensor (X₇.tensor X₄)) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor
      X₄) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ (X₃.tensor
      (X₈.tensor (X₉.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₄ (Word.whiskerL
      X₃ (Word.assocInv X₈ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₄ (Word.whiskerL
      X₃ ((Word.braid X₈ X₉).whiskerR X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₄ (Word.whiskerL X₃ (Word.assoc X₉ X₈ X₁₀)))))))))).comp (((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
      (Word.assocInv X₄ X₃ (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₄.tensor
      X₃) (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₄.tensor X₃)) (X₉.tensor (X₈.tensor
      X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₄.tensor X₃))) (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₄ X₃))).whiskerR (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₄) X₃)).whiskerR (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assocInv
      X₅ (X₆.tensor (X₇.tensor X₄)) X₃).whiskerR (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.braid (X₅.tensor (X₆.tensor (X₇.tensor
      X₄))) X₃).whiskerR (X₉.tensor (X₈.tensor X₁₀)))))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor (X₇.tensor X₄))) (X₉.tensor
      (X₈.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (((((((Word.whiskerL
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
abbrev xcLAZ_wd115 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.braid X₃ X₄).whiskerR (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀))))))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₄ X₃ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₄ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₄ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ (Word.assocInv
      X₃ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ ((Word.braid X₃ (X₅.tensor (X₆.tensor
      X₇))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ ((Word.assoc X₅ (X₆.tensor X₇) X₃).whiskerR
      (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ ((Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃)).whiskerR (X₈.tensor (X₉.tensor
      X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₈.tensor (X₉.tensor X₁₀))))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₄ (X₅.tensor (X₆.tensor
      X₇)) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.braid X₄ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₃.tensor
      (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc X₅ (X₆.tensor X₇) X₄).whiskerR (X₃.tensor (X₈.tensor (X₉.tensor
      X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)).whiskerR (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor X₄) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.assoc X₇ X₄ (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₄ (Word.whiskerL X₃ (Word.assocInv X₈ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₄ (Word.whiskerL X₃ ((Word.braid X₈ X₉).whiskerR X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₄ (Word.whiskerL X₃ (Word.assoc X₉ X₈ X₁₀)))))))))).comp (((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₄ X₃ (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assocInv X₇ (X₄.tensor X₃) (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor
      (X₄.tensor X₃)) (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₄.tensor X₃))) (X₉.tensor
      (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₄ X₃))).whiskerR (X₉.tensor (X₈.tensor
      X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₄) X₃)).whiskerR (X₉.tensor (X₈.tensor X₁₀)))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assocInv X₅ (X₆.tensor (X₇.tensor X₄)) X₃).whiskerR (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (((Word.whiskerL X₅ (Word.assocInv X₆ X₇ X₄)).whiskerR X₃).whiskerR (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (((Word.assocInv
      X₅ (X₆.tensor X₇) X₄).whiskerR X₃).whiskerR (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ ((wS₁Tgt (X₅.tensor (X₆.tensor X₇))
      X₄ X₃).whiskerR (X₉.tensor (X₈.tensor X₁₀))))).comp ((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor X₇) X₄)).whiskerR
      (X₉.tensor (X₈.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄))).whiskerR (X₉.tensor (X₈.tensor
      X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor (X₇.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ (X₉.tensor (X₈.tensor X₁₀))))))))).comp (((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv
      X₅ (X₆.tensor X₇) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp
      (Word.whiskerL X₁ ((Word.assocInv X₂ X₃ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ ((Word.braid
      (X₂.tensor X₃) (X₅.tensor (X₆.tensor X₇))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((((((Word.whiskerL X₁ ((Word.assoc X₅ (X₆.tensor X₇)
      (X₂.tensor X₃)).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp (Word.whiskerL X₁ ((Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₂.tensor X₃))).whiskerR (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₂.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.assoc X₂ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (((((((((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv
      X₇ (X₂.tensor (X₃.tensor (X₄.tensor X₉))) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor (X₃.tensor
      (X₄.tensor X₉)))) (X₈.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉))))) (X₈.tensor X₁₀)))).comp
      (Word.whiskerL X₁ ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉))))).whiskerR (X₈.tensor X₁₀)))).comp (Word.whiskerL
      X₁ ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor X₄) X₉)))).whiskerR (X₈.tensor X₁₀)))).comp (Word.whiskerL X₁ ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor X₄)) X₉))).whiskerR (X₈.tensor X₁₀)))).comp (Word.whiskerL X₁ ((Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) X₉)).whiskerR (X₈.tensor X₁₀)))).comp (Word.whiskerL X₁ ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor
      X₄)))) X₉).whiskerR (X₈.tensor X₁₀)))).comp (Word.whiskerL X₁ ((Word.braid (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) X₉).whiskerR (X₈.tensor
      X₁₀)))).comp ((((((Word.whiskerL X₁ (Word.assoc X₉ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) (X₈.tensor X₁₀))).comp (Word.whiskerL X₁
      (Word.whiskerL X₉ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))) (X₈.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.assoc X₇ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀))))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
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
abbrev xcLAZ_wd116 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.braid X₃ X₄).whiskerR (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀))))))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₄ X₃ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₄ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₄ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ (Word.assocInv
      X₃ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ ((Word.braid X₃ (X₅.tensor (X₆.tensor
      X₇))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ ((Word.assoc X₅ (X₆.tensor X₇) X₃).whiskerR
      (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ ((Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃)).whiskerR (X₈.tensor (X₉.tensor
      X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₈.tensor (X₉.tensor X₁₀))))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₄ (X₅.tensor (X₆.tensor
      X₇)) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.braid X₄ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₃.tensor
      (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc X₅ (X₆.tensor X₇) X₄).whiskerR (X₃.tensor (X₈.tensor (X₉.tensor
      X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)).whiskerR (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor X₄) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.assoc X₇ X₄ (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₄ (Word.whiskerL X₃ (Word.assocInv X₈ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₄ (Word.whiskerL X₃ ((Word.braid X₈ X₉).whiskerR X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₄ (Word.whiskerL X₃ (Word.assoc X₉ X₈ X₁₀)))))))))).comp (((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₄ X₃ (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assocInv X₇ (X₄.tensor X₃) (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor
      (X₄.tensor X₃)) (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₄.tensor X₃))) (X₉.tensor
      (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₄ X₃))).whiskerR (X₉.tensor (X₈.tensor
      X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₄) X₃)).whiskerR (X₉.tensor (X₈.tensor X₁₀)))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assocInv X₅ (X₆.tensor (X₇.tensor X₄)) X₃).whiskerR (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (((Word.whiskerL X₅ (Word.assocInv X₆ X₇ X₄)).whiskerR X₃).whiskerR (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (((Word.assocInv
      X₅ (X₆.tensor X₇) X₄).whiskerR X₃).whiskerR (X₉.tensor (X₈.tensor X₁₀))))))
abbrev xcLAZ_wd117 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.braid X₃ X₄).whiskerR (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀))))))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₄ X₃ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₄ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₄ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ (Word.assocInv
      X₃ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ ((Word.braid X₃ (X₅.tensor (X₆.tensor
      X₇))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ ((Word.assoc X₅ (X₆.tensor X₇) X₃).whiskerR
      (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ ((Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃)).whiskerR (X₈.tensor (X₉.tensor
      X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₈.tensor (X₉.tensor X₁₀))))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₄ (X₅.tensor (X₆.tensor
      X₇)) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.braid X₄ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₃.tensor
      (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc X₅ (X₆.tensor X₇) X₄).whiskerR (X₃.tensor (X₈.tensor (X₉.tensor
      X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)).whiskerR (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor X₄) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.assoc X₇ X₄ (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))).comp ((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assocInv X₄ X₃ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₄.tensor
      X₃) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₄.tensor X₃)) (X₈.tensor (X₉.tensor
      X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₄.tensor X₃))) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL
      X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₄.tensor X₃)))) (X₈.tensor (X₉.tensor X₁₀))))).comp (Word.assocInv X₁ (X₂.tensor (X₅.tensor (X₆.tensor
      (X₇.tensor (X₄.tensor X₃))))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((icTgt (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.braid X₄ X₃)))))) (((Word.assocInv X₈ X₉ X₁₀).comp ((Word.braid X₈ X₉).whiskerR X₁₀)).comp (Word.assoc X₉ X₈ X₁₀))).comp (((((((((((((Word.assoc
      X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₉.tensor (X₈.tensor X₁₀))).comp (Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor
      (X₇.tensor (X₃.tensor X₄)))) (X₉.tensor (X₈.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄)))
      (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor
      X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀)))))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₃ X₄ (X₉.tensor (X₈.tensor X₁₀))))))))).comp (((((((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assocInv X₆ X₇
      X₃)).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assocInv X₅ (X₆.tensor X₇) X₃).whiskerR (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.braid (X₅.tensor (X₆.tensor X₇)) X₃).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor X₇) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv
      X₅ (X₆.tensor X₇) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp
      (Word.whiskerL X₁ ((Word.assocInv X₂ X₃ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ ((Word.braid
      (X₂.tensor X₃) (X₅.tensor (X₆.tensor X₇))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((((((Word.whiskerL X₁ ((Word.assoc X₅ (X₆.tensor X₇)
      (X₂.tensor X₃)).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp (Word.whiskerL X₁ ((Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₂.tensor X₃))).whiskerR (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₂.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.assoc X₂ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))))))).comp (((((((((((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv
      X₇ (X₂.tensor (X₃.tensor (X₄.tensor X₉))) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor (X₃.tensor
      (X₄.tensor X₉)))) (X₈.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉))))) (X₈.tensor X₁₀)))).comp
      (Word.whiskerL X₁ ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉))))).whiskerR (X₈.tensor X₁₀)))).comp (Word.whiskerL
      X₁ ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor X₄) X₉)))).whiskerR (X₈.tensor X₁₀)))).comp (Word.whiskerL X₁ ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor X₄)) X₉))).whiskerR (X₈.tensor X₁₀)))).comp (Word.whiskerL X₁ ((Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) X₉)).whiskerR (X₈.tensor X₁₀)))).comp (Word.whiskerL X₁ ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor
      X₄)))) X₉).whiskerR (X₈.tensor X₁₀)))).comp (Word.whiskerL X₁ ((Word.braid (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) X₉).whiskerR (X₈.tensor
      X₁₀)))).comp ((((((Word.whiskerL X₁ (Word.assoc X₉ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) (X₈.tensor X₁₀))).comp (Word.whiskerL X₁
      (Word.whiskerL X₉ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))) (X₈.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.assoc X₇ (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assoc X₂ (X₃.tensor X₄) (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₂ (Word.assoc X₃ X₄ (X₈.tensor X₁₀))))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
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
abbrev xcLAZ_wd118 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.braid X₃ X₄).whiskerR (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀))))))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₄ X₃ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₄ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₄ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ (Word.assocInv
      X₃ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ ((Word.braid X₃ (X₅.tensor (X₆.tensor
      X₇))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ ((Word.assoc X₅ (X₆.tensor X₇) X₃).whiskerR
      (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ ((Word.whiskerL X₅ (Word.assoc X₆ X₇ X₃)).whiskerR (X₈.tensor (X₉.tensor
      X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₈.tensor (X₉.tensor X₁₀))))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₄ (X₅.tensor (X₆.tensor
      X₇)) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.braid X₄ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₃.tensor
      (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc X₅ (X₆.tensor X₇) X₄).whiskerR (X₃.tensor (X₈.tensor (X₉.tensor
      X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)).whiskerR (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor X₄) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.assoc X₇ X₄ (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))).comp ((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assocInv X₄ X₃ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₄.tensor
      X₃) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₄.tensor X₃)) (X₈.tensor (X₉.tensor
      X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₄.tensor X₃))) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL
      X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₄.tensor X₃)))) (X₈.tensor (X₉.tensor X₁₀))))).comp (Word.assocInv X₁ (X₂.tensor (X₅.tensor (X₆.tensor
      (X₇.tensor (X₄.tensor X₃))))) (X₈.tensor (X₉.tensor X₁₀))))
abbrev xcLAZ_wd119 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((((((((((((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₉.tensor
      (X₈.tensor X₁₀))).comp (Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₉.tensor (X₈.tensor X₁₀))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.assoc X₇ (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assoc X₃ X₄ (X₉.tensor (X₈.tensor X₁₀))))))))).comp (((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv
      X₇ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₃) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp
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
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))

end TwoDualizableData
end Cattrace
