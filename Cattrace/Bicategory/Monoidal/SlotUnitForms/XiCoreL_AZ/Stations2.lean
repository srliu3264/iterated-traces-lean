import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_AZ.Defs2

/-!
# The left core `XiCoreL_AZ`: the stations of the chain derivation (2 of 4)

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

abbrev xcLAZ_wd40 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ ((((Word.id (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇))))).comp ((Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇))).comp ((Word.braid X₃ X₄).whiskerR
      (X₅.tensor (X₆.tensor X₇))))).comp (Word.id ((X₄.tensor X₃).tensor (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ ((wS₁Tgt X₄ X₃ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc
      (X₅.tensor (X₆.tensor X₇)) (X₄.tensor X₃) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) ((X₄.tensor
      X₃).tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ ((X₄.tensor X₃).tensor (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₄ X₃ (X₈.tensor (X₉.tensor
      X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) X₄ (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor
      X₇)).tensor X₄) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄)) (X₃.tensor (X₈.tensor
      (X₉.tensor X₁₀)))).comp ((Word.assocInv (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄))) X₃ (X₈.tensor (X₉.tensor X₁₀))).comp ((((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) X₄))).whiskerR X₃).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₄)))).whiskerR X₃).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₄)))))
      X₃ (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₄)))) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL
      X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₄))) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      (X₅.tensor (X₆.tensor (X₇.tensor X₄))) X₃ (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor (X₇.tensor X₄))).tensor
      X₃) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor (X₇.tensor X₄))).tensor X₃)) (X₈.tensor (X₉.tensor X₁₀))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) X₃))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) X₃)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ X₃))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₄.tensor
      X₃))))) (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₄.tensor X₃)))) (X₈.tensor (X₉.tensor X₁₀)))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₄.tensor X₃))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₄.tensor X₃)) (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.assoc X₇ (X₄.tensor X₃) (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assoc X₄ X₃ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₄ (Word.whiskerL X₃ (Word.assocInv X₈ X₉ X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₄ (Word.assocInv X₃ (X₈.tensor X₉) X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assocInv X₄ (X₃.tensor (X₈.tensor X₉)) X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇
      (X₄.tensor (X₃.tensor (X₈.tensor X₉))) X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₄.tensor (X₃.tensor
      (X₈.tensor X₉)))) X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₄.tensor (X₃.tensor (X₈.tensor X₉))))) X₁₀))).comp
      ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₄.tensor (X₃.tensor (X₈.tensor X₉)))))) X₁₀)).comp ((Word.assocInv X₁ (X₂.tensor (X₅.tensor
      (X₆.tensor (X₇.tensor (X₄.tensor (X₃.tensor (X₈.tensor X₉))))))) X₁₀).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₄ (Word.whiskerL X₃ (Word.braid X₈ X₉)))))))).whiskerR X₁₀).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₄.tensor
      (X₃.tensor (X₉.tensor X₈))))))) X₁₀).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₄.tensor (X₃.tensor (X₉.tensor X₈)))))) X₁₀)).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₄.tensor (X₃.tensor (X₉.tensor X₈))))) X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₄.tensor (X₃.tensor (X₉.tensor X₈)))) X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.assoc X₇ (X₄.tensor (X₃.tensor (X₉.tensor X₈))) X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assoc X₄ (X₃.tensor (X₉.tensor X₈)) X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₄ (Word.assoc X₃ (X₉.tensor X₈) X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₄ (Word.whiskerL X₃ (Word.assoc X₉ X₈ X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assocInv X₄ X₃ (X₉.tensor (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇
      (X₄.tensor X₃) (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₄.tensor X₃)) (X₉.tensor
      (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₄.tensor X₃))) (X₉.tensor (X₈.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₄.tensor X₃)))) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (X₅.tensor
      (X₆.tensor (X₇.tensor (X₄.tensor X₃))))) (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv
      X₇ X₄ X₃))))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₄) X₃)))).whiskerR
      (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₄)) X₃))).whiskerR (X₉.tensor (X₈.tensor
      X₁₀))).comp ((Word.assoc X₁ (X₂.tensor ((X₅.tensor (X₆.tensor (X₇.tensor X₄))).tensor X₃)) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc
      X₂ ((X₅.tensor (X₆.tensor (X₇.tensor X₄))).tensor X₃) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc (X₅.tensor (X₆.tensor
      (X₇.tensor X₄))) X₃ (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) (X₃.tensor (X₉.tensor
      (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) (X₃.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ (X₃.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₃.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₃.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor
      (X₆.tensor X₇)) X₄ (X₃.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv ((X₅.tensor (X₆.tensor X₇)).tensor X₄)
      X₃ (X₉.tensor (X₈.tensor X₁₀))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd41 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ ((((Word.id (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇))))).comp ((Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇))).comp ((Word.braid X₃ X₄).whiskerR
      (X₅.tensor (X₆.tensor X₇))))).comp (Word.id ((X₄.tensor X₃).tensor (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ ((Word.braid (X₄.tensor X₃) (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assoc (X₅.tensor (X₆.tensor X₇)) (X₄.tensor X₃) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor
      X₇) ((X₄.tensor X₃).tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ ((X₄.tensor X₃).tensor
      (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₄ X₃ (X₈.tensor
      (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) X₄ (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor
      X₇)).tensor X₄) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄)) (X₃.tensor (X₈.tensor
      (X₉.tensor X₁₀)))).comp ((Word.assocInv (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄))) X₃ (X₈.tensor (X₉.tensor X₁₀))).comp ((((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) X₄))).whiskerR X₃).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₄)))).whiskerR X₃).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₄)))))
      X₃ (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₄)))) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL
      X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₄))) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      (X₅.tensor (X₆.tensor (X₇.tensor X₄))) X₃ (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor (X₇.tensor X₄))).tensor
      X₃) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor (X₇.tensor X₄))).tensor X₃)) (X₈.tensor (X₉.tensor X₁₀))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) X₃))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) X₃)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ X₃))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₄.tensor
      X₃))))) (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₄.tensor X₃)))) (X₈.tensor (X₉.tensor X₁₀)))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₄.tensor X₃))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₄.tensor X₃)) (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.assoc X₇ (X₄.tensor X₃) (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assoc X₄ X₃ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₄ (Word.whiskerL X₃ (Word.assocInv X₈ X₉ X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₄ (Word.assocInv X₃ (X₈.tensor X₉) X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assocInv X₄ (X₃.tensor (X₈.tensor X₉)) X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇
      (X₄.tensor (X₃.tensor (X₈.tensor X₉))) X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₄.tensor (X₃.tensor
      (X₈.tensor X₉)))) X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₄.tensor (X₃.tensor (X₈.tensor X₉))))) X₁₀))).comp
      ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₄.tensor (X₃.tensor (X₈.tensor X₉)))))) X₁₀)).comp ((Word.assocInv X₁ (X₂.tensor (X₅.tensor
      (X₆.tensor (X₇.tensor (X₄.tensor (X₃.tensor (X₈.tensor X₉))))))) X₁₀).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₄ (Word.whiskerL X₃ (Word.braid X₈ X₉)))))))).whiskerR X₁₀).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₄.tensor
      (X₃.tensor (X₉.tensor X₈))))))) X₁₀).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₄.tensor (X₃.tensor (X₉.tensor X₈)))))) X₁₀)).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₄.tensor (X₃.tensor (X₉.tensor X₈))))) X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₄.tensor (X₃.tensor (X₉.tensor X₈)))) X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.assoc X₇ (X₄.tensor (X₃.tensor (X₉.tensor X₈))) X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assoc X₄ (X₃.tensor (X₉.tensor X₈)) X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₄ (Word.assoc X₃ (X₉.tensor X₈) X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₄ (Word.whiskerL X₃ (Word.assoc X₉ X₈ X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assocInv X₄ X₃ (X₉.tensor (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇
      (X₄.tensor X₃) (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₄.tensor X₃)) (X₉.tensor
      (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₄.tensor X₃))) (X₉.tensor (X₈.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₄.tensor X₃)))) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (X₅.tensor
      (X₆.tensor (X₇.tensor (X₄.tensor X₃))))) (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv
      X₇ X₄ X₃))))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₄) X₃)))).whiskerR
      (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₄)) X₃))).whiskerR (X₉.tensor (X₈.tensor
      X₁₀))).comp ((Word.assoc X₁ (X₂.tensor ((X₅.tensor (X₆.tensor (X₇.tensor X₄))).tensor X₃)) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc
      X₂ ((X₅.tensor (X₆.tensor (X₇.tensor X₄))).tensor X₃) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc (X₅.tensor (X₆.tensor
      (X₇.tensor X₄))) X₃ (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) (X₃.tensor (X₉.tensor
      (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) (X₃.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ (X₃.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₃.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₃.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor
      (X₆.tensor X₇)) X₄ (X₃.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv ((X₅.tensor (X₆.tensor X₇)).tensor X₄)
      X₃ (X₉.tensor (X₈.tensor X₁₀))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ ((wS₁Tgt (X₅.tensor
      (X₆.tensor X₇)) X₄ X₃).whiskerR (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ ((X₅.tensor (X₆.tensor X₇)).tensor
      X₄) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc (X₅.tensor (X₆.tensor X₇)) X₄ (X₉.tensor (X₈.tensor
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
      (X₂.tensor (X₃.tensor X₄)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd42 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ ((Word.braid X₄ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ ((Word.assoc X₅ (X₆.tensor X₇) X₄).whiskerR (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.whiskerL X₃ ((Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)).whiskerR (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₃ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅
      (Word.assoc X₆ (X₇.tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆
      X₇ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.braid X₃ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL
      X₁ (Word.whiskerL X₂ ((Word.assoc X₅ (X₆.tensor X₇) X₃).whiskerR (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₃)).whiskerR (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor
      X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))))))).comp
      ((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₃ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₃.tensor X₄) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor
      (X₇.tensor (X₃.tensor X₄)))) (X₈.tensor (X₉.tensor X₁₀))))).comp (Word.assocInv X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₈.tensor
      (X₉.tensor X₁₀))))).comp (((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (((Word.assocInv X₈ X₉ X₁₀).comp ((Word.braid
      X₈ X₉).whiskerR X₁₀)).comp (Word.assoc X₉ X₈ X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid
      X₃ X₄)))))).whiskerR (X₉.tensor (X₈.tensor X₁₀)))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₄ X₃))))).whiskerR
      (X₉.tensor (X₈.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₄) X₃)))).whiskerR (X₉.tensor (X₈.tensor
      X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₄)) X₃))).whiskerR (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.assoc
      X₁ (X₂.tensor ((X₅.tensor (X₆.tensor (X₇.tensor X₄))).tensor X₃)) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ ((X₅.tensor (X₆.tensor
      (X₇.tensor X₄))).tensor X₃) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc (X₅.tensor (X₆.tensor (X₇.tensor X₄))) X₃
      (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) (X₃.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) (X₃.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ (X₃.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₃.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇)
      (X₄.tensor (X₃.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) X₄ (X₃.tensor (X₉.tensor
      (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv ((X₅.tensor (X₆.tensor X₇)).tensor X₄) X₃ (X₉.tensor (X₈.tensor X₁₀))))))))))))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ ((wS₁Tgt (X₅.tensor (X₆.tensor X₇)) X₄ X₃).whiskerR (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL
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
      (X₂.tensor (X₃.tensor X₄)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd43 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := xcLAZ_Wend X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀
abbrev xcLAZ_wd44 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor
      X₇))))) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₅.tensor (X₆.tensor X₇)))))).whiskerR (X₈.tensor
      (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor X₇) X₄)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc
      X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₄))))) (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor (X₅.tensor
      (X₆.tensor (X₇.tensor X₄)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor (X₇.tensor X₄)))
      (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) (X₈.tensor (X₉.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇)))
      (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) X₃))).whiskerR (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₃)))).whiskerR (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₃)))) (X₄.tensor
      (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₃))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₈ X₉ X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.assocInv X₄ (X₈.tensor X₉) X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assocInv X₃ (X₄.tensor (X₈.tensor X₉)) X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.assocInv X₇ (X₃.tensor (X₄.tensor (X₈.tensor X₉))) X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor
      (X₃.tensor (X₄.tensor (X₈.tensor X₉)))) X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor
      X₉))))) X₁₀))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor X₉)))))) X₁₀)).comp ((Word.assocInv
      X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor X₉))))))) X₁₀).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.braid X₈ X₉)))))))).whiskerR X₁₀).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor
      (X₆.tensor (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₈))))))) X₁₀).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₈)))))) X₁₀)).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₈))))) X₁₀))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₈)))) X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₃.tensor (X₄.tensor (X₉.tensor X₈))) X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₃ (X₄.tensor (X₉.tensor X₈)) X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.assoc X₄ (X₉.tensor X₈) X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈ X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assocInv X₃ X₄ (X₉.tensor (X₈.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv
      X₇ (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))))))))))))))))))))))))))))))))))))))))))))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.id ((X₇.tensor (X₃.tensor X₄)).tensor (X₉.tensor (X₈.tensor X₁₀))))))))
abbrev xcLAZ_wd45 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ ((Word.assoc X₇ (X₃.tensor
      X₄) (X₉.tensor (X₈.tensor X₁₀))).comp (Word.id (X₇.tensor ((X₃.tensor X₄).tensor (X₉.tensor (X₈.tensor X₁₀)))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₃ X₄ (X₉.tensor (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp
      ((Word.assocInv X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₃)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.whiskerL X₅ (Word.assocInv X₆ X₇ X₃)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      X₅ (X₆.tensor X₇) X₃))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₅.tensor (X₆.tensor X₇))
      X₃))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assocInv X₂ X₃ (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.braid (X₂.tensor X₃) (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp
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
      (X₂.tensor (X₃.tensor X₄))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd46 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor
      X₇))))) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₅.tensor (X₆.tensor X₇)))))).whiskerR (X₈.tensor
      (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor X₇) X₄)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc
      X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₄))))) (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor (X₅.tensor
      (X₆.tensor (X₇.tensor X₄)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor (X₇.tensor X₄)))
      (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) (X₈.tensor (X₉.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇)))
      (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) X₃))).whiskerR (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₃)))).whiskerR (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₃)))) (X₄.tensor
      (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₃))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₈ X₉ X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.assocInv X₄ (X₈.tensor X₉) X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assocInv X₃ (X₄.tensor (X₈.tensor X₉)) X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.assocInv X₇ (X₃.tensor (X₄.tensor (X₈.tensor X₉))) X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor
      (X₃.tensor (X₄.tensor (X₈.tensor X₉)))) X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor
      X₉))))) X₁₀))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor X₉)))))) X₁₀)).comp ((Word.assocInv
      X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor X₉))))))) X₁₀).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.braid X₈ X₉)))))))).whiskerR X₁₀).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor
      (X₆.tensor (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₈))))))) X₁₀).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₈)))))) X₁₀)).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₈))))) X₁₀))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₈)))) X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₃.tensor (X₄.tensor (X₉.tensor X₈))) X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₃ (X₄.tensor (X₉.tensor X₈)) X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.assoc X₄ (X₉.tensor X₈) X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈ X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assocInv X₃ X₄ (X₉.tensor (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.assocInv X₇ (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor
      (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀))))))))))))))))))))))))))))))))))))))))))))))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
      (Word.id ((X₆.tensor (X₇.tensor (X₃.tensor X₄))).tensor (X₉.tensor (X₈.tensor X₁₀)))))))
abbrev xcLAZ_wd47 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ ((Word.assoc X₆ (X₇.tensor (X₃.tensor X₄)) (X₉.tensor
      (X₈.tensor X₁₀))).comp (Word.id (X₆.tensor ((X₇.tensor (X₃.tensor X₄)).tensor (X₉.tensor (X₈.tensor X₁₀))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₃ X₄ (X₉.tensor (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assocInv X₇ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor
      X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv
      X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₃)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
      (Word.assocInv X₆ X₇ X₃)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇)
      X₃))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₅.tensor (X₆.tensor X₇)) X₃))).whiskerR (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assocInv X₂ X₃ (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp
      (((Word.whiskerL X₁ (Word.braid (X₂.tensor X₃) (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assoc
      X₅ (X₆.tensor X₇) (X₂.tensor X₃))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₂.tensor
      X₃)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor X₃)))) (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₂.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL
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
      (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd48 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor
      X₇))))) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₅.tensor (X₆.tensor X₇)))))).whiskerR (X₈.tensor
      (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor X₇) X₄)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc
      X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₄))))) (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor (X₅.tensor
      (X₆.tensor (X₇.tensor X₄)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor (X₇.tensor X₄)))
      (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) (X₈.tensor (X₉.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇)))
      (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) X₃))).whiskerR (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₃)))).whiskerR (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₃)))) (X₄.tensor
      (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₃))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₈ X₉ X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.assocInv X₄ (X₈.tensor X₉) X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assocInv X₃ (X₄.tensor (X₈.tensor X₉)) X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.assocInv X₇ (X₃.tensor (X₄.tensor (X₈.tensor X₉))) X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor
      (X₃.tensor (X₄.tensor (X₈.tensor X₉)))) X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor
      X₉))))) X₁₀))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor X₉)))))) X₁₀)).comp ((Word.assocInv
      X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor X₉))))))) X₁₀).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.braid X₈ X₉)))))))).whiskerR X₁₀).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor
      (X₆.tensor (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₈))))))) X₁₀).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₈)))))) X₁₀)).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₈))))) X₁₀))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₈)))) X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₃.tensor (X₄.tensor (X₉.tensor X₈))) X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₃ (X₄.tensor (X₉.tensor X₈)) X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.assoc X₄ (X₉.tensor X₈) X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈ X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assocInv X₃ X₄ (X₉.tensor (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.assocInv X₇ (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor
      (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₉.tensor
      (X₈.tensor X₁₀))))))))))))))))))))))))))))))))))))))))))))))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.id ((X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor
      X₄)))).tensor (X₉.tensor (X₈.tensor X₁₀))))))
abbrev xcLAZ_wd49 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₉.tensor
      (X₈.tensor X₁₀))).comp (Word.id (X₅.tensor ((X₆.tensor (X₇.tensor (X₃.tensor X₄))).tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.assoc X₇ (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assoc X₃ X₄ (X₉.tensor (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv
      X₇ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₃) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor (X₅.tensor
      (X₆.tensor (X₇.tensor X₃)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ X₃)))).whiskerR
      (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) X₃))).whiskerR (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₅.tensor (X₆.tensor X₇)) X₃))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp
      (((Word.whiskerL X₁ (Word.assocInv X₂ X₃ (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.braid
      (X₂.tensor X₃) (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor X₇) (X₂.tensor
      X₃))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₂.tensor X₃)))).whiskerR (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor X₃)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL
      X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₂.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆
      (X₇.tensor (X₂.tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₂.tensor
      X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₂ X₃ (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv
      X₄ X₉ (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor
      X₉) (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor (X₄.tensor X₉)) (X₈.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor (X₄.tensor X₉))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor
      (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor X₉))))) (X₈.tensor X₁₀))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor (X₄.tensor
      X₉)))))) (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ X₉)))))).whiskerR
      (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ (X₃.tensor X₄) X₉))))).whiskerR (X₈.tensor
      X₁₀)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor (X₃.tensor X₄)) X₉)))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) X₉))).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor
      (X₇.tensor (X₂.tensor (X₃.tensor X₄)))) X₉)).whiskerR (X₈.tensor X₁₀)).comp (((Word.whiskerL X₁ (Word.braid (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor
      X₄))))) X₉)).whiskerR (X₈.tensor X₁₀)).comp ((Word.assoc X₁ (X₉.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))))) (X₈.tensor X₁₀)).comp
      ((Word.whiskerL X₁ (Word.assoc X₉ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄))))) (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₉ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₂.tensor (X₃.tensor X₄)))) (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assoc
      X₆ (X₇.tensor (X₂.tensor (X₃.tensor X₄))) (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      (X₂.tensor (X₃.tensor X₄)) (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc
      X₂ (X₃.tensor X₄) (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂
      (Word.assoc X₃ X₄ (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₂
      (Word.whiskerL X₃ (Word.braid X₄ (X₈.tensor X₁₀))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.assoc X₈ X₁₀ X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₂.tensor (X₃.tensor
      (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₅ (X₆.tensor X₇) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor
      X₄))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₉ (X₅.tensor (X₆.tensor X₇)) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))).comp ((Word.assocInv
      X₁ (X₉.tensor (X₅.tensor (X₆.tensor X₇))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.assocInv X₁ X₉ (X₅.tensor (X₆.tensor X₇))).whiskerR
      (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.braid (X₁.tensor X₉) (X₅.tensor (X₆.tensor X₇))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor
      (X₁₀.tensor X₄))))).comp (((Word.assoc X₅ (X₆.tensor X₇) (X₁.tensor X₉)).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp (((Word.whiskerL
      X₅ (Word.assoc X₆ X₇ (X₁.tensor X₉))).whiskerR (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor
      X₉))) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor X₉)) (X₂.tensor (X₃.tensor (X₈.tensor
      (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor X₉) (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ X₉ (X₂.tensor (X₃.tensor (X₈.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₈ X₁₀ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₃ (X₈.tensor X₁₀) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₂ (X₃.tensor (X₈.tensor X₁₀)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₉ (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assocInv X₁ (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor
      (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))) X₄))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor
      X₁₀)))))) X₄)).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor (X₂.tensor (X₃.tensor (X₈.tensor X₁₀))))))) X₄).comp (((Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assocInv X₂ X₃ (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.braid (X₂.tensor X₃) (X₈.tensor X₁₀))))))).whiskerR X₄).comp (((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ X₁₀ (X₂.tensor X₃))))))).whiskerR X₄).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor
      (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))))))) X₄).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor
      (X₂.tensor X₃)))))) X₄)).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))))) X₄))).comp
      ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ (X₉.tensor (X₈.tensor (X₁₀.tensor (X₂.tensor X₃)))) X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₉ (X₈.tensor (X₁₀.tensor (X₂.tensor X₃))) X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.whiskerL X₉ (Word.assoc X₈ (X₁₀.tensor (X₂.tensor X₃)) X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.assoc X₁₀ (X₂.tensor X₃) X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₉ (Word.whiskerL X₈ (Word.whiskerL X₁₀ (Word.assoc X₂ X₃ X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.assocInv X₉ X₈ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₉.tensor
      X₈) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₉.tensor X₈)) (X₁₀.tensor (X₂.tensor
      (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₉.tensor X₈))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.assocInv
      X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₉.tensor X₈)))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
      (Word.assocInv X₁ X₉ X₈)))).whiskerR (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid (X₁.tensor
      X₉) X₈)))).whiskerR (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₁.tensor X₉)))) (X₁₀.tensor (X₂.tensor
      (X₃.tensor X₄)))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₁.tensor X₉))) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₁.tensor X₉)) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assoc X₈ (X₁.tensor X₉) (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈
      (Word.assoc X₁ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd50 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor
      X₇))))) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₅.tensor (X₆.tensor X₇)))))).whiskerR (X₈.tensor
      (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor X₇) X₄)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc
      X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₄))))) (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor (X₅.tensor
      (X₆.tensor (X₇.tensor X₄)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor (X₇.tensor X₄)))
      (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) (X₈.tensor (X₉.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇)))
      (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) X₃))).whiskerR (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₃)))).whiskerR (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₃)))) (X₄.tensor
      (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₃))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₈ X₉ X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.assocInv X₄ (X₈.tensor X₉) X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assocInv X₃ (X₄.tensor (X₈.tensor X₉)) X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.assocInv X₇ (X₃.tensor (X₄.tensor (X₈.tensor X₉))) X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor
      (X₃.tensor (X₄.tensor (X₈.tensor X₉)))) X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor
      X₉))))) X₁₀))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor X₉)))))) X₁₀)).comp ((Word.assocInv
      X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor X₉))))))) X₁₀).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.braid X₈ X₉)))))))).whiskerR X₁₀).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor
      (X₆.tensor (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₈))))))) X₁₀).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₈)))))) X₁₀)).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₈))))) X₁₀))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₈)))) X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₃.tensor (X₄.tensor (X₉.tensor X₈))) X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₃ (X₄.tensor (X₉.tensor X₈)) X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.assoc X₄ (X₉.tensor X₈) X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈ X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assocInv X₃ X₄ (X₉.tensor (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.assocInv X₇ (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor
      (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₉.tensor
      (X₈.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₉.tensor (X₈.tensor X₁₀))))))))))))))))))))))))))))))))))))))))))))))))))))).comp (Word.whiskerL
      X₁ (Word.id ((X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))).tensor (X₉.tensor (X₈.tensor X₁₀)))))
abbrev xcLAZ_wd51 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (Word.whiskerL X₁ ((Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₉.tensor (X₈.tensor
      X₁₀))).comp (Word.id (X₂.tensor ((X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))).tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc
      X₆ (X₇.tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc
      X₃ X₄ (X₉.tensor (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₃ (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₃))))
      (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ X₃)))).whiskerR (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) X₃))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₅.tensor (X₆.tensor X₇)) X₃))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL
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
      (X₂.tensor (X₃.tensor X₄)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd52 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor
      X₇))))) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₅.tensor (X₆.tensor X₇)))))).whiskerR (X₈.tensor
      (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor X₇) X₄)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc
      X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₄))))) (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor (X₅.tensor
      (X₆.tensor (X₇.tensor X₄)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor (X₇.tensor X₄)))
      (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) (X₈.tensor (X₉.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇)))
      (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) X₃))).whiskerR (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₃)))).whiskerR (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₃)))) (X₄.tensor
      (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₃))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₈ X₉ X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.assocInv X₄ (X₈.tensor X₉) X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assocInv X₃ (X₄.tensor (X₈.tensor X₉)) X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.assocInv X₇ (X₃.tensor (X₄.tensor (X₈.tensor X₉))) X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor
      (X₃.tensor (X₄.tensor (X₈.tensor X₉)))) X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor
      X₉))))) X₁₀))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor X₉)))))) X₁₀)).comp ((Word.assocInv
      X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor (X₄.tensor (X₈.tensor X₉))))))) X₁₀).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.braid X₈ X₉)))))))).whiskerR X₁₀).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor
      (X₆.tensor (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₈))))))) X₁₀).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₈)))))) X₁₀)).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₈))))) X₁₀))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₈)))) X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₃.tensor (X₄.tensor (X₉.tensor X₈))) X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₃ (X₄.tensor (X₉.tensor X₈)) X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.assoc X₄ (X₉.tensor X₈) X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assoc X₉ X₈ X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assocInv X₃ X₄ (X₉.tensor (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.assocInv X₇ (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor
      (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₉.tensor
      (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₉.tensor (X₈.tensor X₁₀)))).comp (Word.assocInv
      X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₉.tensor (X₈.tensor X₁₀))))))))))))))))))))))))))))))))))))))))))))))))))))).comp (Word.id
      ((X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))).tensor (X₉.tensor (X₈.tensor X₁₀))))
abbrev xcLAZ_wd53 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₉.tensor (X₈.tensor
      X₁₀))).comp (Word.id (X₁.tensor ((X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))).tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL
      X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅
      (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor
      (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₃.tensor X₄)
      (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₃ X₄ (X₉.tensor
      (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₃ (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₃))))
      (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ X₃)))).whiskerR (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) X₃))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₅.tensor (X₆.tensor X₇)) X₃))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL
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
      (X₂.tensor (X₃.tensor X₄))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd54 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor
      X₇))))) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₅.tensor (X₆.tensor X₇)))))).whiskerR (X₈.tensor
      (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor X₇) X₄)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc
      X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₄))))) (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor (X₅.tensor
      (X₆.tensor (X₇.tensor X₄)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor (X₇.tensor X₄)))
      (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) (X₈.tensor (X₉.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇)))
      (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) X₃))).whiskerR (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₃)))).whiskerR (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₃)))) (X₄.tensor
      (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₃))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assocInv X₃ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.assocInv X₇ (X₃.tensor X₄) (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor
      (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₈.tensor
      (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₈.tensor (X₉.tensor X₁₀)))).comp (Word.assocInv
      X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₈.tensor (X₉.tensor X₁₀)))))))))))))))))))))))))))))))))))).comp ((Word.id ((X₁.tensor
      (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))).tensor (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₃ X₄)))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))).comp ((icTgt (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₄ X₃)))))) (((Word.assocInv X₈ X₉ X₁₀).comp ((Word.braid X₈ X₉).whiskerR X₁₀)).comp (Word.assoc X₉ X₈
      X₁₀))).comp ((Word.id ((X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))).tensor (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.assoc X₁
      (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor
      (X₃.tensor X₄)))) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₉.tensor
      (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₃ X₄ (X₉.tensor (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor
      X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₃)))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ X₃)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      X₅ (X₆.tensor X₇) X₃))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₅.tensor (X₆.tensor X₇))
      X₃))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assocInv X₂ X₃ (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.braid (X₂.tensor X₃) (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp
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
      (X₂.tensor (X₃.tensor X₄)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd55 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor
      X₇))))) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₅.tensor (X₆.tensor X₇)))))).whiskerR (X₈.tensor
      (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor X₇) X₄)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc
      X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₄))))) (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor (X₅.tensor
      (X₆.tensor (X₇.tensor X₄)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor (X₇.tensor X₄)))
      (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) (X₈.tensor (X₉.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇)))
      (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) X₃))).whiskerR (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₃)))).whiskerR (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₃)))) (X₄.tensor
      (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₃))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assocInv X₃ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.assocInv X₇ (X₃.tensor X₄) (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor
      (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₈.tensor
      (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₈.tensor (X₉.tensor X₁₀)))).comp (Word.assocInv
      X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₈.tensor (X₉.tensor X₁₀)))))))))))))))))))))))))))))))))))).comp ((Word.id ((X₁.tensor
      (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))).tensor (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₃ X₄)))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))
abbrev xcLAZ_wd56 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (Word.id ((X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))).tensor (X₉.tensor
      (X₈.tensor X₁₀)))).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁
      (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor
      (X₇.tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₃.tensor
      X₄)) (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₃.tensor X₄) (X₉.tensor
      (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₃ X₄ (X₉.tensor (X₈.tensor
      X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₃ (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁
      (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor
      (X₆.tensor (X₇.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₃)))) (X₄.tensor
      (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ X₃)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) X₃))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.braid (X₅.tensor (X₆.tensor X₇)) X₃))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.assocInv
      X₂ X₃ (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.braid (X₂.tensor X₃) (X₅.tensor (X₆.tensor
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
      (X₂.tensor (X₃.tensor X₄)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd57 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor
      X₇))))) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₅.tensor (X₆.tensor X₇)))))).whiskerR (X₈.tensor
      (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor X₇) X₄)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc
      X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₄))))) (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor (X₅.tensor
      (X₆.tensor (X₇.tensor X₄)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor (X₇.tensor X₄)))
      (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) (X₈.tensor (X₉.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇)))
      (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) X₃))).whiskerR (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₃)))).whiskerR (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₃)))) (X₄.tensor
      (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₃))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assocInv X₃ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.assocInv X₇ (X₃.tensor X₄) (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor
      (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₈.tensor
      (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₈.tensor (X₉.tensor X₁₀)))).comp (Word.assocInv
      X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₈.tensor (X₉.tensor X₁₀)))))))))))))))))))))))))))))))))))).comp ((Word.id ((X₁.tensor
      (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))).tensor (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.id (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor
      (X₇.tensor (X₃.tensor X₄))))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.id (X₃.tensor X₄))))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((((Word.id (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor
      X₄))))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (((Word.assocInv
      X₈ X₉ X₁₀).comp ((Word.braid X₈ X₉).whiskerR X₁₀)).comp (Word.assoc X₉ X₈ X₁₀))).comp (Word.id ((X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor
      X₄)))))).tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₉.tensor (X₈.tensor
      X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc
      X₆ (X₇.tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc
      X₃ X₄ (X₉.tensor (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₃ (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₃))))
      (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ X₃)))).whiskerR (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) X₃))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₅.tensor (X₆.tensor X₇)) X₃))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL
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
      (X₂.tensor (X₃.tensor X₄)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd58 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor
      X₇))))) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₅.tensor (X₆.tensor X₇)))))).whiskerR (X₈.tensor
      (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor X₇) X₄)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc
      X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₄))))) (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor (X₅.tensor
      (X₆.tensor (X₇.tensor X₄)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor (X₇.tensor X₄)))
      (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) (X₈.tensor (X₉.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇)))
      (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) X₃))).whiskerR (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₃)))).whiskerR (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₃)))) (X₄.tensor
      (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₃))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assocInv X₃ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.assocInv X₇ (X₃.tensor X₄) (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor
      (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₈.tensor
      (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₈.tensor (X₉.tensor X₁₀)))).comp (Word.assocInv
      X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₈.tensor (X₉.tensor X₁₀)))))))))))))))))))))))))))))))))))).comp ((Word.id ((X₁.tensor
      (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))).tensor (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.id (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor
      (X₇.tensor (X₃.tensor X₄))))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))
abbrev xcLAZ_wd59 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (((Word.id (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))))).whiskerR (X₈.tensor
      (X₉.tensor X₁₀))).comp ((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (((Word.assocInv X₈ X₉ X₁₀).comp ((Word.braid
      X₈ X₉).whiskerR X₁₀)).comp (Word.assoc X₉ X₈ X₁₀))).comp (Word.id ((X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))).tensor (X₉.tensor
      (X₈.tensor X₁₀)))))).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL
      X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅
      (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor
      (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₃.tensor X₄)
      (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₃ X₄ (X₉.tensor
      (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₃ (X₄.tensor (X₉.tensor (X₈.tensor
      X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₃))))
      (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ X₃)))).whiskerR (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) X₃))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₅.tensor (X₆.tensor X₇)) X₃))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL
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
      (X₂.tensor (X₃.tensor X₄)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd60 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor
      X₇))))) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.braid X₄ (X₅.tensor (X₆.tensor X₇)))))).whiskerR (X₈.tensor
      (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor X₇) X₄)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc
      X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₄))))) (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₃.tensor (X₅.tensor
      (X₆.tensor (X₇.tensor X₄)))) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₃ (X₅.tensor (X₆.tensor (X₇.tensor X₄)))
      (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) (X₈.tensor (X₉.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) (X₈.tensor (X₉.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      X₃ (X₅.tensor (X₆.tensor X₇)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₅.tensor (X₆.tensor X₇)))
      (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₅.tensor (X₆.tensor X₇)))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid X₃ (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) X₃))).whiskerR (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₃)))).whiskerR (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₃)))) (X₄.tensor
      (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₃))) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₃) (X₄.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.assoc X₇ X₃ (X₄.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assocInv X₃ X₄ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.assocInv X₇ (X₃.tensor X₄) (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor
      (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₈.tensor
      (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₈.tensor (X₉.tensor X₁₀)))).comp (Word.assocInv
      X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₈.tensor (X₉.tensor X₁₀)))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd61 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₉.tensor (X₈.tensor
      X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc
      X₆ (X₇.tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc
      X₃ X₄ (X₉.tensor (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₃ (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₃) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₃)) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₃))) (X₄.tensor (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₃))))
      (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ X₃)))).whiskerR (X₄.tensor (X₉.tensor
      (X₈.tensor X₁₀)))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) X₃))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₅.tensor (X₆.tensor X₇)) X₃))).whiskerR (X₄.tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (((Word.whiskerL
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
      (X₂.tensor (X₃.tensor X₄))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd62 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (((Word.id (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇))))).comp (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₈.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL
      X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor
      X₇)).tensor (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL (X₅.tensor (X₆.tensor X₇)) (Word.braid
      X₃ X₄)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor (X₄.tensor X₃))) (X₈.tensor (X₉.tensor
      X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ ((X₅.tensor (X₆.tensor X₇)).tensor (X₄.tensor X₃)) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assoc (X₅.tensor (X₆.tensor X₇)) (X₄.tensor X₃) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor
      X₇) ((X₄.tensor X₃).tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ ((X₄.tensor X₃).tensor
      (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₄ X₃ (X₈.tensor
      (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) X₄ (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor
      X₇)).tensor X₄) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄)) (X₃.tensor (X₈.tensor
      (X₉.tensor X₁₀)))).comp ((Word.assocInv (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄))) X₃ (X₈.tensor (X₉.tensor X₁₀))).comp ((((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) X₄))).whiskerR X₃).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₄)))).whiskerR X₃).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₄)))))
      X₃ (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₄)))) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL
      X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₄))) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      (X₅.tensor (X₆.tensor (X₇.tensor X₄))) X₃ (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor (X₇.tensor X₄))).tensor
      X₃) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor (X₇.tensor X₄))).tensor X₃)) (X₈.tensor (X₉.tensor X₁₀))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) X₃))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) X₃)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.assoc X₇ X₄ X₃))))).whiskerR (X₈.tensor (X₉.tensor X₁₀)))))))))))))))))))))))))))))).comp ((icTgt (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₄ X₃)))))) (((Word.assocInv X₈ X₉ X₁₀).comp ((Word.braid X₈ X₉).whiskerR X₁₀)).comp
      (Word.assoc X₉ X₈ X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL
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
      (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd63 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (((Word.id (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇))))).comp (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ ((Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor
      (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL (X₅.tensor (X₆.tensor X₇)) (Word.braid X₃ X₄)))).whiskerR
      (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor (X₄.tensor X₃))) (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL
      X₁ (Word.assoc X₂ ((X₅.tensor (X₆.tensor X₇)).tensor (X₄.tensor X₃)) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc (X₅.tensor
      (X₆.tensor X₇)) (X₄.tensor X₃) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) ((X₄.tensor X₃).tensor
      (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ ((X₄.tensor X₃).tensor (X₈.tensor (X₉.tensor
      X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₄ X₃ (X₈.tensor (X₉.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁
      (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      (X₅.tensor (X₆.tensor X₇)) X₄ (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor X₄)
      (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄)) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp
      ((Word.assocInv (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄))) X₃ (X₈.tensor (X₉.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.assoc X₅ (X₆.tensor X₇) X₄))).whiskerR X₃).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc
      X₆ X₇ X₄)))).whiskerR X₃).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₄))))) X₃ (X₈.tensor
      (X₉.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₄)))) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁
      (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₄))) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor
      (X₆.tensor (X₇.tensor X₄))) X₃ (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor (X₇.tensor X₄))).tensor X₃)
      (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor (X₇.tensor X₄))).tensor X₃)) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) X₃))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor X₄) X₃)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.assoc X₇ X₄ X₃))))).whiskerR (X₈.tensor (X₉.tensor X₁₀)))))))))))))))))))))))))))))
abbrev xcLAZ_wd64 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₉.tensor (X₈.tensor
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
      (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd65 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (((Word.id (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇))))).comp (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ ((wS₁Tgt X₃ X₄ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))).comp (((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor
      (X₆.tensor X₇)).tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)))
      (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL (X₅.tensor (X₆.tensor X₇)) (Word.braid X₃ X₄)))).whiskerR (X₈.tensor
      (X₉.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor (X₄.tensor X₃))) (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁
      (Word.assoc X₂ ((X₅.tensor (X₆.tensor X₇)).tensor (X₄.tensor X₃)) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc (X₅.tensor
      (X₆.tensor X₇)) (X₄.tensor X₃) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) ((X₄.tensor X₃).tensor
      (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ ((X₄.tensor X₃).tensor (X₈.tensor (X₉.tensor
      X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₄ X₃ (X₈.tensor (X₉.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁
      (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      (X₅.tensor (X₆.tensor X₇)) X₄ (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor X₄)
      (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄)) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp
      ((Word.assocInv (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄))) X₃ (X₈.tensor (X₉.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.assoc X₅ (X₆.tensor X₇) X₄))).whiskerR X₃).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc
      X₆ X₇ X₄)))).whiskerR X₃).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₄))))) X₃ (X₈.tensor
      (X₉.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₄)))) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁
      (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₄))) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor
      (X₆.tensor (X₇.tensor X₄))) X₃ (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor (X₇.tensor X₄))).tensor X₃)
      (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor (X₇.tensor X₄))).tensor X₃)) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) X₃))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor X₄) X₃)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.assoc X₇ X₄ X₃))))).whiskerR (X₈.tensor (X₉.tensor X₁₀)))))))))))))))))))))))))))).comp ((icTgt (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₄ X₃)))))) (((Word.assocInv X₈ X₉ X₁₀).comp ((Word.braid X₈ X₉).whiskerR X₁₀)).comp (Word.assoc X₉ X₈ X₁₀))).comp
      ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor
      (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₉.tensor (X₈.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₃.tensor
      X₄))) (X₉.tensor (X₈.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₃.tensor X₄)) (X₉.tensor (X₈.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₃.tensor X₄) (X₉.tensor (X₈.tensor X₁₀))))))).comp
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
      (X₂.tensor (X₃.tensor X₄))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd66 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄)) (X₈.tensor
      (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL (X₅.tensor (X₆.tensor X₇)) (Word.braid X₃ X₄)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor
      ((X₅.tensor (X₆.tensor X₇)).tensor (X₄.tensor X₃))) (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc X₂ ((X₅.tensor (X₆.tensor X₇)).tensor
      (X₄.tensor X₃)) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc (X₅.tensor (X₆.tensor X₇)) (X₄.tensor X₃) (X₈.tensor (X₉.tensor
      X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) ((X₄.tensor X₃).tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ ((X₄.tensor X₃).tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₄ X₃ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇)
      (X₄.tensor (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) X₄ (X₃.tensor (X₈.tensor
      (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor X₄) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.assocInv
      X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄)) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor
      X₇)).tensor X₄))) X₃ (X₈.tensor (X₉.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) X₄))).whiskerR X₃).whiskerR (X₈.tensor
      (X₉.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)))).whiskerR X₃).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp
      ((Word.assoc (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₄))))) X₃ (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor
      (X₇.tensor X₄)))) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₄))) (X₃.tensor (X₈.tensor
      (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor (X₇.tensor X₄))) X₃ (X₈.tensor (X₉.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor (X₇.tensor X₄))).tensor X₃) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor
      (X₆.tensor (X₇.tensor X₄))).tensor X₃)) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄))
      X₃))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) X₃)))).whiskerR (X₈.tensor
      (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ X₃))))).whiskerR (X₈.tensor (X₉.tensor X₁₀)))))))))))))))))))))))))))).comp ((icTgt
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₄ X₃)))))) (((Word.assocInv X₈ X₉ X₁₀).comp ((Word.braid
      X₈ X₉).whiskerR X₁₀)).comp (Word.assoc X₉ X₈ X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₉.tensor (X₈.tensor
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
      (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd67 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (((Word.id (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇))))).comp (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₈.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ ((((Word.braid X₃ X₄).whiskerR (X₅.tensor (X₆.tensor X₇))).comp (Word.braid (X₄.tensor X₃) (X₅.tensor (X₆.tensor X₇)))).whiskerR
      (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc (X₅.tensor (X₆.tensor X₇)) (X₄.tensor X₃) (X₈.tensor (X₉.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) ((X₄.tensor X₃).tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ ((X₄.tensor X₃).tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₄ X₃ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₄.tensor (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₃.tensor
      (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) X₄ (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor X₄) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor
      (X₆.tensor X₇)).tensor X₄)) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄))) X₃
      (X₈.tensor (X₉.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) X₄))).whiskerR X₃).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp
      ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)))).whiskerR X₃).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc (X₁.tensor
      (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₄))))) X₃ (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₄))))
      (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₄))) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor (X₇.tensor X₄))) X₃ (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ ((X₅.tensor (X₆.tensor (X₇.tensor X₄))).tensor X₃) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor (X₇.tensor X₄))).tensor
      X₃)) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) X₃))).whiskerR (X₈.tensor (X₉.tensor
      X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) X₃)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ X₃))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))))))))))))))))))))))).comp ((icTgt
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₄ X₃)))))) (((Word.assocInv X₈ X₉ X₁₀).comp ((Word.braid
      X₈ X₉).whiskerR X₁₀)).comp (Word.assoc X₉ X₈ X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₉.tensor (X₈.tensor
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
      (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd68 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (((Word.id (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇))))).comp (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ ((((Word.braid X₃ X₄).whiskerR (X₅.tensor (X₆.tensor X₇))).comp (Word.braid (X₄.tensor X₃) (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₈.tensor
      (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc (X₅.tensor (X₆.tensor X₇)) (X₄.tensor X₃) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) ((X₄.tensor X₃).tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assoc X₆ X₇ ((X₄.tensor X₃).tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.assoc X₄ X₃ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor
      (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₃.tensor (X₈.tensor (X₉.tensor
      X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) X₄ (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL
      X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor X₄) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor
      X₇)).tensor X₄)) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄))) X₃ (X₈.tensor
      (X₉.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) X₄))).whiskerR X₃).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp
      ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)))).whiskerR X₃).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc (X₁.tensor
      (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₄))))) X₃ (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₄))))
      (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₄))) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor (X₇.tensor X₄))) X₃ (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ ((X₅.tensor (X₆.tensor (X₇.tensor X₄))).tensor X₃) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor (X₇.tensor X₄))).tensor
      X₃)) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) X₃))).whiskerR (X₈.tensor (X₉.tensor
      X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) X₃)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ X₃))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))))))))))))))))))))))
abbrev xcLAZ_wd69 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (((Word.id (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇))))).comp (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (((Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor X₇))).comp (Word.whiskerL (X₅.tensor (X₆.tensor X₇)) (Word.braid X₃ X₄))).whiskerR
      (X₈.tensor (X₉.tensor X₁₀))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc (X₅.tensor (X₆.tensor X₇)) (X₄.tensor X₃) (X₈.tensor (X₉.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) ((X₄.tensor X₃).tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ ((X₄.tensor X₃).tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₄ X₃ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₄.tensor (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₃.tensor
      (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) X₄ (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor X₄) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor
      (X₆.tensor X₇)).tensor X₄)) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄))) X₃
      (X₈.tensor (X₉.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) X₄))).whiskerR X₃).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp
      ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)))).whiskerR X₃).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc (X₁.tensor
      (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₄))))) X₃ (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₄))))
      (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₄))) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor (X₇.tensor X₄))) X₃ (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ ((X₅.tensor (X₆.tensor (X₇.tensor X₄))).tensor X₃) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor (X₇.tensor X₄))).tensor
      X₃)) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) X₃))).whiskerR (X₈.tensor (X₉.tensor
      X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) X₃)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ X₃))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))))))))))))))))))))).comp ((icTgt
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₄ X₃)))))) (((Word.assocInv X₈ X₉ X₁₀).comp ((Word.braid
      X₈ X₉).whiskerR X₁₀)).comp (Word.assoc X₉ X₈ X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₉.tensor (X₈.tensor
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
      (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd70 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc (X₅.tensor (X₆.tensor X₇)) (X₄.tensor X₃) (X₈.tensor
      (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) ((X₄.tensor X₃).tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ ((X₄.tensor X₃).tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₄ X₃ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇)
      (X₄.tensor (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) X₄ (X₃.tensor (X₈.tensor
      (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor X₇)).tensor X₄) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.assocInv
      X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄)) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor
      X₇)).tensor X₄))) X₃ (X₈.tensor (X₉.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) X₄))).whiskerR X₃).whiskerR (X₈.tensor
      (X₉.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₄)))).whiskerR X₃).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp
      ((Word.assoc (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₄))))) X₃ (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor
      (X₇.tensor X₄)))) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₄))) (X₃.tensor (X₈.tensor
      (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv (X₅.tensor (X₆.tensor (X₇.tensor X₄))) X₃ (X₈.tensor (X₉.tensor X₁₀))))).comp
      ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor (X₇.tensor X₄))).tensor X₃) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor
      (X₆.tensor (X₇.tensor X₄))).tensor X₃)) (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄))
      X₃))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) X₃)))).whiskerR (X₈.tensor
      (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₄ X₃))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))))))))))))))))))))).comp ((icTgt
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₄ X₃)))))) (((Word.assocInv X₈ X₉ X₁₀).comp ((Word.braid
      X₈ X₉).whiskerR X₁₀)).comp (Word.assoc X₉ X₈ X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₉.tensor (X₈.tensor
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
      (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd71 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ ((((Word.id (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇))))).comp ((Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇))).comp ((Word.braid X₃ X₄).whiskerR
      (X₅.tensor (X₆.tensor X₇))))).comp (Word.id ((X₄.tensor X₃).tensor (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ ((wS₁Tgt X₄ X₃ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc
      (X₅.tensor (X₆.tensor X₇)) (X₄.tensor X₃) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) ((X₄.tensor
      X₃).tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ ((X₄.tensor X₃).tensor (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₄ X₃ (X₈.tensor (X₉.tensor
      X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) X₄ (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor
      X₇)).tensor X₄) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄)) (X₃.tensor (X₈.tensor
      (X₉.tensor X₁₀)))).comp ((Word.assocInv (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄))) X₃ (X₈.tensor (X₉.tensor X₁₀))).comp ((((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) X₄))).whiskerR X₃).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₄)))).whiskerR X₃).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₄)))))
      X₃ (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₄)))) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL
      X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₄))) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      (X₅.tensor (X₆.tensor (X₇.tensor X₄))) X₃ (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor (X₇.tensor X₄))).tensor
      X₃) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor (X₇.tensor X₄))).tensor X₃)) (X₈.tensor (X₉.tensor X₁₀))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) X₃))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) X₃)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.assoc X₇ X₄ X₃))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))))))))))))))))))))))).comp ((icTgt (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₄ X₃)))))) (((Word.assocInv X₈ X₉ X₁₀).comp ((Word.braid X₈ X₉).whiskerR X₁₀)).comp (Word.assoc X₉ X₈
      X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc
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
      (X₂.tensor (X₃.tensor X₄))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd72 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ ((((Word.id (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇))))).comp ((Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇))).comp ((Word.braid X₃ X₄).whiskerR
      (X₅.tensor (X₆.tensor X₇))))).comp (Word.id ((X₄.tensor X₃).tensor (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ ((wS₁Tgt X₄ X₃ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc
      (X₅.tensor (X₆.tensor X₇)) (X₄.tensor X₃) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) ((X₄.tensor
      X₃).tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ ((X₄.tensor X₃).tensor (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₄ X₃ (X₈.tensor (X₉.tensor
      X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) X₄ (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor
      X₇)).tensor X₄) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄)) (X₃.tensor (X₈.tensor
      (X₉.tensor X₁₀)))).comp ((Word.assocInv (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄))) X₃ (X₈.tensor (X₉.tensor X₁₀))).comp ((((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) X₄))).whiskerR X₃).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₄)))).whiskerR X₃).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₄)))))
      X₃ (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₄)))) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL
      X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₄))) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      (X₅.tensor (X₆.tensor (X₇.tensor X₄))) X₃ (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor (X₇.tensor X₄))).tensor
      X₃) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor (X₇.tensor X₄))).tensor X₃)) (X₈.tensor (X₉.tensor X₁₀))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) X₃))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) X₃)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.assoc X₇ X₄ X₃))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))))))))))))))))))))))
abbrev xcLAZ_wd73 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ ((((Word.id (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇))))).comp ((Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇))).comp ((Word.braid X₃ X₄).whiskerR
      (X₅.tensor (X₆.tensor X₇))))).comp (Word.id ((X₄.tensor X₃).tensor (X₅.tensor (X₆.tensor X₇))))).whiskerR (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ ((Word.braid (X₄.tensor X₃) (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assoc (X₅.tensor (X₆.tensor X₇)) (X₄.tensor X₃) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor
      X₇) ((X₄.tensor X₃).tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ ((X₄.tensor X₃).tensor
      (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₄ X₃ (X₈.tensor
      (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₄.tensor (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₄.tensor (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assocInv (X₅.tensor (X₆.tensor X₇)) X₄ (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor
      X₇)).tensor X₄) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄)) (X₃.tensor (X₈.tensor
      (X₉.tensor X₁₀)))).comp ((Word.assocInv (X₁.tensor (X₂.tensor ((X₅.tensor (X₆.tensor X₇)).tensor X₄))) X₃ (X₈.tensor (X₉.tensor X₁₀))).comp ((((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) X₄))).whiskerR X₃).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₄)))).whiskerR X₃).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₄)))))
      X₃ (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₄)))) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL
      X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor X₄))) (X₃.tensor (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      (X₅.tensor (X₆.tensor (X₇.tensor X₄))) X₃ (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ ((X₅.tensor (X₆.tensor (X₇.tensor X₄))).tensor
      X₃) (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.assocInv X₁ (X₂.tensor ((X₅.tensor (X₆.tensor (X₇.tensor X₄))).tensor X₃)) (X₈.tensor (X₉.tensor X₁₀))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₄)) X₃))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₄) X₃)))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.assoc X₇ X₄ X₃))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))))))))))))))))))))).comp ((icTgt (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₄ X₃)))))) (((Word.assocInv X₈ X₉ X₁₀).comp ((Word.braid X₈ X₉).whiskerR X₁₀)).comp (Word.assoc X₉ X₈
      X₁₀))).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc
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
      (X₂.tensor (X₃.tensor X₄))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd74 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (((Word.id (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇))))).comp (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₈.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assoc (X₅.tensor (X₆.tensor X₇)) (X₃.tensor X₄) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc
      X₅ (X₆.tensor X₇) ((X₃.tensor X₄).tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ ((X₃.tensor
      X₄).tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₃.tensor X₄)
      (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL
      X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₈.tensor (X₉.tensor X₁₀)))).comp (Word.assocInv X₁ (X₂.tensor (X₅.tensor (X₆.tensor
      (X₇.tensor (X₃.tensor X₄))))) (X₈.tensor (X₉.tensor X₁₀)))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.id (X₃.tensor X₄))))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor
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
      (Word.whiskerL X₈ (Word.assoc X₁ X₉ (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd75 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (((Word.id (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇))))).comp (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ ((Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assoc (X₅.tensor (X₆.tensor X₇)) (X₃.tensor X₄) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor
      X₇) ((X₃.tensor X₄).tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ ((X₃.tensor X₄).tensor
      (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₃.tensor X₄) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₈.tensor (X₉.tensor X₁₀)))).comp (Word.assocInv X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor
      X₄))))) (X₈.tensor (X₉.tensor X₁₀)))))))))))
abbrev xcLAZ_wd76 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.assocInv
      X₈ X₉ X₁₀)).comp ((Word.assocInv (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (X₈.tensor X₉) X₁₀).comp (((Word.whiskerL (X₁.tensor
      (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.braid X₈ X₉)).whiskerR X₁₀).comp ((Word.assoc (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor
      (X₇.tensor (X₃.tensor X₄)))))) (X₉.tensor X₈) X₁₀).comp ((Word.whiskerL (X₁.tensor (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))) (Word.assoc
      X₉ X₈ X₁₀)).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.assoc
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
      (X₂.tensor (X₃.tensor X₄)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd77 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (((Word.id (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇))))).comp (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor X₇)))).whiskerR (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ ((wS₁Tgt X₃ X₄ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₉.tensor X₁₀))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc
      (X₅.tensor (X₆.tensor X₇)) (X₃.tensor X₄) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) ((X₃.tensor
      X₄).tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ ((X₃.tensor X₄).tensor (X₈.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₃.tensor X₄) (X₈.tensor (X₉.tensor
      X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor
      (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₈.tensor (X₉.tensor X₁₀)))).comp (Word.assocInv X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))))
      (X₈.tensor (X₉.tensor X₁₀)))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.id (X₃.tensor X₄))))))).whiskerR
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
      (X₂.tensor (X₃.tensor X₄)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev xcLAZ_wd78 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc (X₅.tensor (X₆.tensor X₇)) (X₃.tensor X₄) (X₈.tensor
      (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor X₇) ((X₃.tensor X₄).tensor (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ X₇ ((X₃.tensor X₄).tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₃.tensor X₄) (X₈.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor (X₃.tensor X₄)) (X₈.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor (X₇.tensor
      (X₃.tensor X₄))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄)))) (X₈.tensor (X₉.tensor
      X₁₀)))).comp (Word.assocInv X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₈.tensor (X₉.tensor X₁₀)))))))))).comp (((Word.whiskerL X₁
      (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.id (X₃.tensor X₄))))))).whiskerR (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL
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
abbrev xcLAZ_wd79 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) := (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv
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
      (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ ((Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.id (X₃.tensor X₄)))))).whiskerR (X₈.tensor (X₉.tensor X₁₀)))).comp ((Word.id (X₁.tensor ((X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))).tensor
      (X₈.tensor (X₉.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₃.tensor X₄))))) (X₈.tensor (X₉.tensor X₁₀))).comp ((Word.whiskerL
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
      (X₂.tensor (X₃.tensor X₄)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end TwoDualizableData
end Cattrace
