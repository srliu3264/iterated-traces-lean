import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SplitLLCell

/-!
# The split of a four-letter word in the slot `U_W ⊗ (U_V ⊗ (−))`, in tensorator letters

For the evaluation link's (I') cut (node `lem_three_block_openings_eval_link_post_structural`, rightB): the companion of rightB's
`splitLL_two_hom`, `splitLL_three_hom` (`SplitLLCell`) at a right-nested four-letter word — su's `splitLL V W w` is `wordSplitIso` of the
composite `(tensorLeft V).comp (tensorLeft W)`, so the split is `wordSplitIso_four_hom` with the composite's tensorator `compLL_mapComp_hom`
at each of the three nodes, each written as `U_W ⊗ tensorLeftComp V⁻¹` then `tensorLeftComp W⁻¹`. Statement rightB's, verbatim.
G2 hand cb, 2026-11-14.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor
open Cattrace.Pseudofunctor.StrongTrans (Word)

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] (V W : B)

/-- The split of a right-nested four-letter word in the slot `U_W ⊗ (U_V ⊗ (−))`: at each node the composite's tensorator
`U_W ⊗ tensorLeftComp V⁻¹` then `tensorLeftComp W⁻¹`, the inner nodes under the letters already split (`wordSplitIso_four_hom`,
`compLL_mapComp_hom`). -/
theorem splitLL_four_hom {X Y Z T U : B} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T) (k : T ⟶ U) :
    (splitLL V W (.comp (.of f) (.comp (.of g) (.comp (.of h) (.of k))))).hom =
      ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorLeftComp V f (g ≫ h ≫ k)).inv) ≫
          (tensorLeftComp W (𝟙 V ⊗ₘ f) (𝟙 V ⊗ₘ (g ≫ h ≫ k))).inv) ≫
        (𝟙 W ⊗ₘ (𝟙 V ⊗ₘ f)) ◁
          (((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorLeftComp V g (h ≫ k)).inv) ≫
              (tensorLeftComp W (𝟙 V ⊗ₘ g) (𝟙 V ⊗ₘ (h ≫ k))).inv) ≫
            (𝟙 W ⊗ₘ (𝟙 V ⊗ₘ g)) ◁
              ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorLeftComp V h k).inv) ≫
                (tensorLeftComp W (𝟙 V ⊗ₘ h) (𝟙 V ⊗ₘ k)).inv)) := by
  show (wordSplitIso ((tensorLeft V).comp (tensorLeft W)) (.comp (.of f) (.comp (.of g) (.comp (.of h) (.of k))))).hom = _
  rw [wordSplitIso_four_hom, compLL_mapComp_hom, compLL_mapComp_hom, compLL_mapComp_hom]
  rfl

end Cattrace.MonoidalBicategory
