import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SplitRRCell

/-!
# The split of a four-letter word in the slot `((−) ⊗ U_V) ⊗ U_W`, in tensorator letters

The mirror of G2 hand cb's `SplitLLCellFour` (`Weak/ThreeBlockCells/SplitLLCellFour.lean`, md5 9531ecd5) under the dictionary of
`def_shadow_functor_either_side` (`CANONICAL_FORMS.md` §5; as `SplitRRCell`): the slot `U_W ⊗ (U_V ⊗ (−)) ↔ ((−) ⊗ U_V) ⊗ U_W`,
`tensorLeft ↔ tensorRight`, `tensorLeftComp ↔ tensorRightComp`, `splitLL ↔ splitRR`, the slot lift `𝟙 (𝟙 W) ×ₘ θ ↔ θ ×ₘ 𝟙 (𝟙 W)`,
`compLL_mapComp_hom ↔ compRR_mapComp_hom`; `wordSplitIso_four_hom` (`WordCell`) is side-free. For the upper evaluation link's (I') cut (the
mirror of `lem_three_block_openings_eval_link_post_structural`): the companion of `splitRR_two_hom`, `splitRR_three_hom` (`SplitRRCell`) at a
right-nested four-letter word — SB's `splitRR V W w` is `wordSplitIso` of the composite `(tensorRight V).comp (tensorRight W)`, so the split
is `wordSplitIso_four_hom` with the composite's tensorator `compRR_mapComp_hom` at each of the three nodes, each written as
`tensorRightComp V⁻¹ ⊗ U_W` then `tensorRightComp W⁻¹`. Statement the transcription of cb's. G1 hand EE (text protocol for G2), 2026-11-15.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor
open Cattrace.Pseudofunctor.StrongTrans (Word)

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] (V W : B)

/-- The split of a right-nested four-letter word in the slot `((−) ⊗ U_V) ⊗ U_W`: at each node the composite's tensorator
`tensorRightComp V⁻¹ ⊗ U_W` then `tensorRightComp W⁻¹`, the inner nodes under the letters already split (`wordSplitIso_four_hom`,
`compRR_mapComp_hom`). Mirror of `splitLL_four_hom` (`SplitLLCellFour` l. 28). -/
theorem splitRR_four_hom {X Y Z T U : B} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T) (k : T ⟶ U) :
    (splitRR V W (.comp (.of f) (.comp (.of g) (.comp (.of h) (.of k))))).hom =
      ((tensorFun B).map₂ ((tensorRightComp f (g ≫ h ≫ k) V).inv ×ₘ 𝟙 (𝟙 W)) ≫
          (tensorRightComp (f ⊗ₘ 𝟙 V) ((g ≫ h ≫ k) ⊗ₘ 𝟙 V) W).inv) ≫
        ((f ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 W) ◁
          (((tensorFun B).map₂ ((tensorRightComp g (h ≫ k) V).inv ×ₘ 𝟙 (𝟙 W)) ≫
              (tensorRightComp (g ⊗ₘ 𝟙 V) ((h ≫ k) ⊗ₘ 𝟙 V) W).inv) ≫
            ((g ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 W) ◁
              ((tensorFun B).map₂ ((tensorRightComp h k V).inv ×ₘ 𝟙 (𝟙 W)) ≫
                (tensorRightComp (h ⊗ₘ 𝟙 V) (k ⊗ₘ 𝟙 V) W).inv)) := by
  show (wordSplitIso ((tensorRight V).comp (tensorRight W)) (.comp (.of f) (.comp (.of g) (.comp (.of h) (.of k))))).hom = _
  rw [wordSplitIso_four_hom, compRR_mapComp_hom, compRR_mapComp_hom, compRR_mapComp_hom]
  rfl

end Cattrace.MonoidalBicategory
