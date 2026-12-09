import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SplitRRCell

/-!
# The merge of a right-nested three-letter word in the slot `((−) ⊗ U_V) ⊗ U_W`, in tensorator letters

The mirror of G2 hand cb's/rightB's `SplitLLCellThreeInv` (`Weak/ThreeBlockCells/SplitLLCellThreeInv.lean`, md5 e6d1307e) under the
dictionary of `def_shadow_functor_either_side` (`CANONICAL_FORMS.md` §5; as `SplitRRCell`, `SplitRRCellFour`): the slot
`U_W ⊗ (U_V ⊗ (−)) ↔ ((−) ⊗ U_V) ⊗ U_W`, `tensorLeftComp₃ ↔ tensorRightComp₃`, `splitLL ↔ splitRR`, the slot lift `𝟙 (𝟙 W) ×ₘ θ ↔ θ ×ₘ 𝟙 (𝟙 W)`.
`splitRR_three_inv`: the inverse of `splitRR_three_hom` (`SplitRRCell`) — `tensorRightComp₃ _ _ _ W` then `tensorRightComp₃ _ _ _ V ⊗ U_W`.
Needed by the upper evaluation link's step (3) (the cell `closeRebracketMirror⁻¹` on the split words, `EvalLinkPostTopExchangeMirror`).
Binder `MonoidalBicategoryWeak`. Statement the transcription of the lower's. G4 hand U2 (text protocol for G2), 2026-11-15.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor
open Cattrace.Pseudofunctor.StrongTrans (Word)

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] (V W : B)

/-- The merge of a right-nested three-letter word in the slot `((−) ⊗ U_V) ⊗ U_W`: `tensorRightComp₃ _ _ _ W` then
`tensorRightComp₃ f g h V ⊗ U_W` (the inverse of `splitRR_three_hom`). Mirror of `splitLL_three_inv` (`SplitLLCellThreeInv` l. 25). -/
theorem splitRR_three_inv {X Y Z T : B} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T) :
    (splitRR V W (.comp (.of f) (.comp (.of g) (.of h)))).inv =
      (tensorRightComp₃ (f ⊗ₘ 𝟙 V) (g ⊗ₘ 𝟙 V) (h ⊗ₘ 𝟙 V) W).hom ≫
        (tensorFun B).map₂ ((tensorRightComp₃ f g h V).hom ×ₘ 𝟙 (𝟙 W)) := by
  have e : splitRR V W (.comp (.of f) (.comp (.of g) (.of h))) =
      (tensorFun B).map₂Iso (Iso.prod (tensorRightComp₃ f g h V).symm (Iso.refl (𝟙 W))) ≪≫
        (tensorRightComp₃ (f ⊗ₘ 𝟙 V) (g ⊗ₘ 𝟙 V) (h ⊗ₘ 𝟙 V) W).symm := by
    ext1
    rw [splitRR_three_hom]
    rfl
  rw [e]
  rfl

end Cattrace.MonoidalBicategory
