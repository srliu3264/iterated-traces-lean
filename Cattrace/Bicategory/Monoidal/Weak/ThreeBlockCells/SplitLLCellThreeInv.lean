import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SplitLLCell

/-!
# The merge of a right-nested three-letter word in the slot `U_W ⊗ (U_V ⊗ (−))`, in tensorator letters

`splitLL_three_inv`: the inverse of `splitLL_three_hom` (SplitLLCell, toolkit part 61) — `tensorLeftComp₃ W` then `U_W ⊗ tensorLeftComp₃ V`.
Needed by the evaluation link's step (3) (the cell `closeRebracket⁻¹` on the split words, `EvalLinkPostTopExchange`). Binder
`MonoidalBicategoryWeak`. FARM STUB of G2 hand rightB (the brick is cb's; this text is offered verbatim), 2026-11-15.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor
open Cattrace.Pseudofunctor.StrongTrans (Word)

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] (V W : B)

/-- The merge of a right-nested three-letter word in the slot `U_W ⊗ (U_V ⊗ (−))`: `tensorLeftComp₃ W` then `U_W ⊗ tensorLeftComp₃ V`
(the inverse of `splitLL_three_hom`). -/
theorem splitLL_three_inv {X Y Z T : B} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T) :
    (splitLL V W (.comp (.of f) (.comp (.of g) (.of h)))).inv =
      (tensorLeftComp₃ W (𝟙 V ⊗ₘ f) (𝟙 V ⊗ₘ g) (𝟙 V ⊗ₘ h)).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorLeftComp₃ V f g h).hom) := by
  have e : splitLL V W (.comp (.of f) (.comp (.of g) (.of h))) =
      (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (tensorLeftComp₃ V f g h).symm) ≪≫
        (tensorLeftComp₃ W (𝟙 V ⊗ₘ f) (𝟙 V ⊗ₘ g) (𝟙 V ⊗ₘ h)).symm := by
    ext1
    rw [splitLL_three_hom]
    rfl
  rw [e]
  rfl

end Cattrace.MonoidalBicategory
