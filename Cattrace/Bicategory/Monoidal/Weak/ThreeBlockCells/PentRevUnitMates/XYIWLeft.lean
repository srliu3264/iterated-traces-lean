import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracketUpper
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentRevUnitMates.Zigzags
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentRevUnitMates.UnitCells

/-!
# U3 in `a•` form: the left side behind the units (part of `Weak/ThreeBlockCells/PentRevUnitMates`)

G3 hand PX, 2026-12-02; for `unit_XYIW_assocInv_form`. The two cells of the left side of the claim after `π•` — `μ•_{X⊗Y,W}⁻¹` and the
square `a•_{(U_X,U_Y,L_W)}⁻¹` with the unit constraint in front — read behind the unit of `G = a_{X⊗Y,I,W} ⊙ a_{X,Y,I⊗W}`: `μ_{X⊗Y,W}`, then
the unit constraint and the square of `a` with the unit of `a_{X,Y,W}` in front; pasted by `unit_comp_two`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **The left side of U3 in `a•` form behind the unit of `G`.** -/
theorem unit_XYIW_assocInv_left (X Y W : B) :
    (compUnit₂ (assocUnit (X ⊗ Y) (unitObj B) W) (assocUnit X Y (unitObj B ⊗ W))).hom ▷ (runit (X ⊗ Y) ⊗ₘ 𝟙 W) ≫
        (α_ (assoc (X ⊗ Y) (unitObj B) W ≫ assoc X Y (unitObj B ⊗ W))
          (assocInv X Y (unitObj B ⊗ W) ≫ assocInv (X ⊗ Y) (unitObj B) W) (runit (X ⊗ Y) ⊗ₘ 𝟙 W)).hom ≫
        (assoc (X ⊗ Y) (unitObj B) W ≫ assoc X Y (unitObj B ⊗ W)) ◁
          ((α_ (assocInv X Y (unitObj B ⊗ W)) (assocInv (X ⊗ Y) (unitObj B) W) (runit (X ⊗ Y) ⊗ₘ 𝟙 W)).hom ≫
            assocInv X Y (unitObj B ⊗ W) ◁ (middleTwoUnitorMirror (X ⊗ Y) W).inv ≫
            assocInv X Y (unitObj B ⊗ W) ◁ (tensorIdLeft X Y (lunit W)).inv ≫ (assocInvNat (𝟙 X) (𝟙 Y) (lunit W)).inv) =
      𝟙 _ ⊗≫ (middleTwoUnitor (X ⊗ Y) W).hom ⊗≫ assoc (X ⊗ Y) (unitObj B) W ◁ (tensorIdLeft X Y (lunit W)).inv ⊗≫
        assoc (X ⊗ Y) (unitObj B) W ◁
          (𝟙 _ ⊗≫ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ lunit W) ◁ (assocUnit X Y W).hom ⊗≫
            (assocNat (𝟙 X) (𝟙 Y) (lunit W)).hom ▷ assocInv X Y W ⊗≫ 𝟙 _ :
            (𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ lunit W ⟶ assoc X Y (unitObj B ⊗ W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ lunit W)) ≫ assocInv X Y W) ⊗≫ 𝟙 _ := by
  have hμ := unit_cell_precomp (assocUnit X Y (unitObj B ⊗ W)) (unit_assocInvNat_inv (𝟙 X) (𝟙 Y) (lunit W))
    (tensorIdLeft X Y (lunit W)).inv
  rw [unit_comp_two (assocUnit (X ⊗ Y) (unitObj B) W) (assocUnit X Y (unitObj B ⊗ W)) _ _
    (unit_middleTwoUnitorMirror_inv_plain (X ⊗ Y) W) hμ]
  bicategory

end Cattrace.MonoidalBicategory
