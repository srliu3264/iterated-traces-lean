import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracketUpper
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentRevUnitMates.Zigzags
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentRevUnitMates.TensorCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentRevUnitMates.UnitCells

/-!
# U3 in `a•` form: the right side behind the units (part of `Weak/ThreeBlockCells/PentRevUnitMates`)

G3 hand PX, 2026-12-02; for `unit_XYIW_assocInv_form`. The three cells of the right side of the claim — `ρ•_{X,Y} ⊗ U_W`, the square
`a•_{(U_X,R_Y,U_W)}⁻¹`, `U_X ⊗ μ•_{Y,W}⁻¹` — read behind the unit of the pentagon's source word `F = (a ⊗ U_W) ⊙ a ⊙ (U_X ⊗ a)` at
`(X, Y, I, W)`: `ρ_{X,Y} ⊗ U_W`, the square of `a` with the unit of `a_{X,Y,W}` in front, `U_X ⊗ μ_{Y,W}`; pasted by `unit_comp_two` twice.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **The right side of U3 in `a•` form behind the unit of `F`.** -/
theorem unit_XYIW_assocInv_right (X Y W : B) :
    (compUnit₂ (whiskerRightEquivUnit (assocUnit X Y (unitObj B)) W)
          (compUnit₂ (assocUnit X (Y ⊗ unitObj B) W) (whiskerLeftEquivUnit X (assocUnit Y (unitObj B) W))) ≪≫
        whiskerLeftIso (pentSrc X Y (unitObj B) W)
          (α_ (𝟙 X ⊗ₘ assocInv Y (unitObj B) W) (assocInv X (Y ⊗ unitObj B) W) (assocInv X Y (unitObj B) ⊗ₘ 𝟙 W))).hom ▷
          (runit (X ⊗ Y) ⊗ₘ 𝟙 W) ≫
        (α_ (pentSrc X Y (unitObj B) W)
          ((𝟙 X ⊗ₘ assocInv Y (unitObj B) W) ≫ assocInv X (Y ⊗ unitObj B) W ≫ (assocInv X Y (unitObj B) ⊗ₘ 𝟙 W))
          (runit (X ⊗ Y) ⊗ₘ 𝟙 W)).hom ≫
        pentSrc X Y (unitObj B) W ◁
          (𝟙 (((𝟙 X ⊗ₘ assocInv Y (unitObj B) W) ≫ assocInv X (Y ⊗ unitObj B) W ≫ (assocInv X Y (unitObj B) ⊗ₘ 𝟙 W)) ≫
              (runit (X ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫
            (𝟙 X ⊗ₘ assocInv Y (unitObj B) W) ◁ assocInv X (Y ⊗ unitObj B) W ◁
              (trComp₂₁ (rightTwoUnitorAssocInv X Y) W).hom ⊗≫
            (𝟙 X ⊗ₘ assocInv Y (unitObj B) W) ◁ (assocInvNat (𝟙 X) (runit Y) (𝟙 W)).inv ⊗≫
            (tlComp₂₁ X (middleTwoUnitorMirror Y W).symm).hom ▷ assocInv X Y W) =
      𝟙 _ ⊗≫ (tensorRightIso₁₂ (rightTwoUnitor X Y) W).hom ⊗≫
        (assoc X Y (unitObj B) ⊗ₘ 𝟙 W) ◁
          (𝟙 _ ⊗≫ ((𝟙 X ⊗ₘ runit Y) ⊗ₘ 𝟙 W) ◁ (assocUnit X Y W).hom ⊗≫
            (assocNat (𝟙 X) (runit Y) (𝟙 W)).hom ▷ assocInv X Y W ⊗≫ 𝟙 _ :
            (𝟙 X ⊗ₘ runit Y) ⊗ₘ 𝟙 W ⟶ assoc X (Y ⊗ unitObj B) W ≫ (𝟙 X ⊗ₘ (runit Y ⊗ₘ 𝟙 W)) ≫ assocInv X Y W) ⊗≫
        (assoc X Y (unitObj B) ⊗ₘ 𝟙 W) ◁ assoc X (Y ⊗ unitObj B) W ◁
          ((tensorLeftIso₁₂ X (middleTwoUnitor Y W)).hom ▷ assocInv X Y W) ⊗≫ 𝟙 _ := by
  have hν₁ := unit_trComp₂₁_varTgtFirst (assocUnit X Y (unitObj B)) (assocCounit X Y (unitObj B))
    (assocUnit_assocCounit_left X Y (unitObj B)) (rightTwoUnitor X Y) W
  have hν₂ := unit_assocInvNat_inv (𝟙 X) (runit Y) (𝟙 W)
  have hμ₃ := unit_cell_whiskerRight (whiskerLeftEquivUnit X (assocUnit Y (unitObj B) W))
    (unit_tlComp₂₁_varTgtFirst X (assocUnit Y (unitObj B) W) (assocCounit Y (unitObj B) W)
      (assocUnit_assocCounit_left Y (unitObj B) W) (middleTwoUnitor Y W)) (assocInv X Y W)
  have inner := unit_comp_two (assocUnit X (Y ⊗ unitObj B) W) (whiskerLeftEquivUnit X (assocUnit Y (unitObj B) W)) _ _ hν₂ hμ₃
  have outer := unit_comp_two (whiskerRightEquivUnit (assocUnit X Y (unitObj B)) W)
    (compUnit₂ (assocUnit X (Y ⊗ unitObj B) W) (whiskerLeftEquivUnit X (assocUnit Y (unitObj B) W))) _ _ hν₁ inner
  refine Eq.trans ?_ (outer.trans ?_)
  · simp only [Iso.trans_hom, whiskerLeftIso_hom, comp_whiskerRight, Bicategory.whiskerLeft_comp, middleTwoUnitorMirror,
      Iso.symm_symm_eq, rightTwoUnitorAssocInv]
    bicategory
  · simp only [Bicategory.whiskerLeft_comp]
    bicategory

end Cattrace.MonoidalBicategory
