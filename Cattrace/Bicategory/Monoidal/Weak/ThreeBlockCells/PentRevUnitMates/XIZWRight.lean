import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracketUpper
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentRevUnitMates.Zigzags
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentRevUnitMates.TensorCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentRevUnitMates.UnitCells

/-!
# U2 in `a•` form: the right side behind the units (part of `Weak/ThreeBlockCells/PentRevUnitMates`)

G3 hand PX, 2026-12-02; for `unit_XIZW_assocInv_form`. The three cells of the right side of the claim — `μ•_{X,Z}⁻¹ ⊗ U_W`, the square
`a•_{(U_X,L_Z,U_W)}⁻¹`, `U_X ⊗ λ•_{Z,W}` — read behind the unit of the pentagon's source word `F = (a ⊗ U_W) ⊙ a ⊙ (U_X ⊗ a)`: they are
`μ_{X,Z} ⊗ U_W`, the square of `a` with the unit of `a_{X,Z,W}` in front, and `U_X ⊗ λ_{Z,W}` (`unit_trComp₂₁_varTgtFirst`,
`unit_assocInvNat_inv`, `unit_tlComp₂₁_varTgtFirst`), pasted by `unit_comp_two` twice.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **The right side of U2 in `a•` form behind the unit of `F`.** -/
theorem unit_XIZW_assocInv_right (X Z W : B) :
    (compUnit₂ (whiskerRightEquivUnit (assocUnit X (unitObj B) Z) W)
          (compUnit₂ (assocUnit X (unitObj B ⊗ Z) W) (whiskerLeftEquivUnit X (assocUnit (unitObj B) Z W))) ≪≫
        whiskerLeftIso (pentSrc X (unitObj B) Z W)
          (α_ (𝟙 X ⊗ₘ assocInv (unitObj B) Z W) (assocInv X (unitObj B ⊗ Z) W) (assocInv X (unitObj B) Z ⊗ₘ 𝟙 W))).hom ▷
          ((runit X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫
        (α_ (pentSrc X (unitObj B) Z W)
          ((𝟙 X ⊗ₘ assocInv (unitObj B) Z W) ≫ assocInv X (unitObj B ⊗ Z) W ≫ (assocInv X (unitObj B) Z ⊗ₘ 𝟙 W))
          ((runit X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W)).hom ≫
        pentSrc X (unitObj B) Z W ◁
          (𝟙 (((𝟙 X ⊗ₘ assocInv (unitObj B) Z W) ≫ assocInv X (unitObj B ⊗ Z) W ≫ (assocInv X (unitObj B) Z ⊗ₘ 𝟙 W)) ≫
              ((runit X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W)) ⊗≫
            (𝟙 X ⊗ₘ assocInv (unitObj B) Z W) ◁ assocInv X (unitObj B ⊗ Z) W ◁
              (trComp₂₁ (middleTwoUnitorMirror X Z).symm W).hom ⊗≫
            (𝟙 X ⊗ₘ assocInv (unitObj B) Z W) ◁ (assocInvNat (𝟙 X) (lunit Z) (𝟙 W)).inv ⊗≫
            (tlComp₂₁ X (leftTwoUnitorAssocInv Z W)).hom ▷ assocInv X Z W) =
      𝟙 _ ⊗≫ (tensorRightIso₁₂ (middleTwoUnitor X Z) W).hom ⊗≫
        (assoc X (unitObj B) Z ⊗ₘ 𝟙 W) ◁
          (𝟙 _ ⊗≫ ((𝟙 X ⊗ₘ lunit Z) ⊗ₘ 𝟙 W) ◁ (assocUnit X Z W).hom ⊗≫
            (assocNat (𝟙 X) (lunit Z) (𝟙 W)).hom ▷ assocInv X Z W ⊗≫ 𝟙 _ :
            (𝟙 X ⊗ₘ lunit Z) ⊗ₘ 𝟙 W ⟶ assoc X (unitObj B ⊗ Z) W ≫ (𝟙 X ⊗ₘ (lunit Z ⊗ₘ 𝟙 W)) ≫ assocInv X Z W) ⊗≫
        (assoc X (unitObj B) Z ⊗ₘ 𝟙 W) ◁ assoc X (unitObj B ⊗ Z) W ◁
          ((tensorLeftIso₁₂ X (leftTwoUnitor Z W)).hom ▷ assocInv X Z W) ⊗≫ 𝟙 _ := by
  have hν₁ := unit_trComp₂₁_varTgtFirst (assocUnit X (unitObj B) Z) (assocCounit X (unitObj B) Z)
    (assocUnit_assocCounit_left X (unitObj B) Z) (middleTwoUnitor X Z) W
  have hν₂ := unit_assocInvNat_inv (𝟙 X) (lunit Z) (𝟙 W)
  have hμ₃ := unit_cell_whiskerRight (whiskerLeftEquivUnit X (assocUnit (unitObj B) Z W))
    (unit_tlComp₂₁_varTgtFirst X (assocUnit (unitObj B) Z W) (assocCounit (unitObj B) Z W)
      (assocUnit_assocCounit_left (unitObj B) Z W) (leftTwoUnitor Z W)) (assocInv X Z W)
  have inner := unit_comp_two (assocUnit X (unitObj B ⊗ Z) W) (whiskerLeftEquivUnit X (assocUnit (unitObj B) Z W)) _ _ hν₂ hμ₃
  have outer := unit_comp_two (whiskerRightEquivUnit (assocUnit X (unitObj B) Z) W)
    (compUnit₂ (assocUnit X (unitObj B ⊗ Z) W) (whiskerLeftEquivUnit X (assocUnit (unitObj B) Z W))) _ _ hν₁ inner
  refine Eq.trans ?_ (outer.trans ?_)
  · simp only [Iso.trans_hom, whiskerLeftIso_hom, comp_whiskerRight, Bicategory.whiskerLeft_comp, middleTwoUnitorMirror,
      Iso.symm_symm_eq, leftTwoUnitorAssocInv]
    bicategory
  · simp only [Bicategory.whiskerLeft_comp]
    bicategory

end Cattrace.MonoidalBicategory
