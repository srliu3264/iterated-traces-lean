import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracketUpper
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentRevUnitMates.Zigzags
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentRevUnitMates.UnitCells

/-!
# U2 in `a•` form: the left side behind the units (part of `Weak/ThreeBlockCells/PentRevUnitMates`)

G3 hand PX, 2026-12-02; for `unit_XIZW_assocInv_form`. The two cells of the left side of the claim after `π•` — the square
`a•_{(R_X,U_Z,U_W)}⁻¹` with the unit constraint, and `μ•_{X,Z⊗W}⁻¹` — read behind the unit of `G = a_{X⊗I,Z,W} ⊙ a_{X,I,Z⊗W}`: the first is
the square of `a` with the unit of `a_{X,Z,W}` in front (`unit_vmate`, `assocInvNat_symm_eq_vmate_weak`), the second is `μ_{X,Z⊗W}` (the
landed `unit_whiskerLeft_varTgtFirst_cancel`); pasted by `unit_comp_two`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **The left side of U2 in `a•` form behind the unit of `G`.** -/
theorem unit_XIZW_assocInv_left (X Z W : B) :
    (compUnit₂ (assocUnit (X ⊗ unitObj B) Z W) (assocUnit X (unitObj B) (Z ⊗ W))).hom ▷ ((runit X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫
        (α_ (assoc (X ⊗ unitObj B) Z W ≫ assoc X (unitObj B) (Z ⊗ W))
          (assocInv X (unitObj B) (Z ⊗ W) ≫ assocInv (X ⊗ unitObj B) Z W) ((runit X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W)).hom ≫
        (assoc (X ⊗ unitObj B) Z W ≫ assoc X (unitObj B) (Z ⊗ W)) ◁
          ((α_ (assocInv X (unitObj B) (Z ⊗ W)) (assocInv (X ⊗ unitObj B) Z W) ((runit X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W)).hom ≫
            assocInv X (unitObj B) (Z ⊗ W) ◁ ((assocInvNat (runit X) (𝟙 Z) (𝟙 W)).inv ≫
              (tensorIdRight (runit X) Z W).hom ▷ assocInv X Z W) ≫
            (α_ (assocInv X (unitObj B) (Z ⊗ W)) (runit X ⊗ₘ 𝟙 (Z ⊗ W)) (assocInv X Z W)).inv ≫
            (middleTwoUnitorMirror X (Z ⊗ W)).inv ▷ assocInv X Z W) =
      𝟙 _ ⊗≫ ((runit X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ◁ (assocUnit X Z W).hom ⊗≫
        ((assocNat (runit X) (𝟙 Z) (𝟙 W)).hom ≫ assoc (X ⊗ unitObj B) Z W ◁ (tensorIdRight (runit X) Z W).hom ≫
          assoc (X ⊗ unitObj B) Z W ◁ (middleTwoUnitor X (Z ⊗ W)).hom) ▷ assocInv X Z W ⊗≫ 𝟙 _ := by
  have hν : (assocUnit (X ⊗ unitObj B) Z W).hom ▷ ((runit X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫
      (α_ (assoc (X ⊗ unitObj B) Z W) (assocInv (X ⊗ unitObj B) Z W) ((runit X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W)).hom ≫
      assoc (X ⊗ unitObj B) Z W ◁ ((assocInvNat (runit X) (𝟙 Z) (𝟙 W)).inv ≫ (tensorIdRight (runit X) Z W).hom ▷ assocInv X Z W) =
      ((λ_ ((runit X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W)).hom ≫ (ρ_ ((runit X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W)).inv ≫ ((runit X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ◁ (assocUnit X Z W).hom ≫
        (α_ ((runit X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) (assoc X Z W) (assocInv X Z W)).inv ≫ (assocNat (runit X) (𝟙 Z) (𝟙 W)).hom ▷ assocInv X Z W ≫
        (α_ (assoc (X ⊗ unitObj B) Z W) (runit X ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 W)) (assocInv X Z W)).hom) ≫
      assoc (X ⊗ unitObj B) Z W ◁ ((tensorIdRight (runit X) Z W).hom ▷ assocInv X Z W) := by
    rw [← unit_assocInvNat_inv, Bicategory.whiskerLeft_comp]
    simp only [Category.assoc]
  rw [unit_comp_two (assocUnit (X ⊗ unitObj B) Z W) (assocUnit X (unitObj B) (Z ⊗ W)) _ _ hν
    (unit_middleTwoUnitorMirror_inv X (Z ⊗ W) (assocInv X Z W))]
  simp only [Bicategory.whiskerLeft_comp, comp_whiskerRight]
  bicategory

end Cattrace.MonoidalBicategory
