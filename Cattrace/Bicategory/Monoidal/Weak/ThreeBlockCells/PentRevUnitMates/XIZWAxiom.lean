import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic

/-!
# U2 read from `r ⊙ a` (part of `Weak/ThreeBlockCells/PentRevUnitMates`)

G3 hand PX, 2026-12-02; for `unit_XIZW_assocInv_form`. The class axiom `unit_XIZW X Z W` with its three inverted cells carried to the
other side: `(μ_{X,Z} ⊗ U_W) ▷ a ; f₁ ◁ a_{(U,L_Z,U)} ; f₁ ⊙ f₂ ◁ (U_X ⊗ λ_{Z,W}) ; π ▷ k = a_{(R_X,U,U)} ; unit constraint ; a₁ ◁ μ_{X,Z⊗W}`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- Stay's U2 with every cell in its `hom` direction. -/
theorem unit_XIZW_hom_form (X Z W : B) :
    (𝟙 _ ⊗≫ (tensorRightIso₁₂ (middleTwoUnitor X Z) W).hom ▷ assoc X Z W ⊗≫
        (assoc X (unitObj B) Z ⊗ₘ 𝟙 W) ◁ (assocNat (𝟙 X) (lunit Z) (𝟙 W)).hom ⊗≫
        (assoc X (unitObj B) Z ⊗ₘ 𝟙 W) ◁ assoc X (unitObj B ⊗ Z) W ◁ (tensorLeftIso₁₂ X (leftTwoUnitor Z W)).hom ⊗≫
        (pentagonator X (unitObj B) Z W).hom ▷ (𝟙 X ⊗ₘ lunit (Z ⊗ W)) ⊗≫ 𝟙 _ :
      ((runit X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ assoc X Z W ⟶
        (assoc (X ⊗ unitObj B) Z W ≫ assoc X (unitObj B) (Z ⊗ W)) ≫ (𝟙 X ⊗ₘ lunit (Z ⊗ W))) =
      𝟙 _ ⊗≫ (assocNat (runit X) (𝟙 Z) (𝟙 W)).hom ⊗≫ assoc (X ⊗ unitObj B) Z W ◁ (tensorIdRight (runit X) Z W).hom ⊗≫
        assoc (X ⊗ unitObj B) Z W ◁ (middleTwoUnitor X (Z ⊗ W)).hom ⊗≫ 𝟙 _ := by
  have ax := unit_XIZW X Z W
  calc _ = 𝟙 _ ⊗≫ (tensorRightIso₁₂ (middleTwoUnitor X Z) W).hom ▷ assoc X Z W ⊗≫
        (assoc X (unitObj B) Z ⊗ₘ 𝟙 W) ◁ (assocNat (𝟙 X) (lunit Z) (𝟙 W)).hom ⊗≫
        ((assoc X (unitObj B) Z ⊗ₘ 𝟙 W) ◁ assoc X (unitObj B ⊗ Z) W ◁ (tensorLeftIso₁₂ X (leftTwoUnitor Z W)).hom ⊗≫
          (pentagonator X (unitObj B) Z W).hom ▷ (𝟙 X ⊗ₘ lunit (Z ⊗ W)) ⊗≫
          assoc (X ⊗ unitObj B) Z W ◁ (middleTwoUnitor X (Z ⊗ W)).inv) ⊗≫
        assoc (X ⊗ unitObj B) Z W ◁ (middleTwoUnitor X (Z ⊗ W)).hom ⊗≫ 𝟙 _ := by
        symm
        calc _ = 𝟙 _ ⊗≫ (tensorRightIso₁₂ (middleTwoUnitor X Z) W).hom ▷ assoc X Z W ⊗≫
              (assoc X (unitObj B) Z ⊗ₘ 𝟙 W) ◁ (assocNat (𝟙 X) (lunit Z) (𝟙 W)).hom ⊗≫
              (assoc X (unitObj B) Z ⊗ₘ 𝟙 W) ◁ assoc X (unitObj B ⊗ Z) W ◁ (tensorLeftIso₁₂ X (leftTwoUnitor Z W)).hom ⊗≫
              (pentagonator X (unitObj B) Z W).hom ▷ (𝟙 X ⊗ₘ lunit (Z ⊗ W)) ⊗≫
              (assoc (X ⊗ unitObj B) Z W ◁ (middleTwoUnitor X (Z ⊗ W)).inv ≫
                assoc (X ⊗ unitObj B) Z W ◁ (middleTwoUnitor X (Z ⊗ W)).hom) ⊗≫ 𝟙 _ := by bicategory
          _ = _ := by rw [whiskerLeft_inv_hom]; bicategory
    _ = 𝟙 _ ⊗≫ (tensorRightIso₁₂ (middleTwoUnitor X Z) W).hom ▷ assoc X Z W ⊗≫
        ((assoc X (unitObj B) Z ⊗ₘ 𝟙 W) ◁ (assocNat (𝟙 X) (lunit Z) (𝟙 W)).hom ≫
          (assoc X (unitObj B) Z ⊗ₘ 𝟙 W) ◁ (assocNat (𝟙 X) (lunit Z) (𝟙 W)).inv) ⊗≫
        (tensorRightIso₁₂ (middleTwoUnitor X Z) W).inv ▷ assoc X Z W ⊗≫
        (assocNat (runit X) (𝟙 Z) (𝟙 W)).hom ⊗≫ assoc (X ⊗ unitObj B) Z W ◁ (tensorIdRight (runit X) Z W).hom ⊗≫
        assoc (X ⊗ unitObj B) Z W ◁ (middleTwoUnitor X (Z ⊗ W)).hom ⊗≫ 𝟙 _ := by
        rw [ax]; bicategory
    _ = 𝟙 _ ⊗≫ ((tensorRightIso₁₂ (middleTwoUnitor X Z) W).hom ▷ assoc X Z W ≫
          (tensorRightIso₁₂ (middleTwoUnitor X Z) W).inv ▷ assoc X Z W) ⊗≫
        (assocNat (runit X) (𝟙 Z) (𝟙 W)).hom ⊗≫ assoc (X ⊗ unitObj B) Z W ◁ (tensorIdRight (runit X) Z W).hom ⊗≫
        assoc (X ⊗ unitObj B) Z W ◁ (middleTwoUnitor X (Z ⊗ W)).hom ⊗≫ 𝟙 _ := by
        rw [whiskerLeft_hom_inv]; bicategory
    _ = _ := by rw [hom_inv_whiskerRight]; bicategory

end Cattrace.MonoidalBicategory
