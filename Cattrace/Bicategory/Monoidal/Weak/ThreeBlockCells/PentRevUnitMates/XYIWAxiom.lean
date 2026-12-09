import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic

/-!
# U3 read from `r ⊙ a` (part of `Weak/ThreeBlockCells/PentRevUnitMates`)

G3 hand PX, 2026-12-02; for `unit_XYIW_assocInv_form`. The class axiom `unit_XYIW X Y W` with its two inverted cells carried to the
other side: `(ρ_{X,Y} ⊗ U_W) ▷ a ; f₁ ◁ a_{(U,R_Y,U)} ; f₁ ⊙ f₂ ◁ (U_X ⊗ μ_{Y,W}) ; π ▷ k = μ_{X⊗Y,W} ▷ a ; a₁ ◁ (unit constraint ; a_{(U,U,L_W)})`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- Stay's U3 with every cell in its `hom` direction. -/
theorem unit_XYIW_hom_form (X Y W : B) :
    (𝟙 _ ⊗≫ (tensorRightIso₁₂ (rightTwoUnitor X Y) W).hom ▷ assoc X Y W ⊗≫
        (assoc X Y (unitObj B) ⊗ₘ 𝟙 W) ◁ (assocNat (𝟙 X) (runit Y) (𝟙 W)).hom ⊗≫
        (assoc X Y (unitObj B) ⊗ₘ 𝟙 W) ◁ assoc X (Y ⊗ unitObj B) W ◁ (tensorLeftIso₁₂ X (middleTwoUnitor Y W)).hom ⊗≫
        (pentagonator X Y (unitObj B) W).hom ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ lunit W)) ⊗≫ 𝟙 _ :
      (runit (X ⊗ Y) ⊗ₘ 𝟙 W) ≫ assoc X Y W ⟶
        (assoc (X ⊗ Y) (unitObj B) W ≫ assoc X Y (unitObj B ⊗ W)) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ lunit W))) =
      𝟙 _ ⊗≫ (middleTwoUnitor (X ⊗ Y) W).hom ▷ assoc X Y W ⊗≫
        assoc (X ⊗ Y) (unitObj B) W ◁ ((tensorIdLeft X Y (lunit W)).inv ▷ assoc X Y W ≫
          (assocNat (𝟙 X) (𝟙 Y) (lunit W)).hom) ⊗≫ 𝟙 _ := by
  have ax := unit_XYIW X Y W
  calc _ = 𝟙 _ ⊗≫ (tensorRightIso₁₂ (rightTwoUnitor X Y) W).hom ▷ assoc X Y W ⊗≫
        (assoc X Y (unitObj B) ⊗ₘ 𝟙 W) ◁ (assocNat (𝟙 X) (runit Y) (𝟙 W)).hom ⊗≫
        ((assoc X Y (unitObj B) ⊗ₘ 𝟙 W) ◁ assoc X (Y ⊗ unitObj B) W ◁ (tensorLeftIso₁₂ X (middleTwoUnitor Y W)).hom ⊗≫
          (pentagonator X Y (unitObj B) W).hom ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ lunit W)) ⊗≫
          𝟙 (assoc (X ⊗ Y) (unitObj B) W ≫ assoc X Y (unitObj B ⊗ W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ lunit W)))) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (tensorRightIso₁₂ (rightTwoUnitor X Y) W).hom ▷ assoc X Y W ⊗≫
        ((assoc X Y (unitObj B) ⊗ₘ 𝟙 W) ◁ (assocNat (𝟙 X) (runit Y) (𝟙 W)).hom ≫
          (assoc X Y (unitObj B) ⊗ₘ 𝟙 W) ◁ (assocNat (𝟙 X) (runit Y) (𝟙 W)).inv) ⊗≫
        (tensorRightIso₁₂ (rightTwoUnitor X Y) W).inv ▷ assoc X Y W ⊗≫
        (middleTwoUnitor (X ⊗ Y) W).hom ▷ assoc X Y W ⊗≫
        assoc (X ⊗ Y) (unitObj B) W ◁ ((tensorIdLeft X Y (lunit W)).inv ▷ assoc X Y W ≫
          (assocNat (𝟙 X) (𝟙 Y) (lunit W)).hom) ⊗≫ 𝟙 _ := by
        rw [ax]; bicategory
    _ = 𝟙 _ ⊗≫ ((tensorRightIso₁₂ (rightTwoUnitor X Y) W).hom ▷ assoc X Y W ≫
          (tensorRightIso₁₂ (rightTwoUnitor X Y) W).inv ▷ assoc X Y W) ⊗≫
        (middleTwoUnitor (X ⊗ Y) W).hom ▷ assoc X Y W ⊗≫
        assoc (X ⊗ Y) (unitObj B) W ◁ ((tensorIdLeft X Y (lunit W)).inv ▷ assoc X Y W ≫
          (assocNat (𝟙 X) (𝟙 Y) (lunit W)).hom) ⊗≫ 𝟙 _ := by
        rw [whiskerLeft_hom_inv]; bicategory
    _ = _ := by rw [hom_inv_whiskerRight]; bicategory

end Cattrace.MonoidalBicategory
