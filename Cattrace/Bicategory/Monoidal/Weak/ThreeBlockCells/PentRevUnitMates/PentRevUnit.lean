import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentRevDemate

/-!
# `pentRev` behind the unit of the pentagon's source word (part of `Weak/ThreeBlockCells/PentRevUnitMates`)

G3 hand PX, 2026-12-02; for `unit_XIZW_assocInv_form`, `unit_XYIW_assocInv_form`. The landed `pentRev_demate` (`pentRev` is the demate
of `π⁻¹`), rearranged into the form the master step `demate_master` takes: the unit of the source word `F = (a ⊗ U) ⊙ a ⊙ (U ⊗ a)`
(with its inverse word right-nested, as in the source of `pentRev`), then `π ▷ F•`, then `G ◁ π•`, is the unit of the target word
`G = a ⊙ a`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **`pentRev` behind the units**: `η_F ; (π ▷ F•) ; (G ◁ π•) = η_G`. -/
theorem pentRev_unit_demate (X Y Z W : B) :
    (compUnit₂ (whiskerRightEquivUnit (assocUnit X Y Z) W)
          (compUnit₂ (assocUnit X (Y ⊗ Z) W) (whiskerLeftEquivUnit X (assocUnit Y Z W))) ≪≫
        whiskerLeftIso (pentSrc X Y Z W)
          (α_ (𝟙 X ⊗ₘ assocInv Y Z W) (assocInv X (Y ⊗ Z) W) (assocInv X Y Z ⊗ₘ 𝟙 W))).hom ≫
        (pentagonator X Y Z W).hom ▷ ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)) ≫
        pentTgt X Y Z W ◁ (pentRev X Y Z W).hom =
      (compUnit₂ (assocUnit (X ⊗ Y) Z W) (assocUnit X Y (Z ⊗ W))).hom := by
  have h := pentRev_demate X Y Z W
  rw [← cancel_mono (compUnit₂ (assocUnit (X ⊗ Y) Z W) (assocUnit X Y (Z ⊗ W))).inv, Iso.hom_inv_id]
  calc _ = (compUnit₂ (whiskerRightEquivUnit (assocUnit X Y Z) W)
          (compUnit₂ (assocUnit X (Y ⊗ Z) W) (whiskerLeftEquivUnit X (assocUnit Y Z W)))).hom ⊗≫
        (pentagonator X Y Z W).hom ▷ ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)) ≫
        ((assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ◁ (pentRev X Y Z W).hom ⊗≫
          (compUnit₂ (assocUnit (X ⊗ Y) Z W) (assocUnit X Y (Z ⊗ W))).inv) := by
        simp only [Iso.trans_hom, whiskerLeftIso_hom]
        bicategory
    _ = (compUnit₂ (whiskerRightEquivUnit (assocUnit X Y Z) W)
          (compUnit₂ (assocUnit X (Y ⊗ Z) W) (whiskerLeftEquivUnit X (assocUnit Y Z W)))).hom ⊗≫
        ((pentagonator X Y Z W).hom ▷ ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)) ≫
          (pentagonator X Y Z W).inv ▷ ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W))) ⊗≫
        (compUnit₂ (whiskerRightEquivUnit (assocUnit X Y Z) W)
          (compUnit₂ (assocUnit X (Y ⊗ Z) W) (whiskerLeftEquivUnit X (assocUnit Y Z W)))).inv := by
        rw [h]
        bicategory
    _ = (compUnit₂ (whiskerRightEquivUnit (assocUnit X Y Z) W)
          (compUnit₂ (assocUnit X (Y ⊗ Z) W) (whiskerLeftEquivUnit X (assocUnit Y Z W)))).hom ≫
        (compUnit₂ (whiskerRightEquivUnit (assocUnit X Y Z) W)
          (compUnit₂ (assocUnit X (Y ⊗ Z) W) (whiskerLeftEquivUnit X (assocUnit Y Z W)))).inv := by
        rw [hom_inv_whiskerRight]
        bicategory
    _ = _ := Iso.hom_inv_id _

end Cattrace.MonoidalBicategory
