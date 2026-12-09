import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracketUpper
import Cattrace.Bicategory.VerticalMate
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocInvNatSymmVmateWeak
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentVarTensorRightAssocNatSwap
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentRevUnitMates.Zigzags

/-!
# Cells of `a•`, `μ•` behind the unit of an associator (part of `Weak/ThreeBlockCells/PentRevUnitMates`)

G3 hand PX, 2026-12-02; for `unit_XIZW_assocInv_form`, `unit_XYIW_assocInv_form`. Behind the unit of `a_{X,Y,Z}`: the square
`(assocInvNat f g h)⁻¹` is the square `assocNat f g h` with the unit of the target associator in front (`unit_vmate`, the landed
`assocInvNat_symm_eq_vmate_weak`); `μ•_{X,Y}⁻¹` is `μ_{X,Y}` (the landed `unit_whiskerLeft_varTgtFirst_cancel`), also with a 1-cell
whiskered behind.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- Behind the unit of `a_{X',Y',Z'}`-source, the square of `a•` at `(f, g, h)` is the square of `a` opened by the unit of the target. -/
theorem unit_assocInvNat_inv {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (assocUnit X Y Z).hom ▷ ((f ⊗ₘ g) ⊗ₘ h) ≫ (α_ (assoc X Y Z) (assocInv X Y Z) ((f ⊗ₘ g) ⊗ₘ h)).hom ≫
        assoc X Y Z ◁ (assocInvNat f g h).inv =
      (λ_ ((f ⊗ₘ g) ⊗ₘ h)).hom ≫ (ρ_ ((f ⊗ₘ g) ⊗ₘ h)).inv ≫ ((f ⊗ₘ g) ⊗ₘ h) ◁ (assocUnit X' Y' Z').hom ≫
        (α_ ((f ⊗ₘ g) ⊗ₘ h) (assoc X' Y' Z') (assocInv X' Y' Z')).inv ≫ (assocNat f g h).hom ▷ assocInv X' Y' Z' ≫
        (α_ (assoc X Y Z) (f ⊗ₘ (g ⊗ₘ h)) (assocInv X' Y' Z')).hom := by
  have h1 := unit_vmate (assocUnit X Y Z) (assocCounit X Y Z) (assocUnit_assocCounit_left X Y Z) (assocUnit X' Y' Z')
    (assocNat f g h).symm
  rw [← assocInvNat_symm_eq_vmate_weak] at h1
  simpa only [Iso.symm_hom, Iso.symm_inv] using h1

/-- Behind the unit of `a_{X,I,Y}`, `μ•_{X,Y}⁻¹` (whiskered by a 1-cell `c`) is `μ_{X,Y}`. -/
theorem unit_middleTwoUnitorMirror_inv (X Y : B) {P : B} (c : X ⊗ Y ⟶ P) :
    (assocUnit X (unitObj B) Y).hom ▷ ((runit X ⊗ₘ 𝟙 Y) ≫ c) ≫
        (α_ (assoc X (unitObj B) Y) (assocInv X (unitObj B) Y) ((runit X ⊗ₘ 𝟙 Y) ≫ c)).hom ≫
        assoc X (unitObj B) Y ◁ ((α_ (assocInv X (unitObj B) Y) (runit X ⊗ₘ 𝟙 Y) c).inv ≫ (middleTwoUnitorMirror X Y).inv ▷ c) =
      (λ_ ((runit X ⊗ₘ 𝟙 Y) ≫ c)).hom ≫ (middleTwoUnitor X Y).hom ▷ c ≫
        (α_ (assoc X (unitObj B) Y) (𝟙 X ⊗ₘ lunit Y) c).hom := by
  have h2 := unit_whiskerLeft_varTgtFirst_cancel (assocUnit X (unitObj B) Y) (assocCounit X (unitObj B) Y)
    (assocUnit_assocCounit_left X (unitObj B) Y) (middleTwoUnitor X Y).hom
  calc _ = 𝟙 _ ⊗≫ ((λ_ (runit X ⊗ₘ 𝟙 Y)).inv ≫ (assocUnit X (unitObj B) Y).hom ▷ (runit X ⊗ₘ 𝟙 Y) ≫
          (α_ (assoc X (unitObj B) Y) (assocInv X (unitObj B) Y) (runit X ⊗ₘ 𝟙 Y)).hom ≫
          assoc X (unitObj B) Y ◁ (assocInv X (unitObj B) Y ◁ (middleTwoUnitor X Y).hom ≫
            (α_ (assocInv X (unitObj B) Y) (assoc X (unitObj B) Y) (𝟙 X ⊗ₘ lunit Y)).inv ≫
            (assocCounit X (unitObj B) Y).hom ▷ (𝟙 X ⊗ₘ lunit Y) ≫ (λ_ (𝟙 X ⊗ₘ lunit Y)).hom)) ▷ c ⊗≫ 𝟙 _ := by
        simp only [middleTwoUnitorMirror, varTgtFirst, Iso.symm_inv, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
          whiskerRightIso_hom, Bicategory.whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = _ := by rw [h2]; bicategory

/-- Behind the unit of `a_{X,I,Y}`, `μ•_{X,Y}⁻¹` is `μ_{X,Y}`. -/
theorem unit_middleTwoUnitorMirror_inv_plain (X Y : B) :
    (assocUnit X (unitObj B) Y).hom ▷ (runit X ⊗ₘ 𝟙 Y) ≫
        (α_ (assoc X (unitObj B) Y) (assocInv X (unitObj B) Y) (runit X ⊗ₘ 𝟙 Y)).hom ≫
        assoc X (unitObj B) Y ◁ (middleTwoUnitorMirror X Y).inv =
      (λ_ (runit X ⊗ₘ 𝟙 Y)).hom ≫ (middleTwoUnitor X Y).hom := by
  have h2 := unit_whiskerLeft_varTgtFirst_cancel (assocUnit X (unitObj B) Y) (assocCounit X (unitObj B) Y)
    (assocUnit_assocCounit_left X (unitObj B) Y) (middleTwoUnitor X Y).hom
  have e1 : (middleTwoUnitorMirror X Y).inv = assocInv X (unitObj B) Y ◁ (middleTwoUnitor X Y).hom ≫
      (α_ (assocInv X (unitObj B) Y) (assoc X (unitObj B) Y) (𝟙 X ⊗ₘ lunit Y)).inv ≫
      (assocCounit X (unitObj B) Y).hom ▷ (𝟙 X ⊗ₘ lunit Y) ≫ (λ_ (𝟙 X ⊗ₘ lunit Y)).hom := by
    simp only [middleTwoUnitorMirror, varTgtFirst, Iso.symm_inv, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
      whiskerRightIso_hom]
  rw [e1]
  exact (Iso.inv_comp_eq (λ_ _)).mp h2

end Cattrace.MonoidalBicategory
