import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocInvNatSymmVmateWeak
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.BraidNatMate
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.TriangleKitLean
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fTFBa

/-!
# Kit of BRK-B(R|A′): three frame mates for the boundary between a Breen slide and the slide across `a•`

Toolkit module of the brick `slideBoundaryRAi_eq_NF` (BrickSlideBoundaryRAi; G1 hand SU2, 2026-11-18 and 2026-12-02; used by
`lem_cyclic_shift_braiding_syllepsis_compat`, Stage 3, normal form of `Λ_R`, boundary c4 | c5 of the slide block), generic in a monoidal
bicategory; the unit-side twins of the mates of Region6f4b₅k. At the boundary between the Breen slide of a strand across `b ⊗ Z` and its
slide across `a•`, the closing hexagons of the one cancel the opening hexagons of the other only after the unit frames around them are
re-mated:
* `assocUnit_inv_whiskerRight_eq`: the zigzag of `a ⊣ a•` as a rewrite — the unit inverse removing `a a•` before a trailing `a` is the counit
  removing `a• a` after a leading `a`.
* `assocNat_inv_unitInv_eq_assocInvNat` (M1′): `a`'s naturality square moving a letter across `a`, then the unit inverse removing the trailing
  `a a•`, is `a•`'s naturality square under the leading `a`, then the unit inverse removing that `a a•` (`assocInvNat_symm_eq_vmate_weak` and
  the zigzag).
* `pentagonator_inv_whiskerRightUnitInv_eq` (K2): the inverse form of W-M3 (`pentagonator_whiskerRightUnit_eq`, Region6f4b₅k) — the unit
  inverse of `a ⊗ T` removing its pair before the pentagon's target, then `π⁻¹`, is `a ⊗ T` whiskering the inverse of the first variation of
  `π` (an instance of FBΘ-0 `unit_hom_eq_whiskerLeft_varSrcFirst`, Region6fTFBa).
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory
namespace Cattrace.MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The zigzag of `a ⊣ a•` as a rewrite: the unit inverse removing `a a•` before a trailing `a` is the counit removing `a• a` after a leading `a`. -/
theorem assocUnit_inv_whiskerRight_eq (X Y Z : B) :
    (assocUnit X Y Z).inv ▷ assoc X Y Z =
      (α_ (assoc X Y Z) (assocInv X Y Z) (assoc X Y Z)).hom ≫ assoc X Y Z ◁ (assocCounit X Y Z).hom ≫
        (ρ_ (assoc X Y Z)).hom ≫ (λ_ (assoc X Y Z)).inv := by
  have zig := zigzag_inv_of_left_triangle (assocUnit X Y Z) (assocCounit X Y Z) (assocUnit_assocCounit_left X Y Z)
  rw [← zig]; simp only [whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc]

/-- M1′: `a`'s naturality square moving a letter across `a`, then the unit inverse removing the trailing `a a•`, is `a•`'s square
(the letter across `a•`) under the leading `a`, then the unit inverse removing that `a a•`. -/
theorem assocNat_inv_unitInv_eq_assocInvNat {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    𝟙 (assoc X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h)) ≫ assocInv X' Y' Z') ⊗≫
        (assocNat f g h).inv ▷ assocInv X' Y' Z' ⊗≫
        ((f ⊗ₘ g) ⊗ₘ h) ◁ (assocUnit X' Y' Z').inv ⊗≫
        𝟙 ((f ⊗ₘ g) ⊗ₘ h) =
      𝟙 (assoc X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h)) ≫ assocInv X' Y' Z') ⊗≫
        assoc X Y Z ◁ (assocInvNat f g h).hom ⊗≫
        (assocUnit X Y Z).inv ▷ ((f ⊗ₘ g) ⊗ₘ h) ⊗≫
        𝟙 ((f ⊗ₘ g) ⊗ₘ h) := by
  have h' : (assocInvNat f g h).hom =
      (vmate (assocCounit X Y Z) (assocUnit X' Y' Z') (assocNat f g h).symm).inv := by
    rw [← assocInvNat_symm_eq_vmate_weak f g h]; rfl
  have zig := zigzag_inv_of_left_triangle (assocUnit X Y Z) (assocCounit X Y Z) (assocUnit_assocCounit_left X Y Z)
  rw [h']
  simp only [vmate, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_symm_eq, Category.assoc]
  symm
  calc _ = 𝟙 (assoc X Y Z ≫ (f ⊗ₘ g ⊗ₘ h) ≫ assocInv X' Y' Z') ⊗≫
        (assoc X Y Z ◁ (assocCounit X Y Z).inv) ▷ ((f ⊗ₘ g ⊗ₘ h) ≫ assocInv X' Y' Z') ⊗≫
        (assoc X Y Z ≫ assocInv X Y Z) ◁ ((assocNat f g h).inv ▷ assocInv X' Y' Z') ⊗≫
        (assoc X Y Z ≫ assocInv X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h)) ◁ (assocUnit X' Y' Z').inv ⊗≫
        (assocUnit X Y Z).inv ▷ ((f ⊗ₘ g) ⊗ₘ h) ⊗≫
        𝟙 ((f ⊗ₘ g) ⊗ₘ h) := by
          bicategory
    _ = 𝟙 (assoc X Y Z ≫ (f ⊗ₘ g ⊗ₘ h) ≫ assocInv X' Y' Z') ⊗≫
        (assoc X Y Z ◁ (assocCounit X Y Z).inv) ▷ ((f ⊗ₘ g ⊗ₘ h) ≫ assocInv X' Y' Z') ⊗≫
        (assoc X Y Z ≫ assocInv X Y Z) ◁ ((assocNat f g h).inv ▷ assocInv X' Y' Z') ⊗≫
        ((assoc X Y Z ≫ assocInv X Y Z) ◁ (((f ⊗ₘ g) ⊗ₘ h) ◁ (assocUnit X' Y' Z').inv) ≫
          (assocUnit X Y Z).inv ▷ (((f ⊗ₘ g) ⊗ₘ h) ≫ 𝟙 ((X' ⊗ Y') ⊗ Z'))) ⊗≫
        𝟙 ((f ⊗ₘ g) ⊗ₘ h) := by
          bicategory
    _ = 𝟙 (assoc X Y Z ≫ (f ⊗ₘ g ⊗ₘ h) ≫ assocInv X' Y' Z') ⊗≫
        (assoc X Y Z ◁ (assocCounit X Y Z).inv) ▷ ((f ⊗ₘ g ⊗ₘ h) ≫ assocInv X' Y' Z') ⊗≫
        (assoc X Y Z ≫ assocInv X Y Z) ◁ ((assocNat f g h).inv ▷ assocInv X' Y' Z') ⊗≫
        ((assocUnit X Y Z).inv ▷ (((f ⊗ₘ g) ⊗ₘ h) ≫ assoc X' Y' Z' ≫ assocInv X' Y' Z') ≫
          𝟙 ((X ⊗ Y) ⊗ Z) ◁ (((f ⊗ₘ g) ⊗ₘ h) ◁ (assocUnit X' Y' Z').inv)) ⊗≫
        𝟙 ((f ⊗ₘ g) ⊗ₘ h) := by
          rw [whisker_exchange]
    _ = 𝟙 (assoc X Y Z ≫ (f ⊗ₘ g ⊗ₘ h) ≫ assocInv X' Y' Z') ⊗≫
        (assoc X Y Z ◁ (assocCounit X Y Z).inv) ▷ ((f ⊗ₘ g ⊗ₘ h) ≫ assocInv X' Y' Z') ⊗≫
        ((assoc X Y Z ≫ assocInv X Y Z) ◁ ((assocNat f g h).inv ▷ assocInv X' Y' Z') ≫
          (assocUnit X Y Z).inv ▷ ((((f ⊗ₘ g) ⊗ₘ h) ≫ assoc X' Y' Z') ≫ assocInv X' Y' Z')) ⊗≫
        ((f ⊗ₘ g) ⊗ₘ h) ◁ (assocUnit X' Y' Z').inv ⊗≫
        𝟙 ((f ⊗ₘ g) ⊗ₘ h) := by
          bicategory
    _ = 𝟙 (assoc X Y Z ≫ (f ⊗ₘ g ⊗ₘ h) ≫ assocInv X' Y' Z') ⊗≫
        (assoc X Y Z ◁ (assocCounit X Y Z).inv) ▷ ((f ⊗ₘ g ⊗ₘ h) ≫ assocInv X' Y' Z') ⊗≫
        ((assocUnit X Y Z).inv ▷ ((assoc X Y Z ≫ (f ⊗ₘ g ⊗ₘ h)) ≫ assocInv X' Y' Z') ≫
          𝟙 ((X ⊗ Y) ⊗ Z) ◁ ((assocNat f g h).inv ▷ assocInv X' Y' Z')) ⊗≫
        ((f ⊗ₘ g) ⊗ₘ h) ◁ (assocUnit X' Y' Z').inv ⊗≫
        𝟙 ((f ⊗ₘ g) ⊗ₘ h) := by
          rw [whisker_exchange]
    _ = 𝟙 (assoc X Y Z ≫ (f ⊗ₘ g ⊗ₘ h) ≫ assocInv X' Y' Z') ⊗≫
        (assoc X Y Z ◁ (assocCounit X Y Z).inv ≫ (α_ (assoc X Y Z) (assocInv X Y Z) (assoc X Y Z)).inv ≫
          (assocUnit X Y Z).inv ▷ assoc X Y Z) ▷ ((f ⊗ₘ g ⊗ₘ h) ≫ assocInv X' Y' Z') ⊗≫
        (assocNat f g h).inv ▷ assocInv X' Y' Z' ⊗≫
        ((f ⊗ₘ g) ⊗ₘ h) ◁ (assocUnit X' Y' Z').inv ⊗≫
        𝟙 ((f ⊗ₘ g) ⊗ₘ h) := by
          bicategory
    _ = _ := by
          rw [zig]; bicategory

/-- K2: the inverse form of W-M3 — the unit inverse of `a_{P,Q,R} ⊗ T` removing its pair before `pentTgt`, then `π⁻¹`, is `a_{P,Q,R} ⊗ T`
whiskering the inverse of the first variation of `π`. -/
theorem pentagonator_inv_whiskerRightUnitInv_eq (P Q R T : B) :
    (whiskerRightEquivUnit (assocUnit P Q R) T).inv ▷ pentTgt P Q R T ≫ (λ_ (pentTgt P Q R T)).hom ≫ (pentagonator P Q R T).inv =
      (α_ (assoc P Q R ⊗ₘ 𝟙 T) (assocInv P Q R ⊗ₘ 𝟙 T) (pentTgt P Q R T)).hom ≫
        (assoc P Q R ⊗ₘ 𝟙 T) ◁ (varSrcFirst (whiskerRightEquivCounit (assocCounit P Q R) T) (pentagonator P Q R T)).inv := by
  have h := Cattrace.BraidedMonoidalBicategory.unit_hom_eq_whiskerLeft_varSrcFirst (whiskerRightEquivUnit (assocUnit P Q R) T)
    (whiskerRightEquivCounit (assocCounit P Q R) T) (whiskerRightEquiv_assoc_left_triangle P Q R T) (pentagonator P Q R T)
  rw [← cancel_epi ((pentagonator P Q R T).hom ≫ (λ_ (pentTgt P Q R T)).inv ≫ (whiskerRightEquivUnit (assocUnit P Q R) T).hom ▷ pentTgt P Q R T)]
  conv_rhs => rw [h]
  simp only [Category.assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, whiskerLeft_hom_inv]

end Cattrace.MonoidalBicategory
