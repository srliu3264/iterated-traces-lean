import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocInvNatSymmVmateWeak
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.BraidNatMate
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.TriangleKitLean
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fTFBa

/-!
# Region 6f₄b₅k: three frame mates for the boundaries of the slide block

Toolkit module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand SU2, 2026-11-18; Stage 3 M-half (A), Region6f4b, normal form of
`Λ_R`), generic in a monoidal bicategory. At each boundary between two letter slides of `S`, the hexagon closings of one brick cancel the
openings of the next only after the unit frames around them are re-mated so that the partner cells act on the same letters:
* `assocInvNat_eq_counit_counitInv_assocNat` (M1): a counit removing `a• a` after a letter, a counit inverse inserting `a• a` before it and
  `a`'s naturality square moving the letter across `a` compose to `a•`'s naturality square (the letter across `a•`), the trailing `a` untouched
  (`assocInvNat_symm_eq_vmate_weak` and the zigzag of `a ⊣ a•`).
* `pentagonator_inv_unit_eq` (W-M2), `pentagonator_whiskerRightUnit_eq` (W-M3): `π⁻¹` (resp. `π`) followed by the unit inserting the pair of its
  first source letter in front is that letter whiskering the first variation of `π⁻¹` (resp. `π`) along it — instances of FBΘ-0
  `unit_hom_eq_whiskerLeft_varSrcFirst` (Region6fTFBa) at the triangles of `a ⊣ a•` and of `a ⊗ T ⊣ a• ⊗ T`.
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory
namespace Cattrace.MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- M1: the counit removing `a• a` after a letter, the counit inverse inserting `a• a` before it and `a`'s naturality square
moving the letter across `a` compose to `a•`'s naturality square (the letter across `a•`) with the trailing `a` untouched. -/
theorem assocInvNat_eq_counit_counitInv_assocNat {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    𝟙 ((f ⊗ₘ (g ⊗ₘ h)) ≫ assocInv X' Y' Z' ≫ assoc X' Y' Z') ⊗≫
        (f ⊗ₘ (g ⊗ₘ h)) ◁ (assocCounit X' Y' Z').hom ⊗≫
        (assocCounit X Y Z).inv ▷ (f ⊗ₘ (g ⊗ₘ h)) ⊗≫
        assocInv X Y Z ◁ (assocNat f g h).inv ⊗≫
        𝟙 (assocInv X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h) ≫ assoc X' Y' Z') =
      𝟙 ((f ⊗ₘ (g ⊗ₘ h)) ≫ assocInv X' Y' Z' ≫ assoc X' Y' Z') ⊗≫
        (assocInvNat f g h).hom ▷ assoc X' Y' Z' ⊗≫
        𝟙 (assocInv X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h) ≫ assoc X' Y' Z') := by
  have h' : (assocInvNat f g h).hom =
      (vmate (assocCounit X Y Z) (assocUnit X' Y' Z') (assocNat f g h).symm).inv := by
    rw [← assocInvNat_symm_eq_vmate_weak f g h]; rfl
  have zig := zigzag_inv_of_left_triangle (assocUnit X' Y' Z') (assocCounit X' Y' Z') (assocUnit_assocCounit_left X' Y' Z')
  have zig' : (assocUnit X' Y' Z').inv ▷ assoc X' Y' Z' =
      (α_ (assoc X' Y' Z') (assocInv X' Y' Z') (assoc X' Y' Z')).hom ≫ assoc X' Y' Z' ◁ (assocCounit X' Y' Z').hom ≫
        (ρ_ (assoc X' Y' Z')).hom ≫ (λ_ (assoc X' Y' Z')).inv := by
    rw [← zig]; simp only [whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc]
  rw [h']
  simp only [vmate, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_symm_eq, Category.assoc]
  symm
  calc _ = 𝟙 ((f ⊗ₘ g ⊗ₘ h) ≫ assocInv X' Y' Z' ≫ assoc X' Y' Z') ⊗≫
        (assocCounit X Y Z).inv ▷ ((f ⊗ₘ g ⊗ₘ h) ≫ assocInv X' Y' Z' ≫ assoc X' Y' Z') ⊗≫
        assocInv X Y Z ◁ ((assocNat f g h).inv ▷ (assocInv X' Y' Z' ≫ assoc X' Y' Z')) ⊗≫
        (assocInv X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h)) ◁ ((assocUnit X' Y' Z').inv ▷ assoc X' Y' Z') ⊗≫
        𝟙 (assocInv X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h) ≫ assoc X' Y' Z') := by
          bicategory
    _ = 𝟙 ((f ⊗ₘ g ⊗ₘ h) ≫ assocInv X' Y' Z' ≫ assoc X' Y' Z') ⊗≫
        (assocCounit X Y Z).inv ▷ ((f ⊗ₘ g ⊗ₘ h) ≫ assocInv X' Y' Z' ≫ assoc X' Y' Z') ⊗≫
        assocInv X Y Z ◁ ((assocNat f g h).inv ▷ (assocInv X' Y' Z' ≫ assoc X' Y' Z')) ⊗≫
        (assocInv X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h)) ◁
          ((α_ (assoc X' Y' Z') (assocInv X' Y' Z') (assoc X' Y' Z')).hom ≫ assoc X' Y' Z' ◁ (assocCounit X' Y' Z').hom ≫
            (ρ_ (assoc X' Y' Z')).hom ≫ (λ_ (assoc X' Y' Z')).inv) ⊗≫
        𝟙 (assocInv X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h) ≫ assoc X' Y' Z') := by
          rw [zig']
    _ = 𝟙 ((f ⊗ₘ g ⊗ₘ h) ≫ assocInv X' Y' Z' ≫ assoc X' Y' Z') ⊗≫
        (assocCounit X Y Z).inv ▷ ((f ⊗ₘ g ⊗ₘ h) ≫ assocInv X' Y' Z' ≫ assoc X' Y' Z') ⊗≫
        assocInv X Y Z ◁ ((assocNat f g h).inv ▷ _ ≫ _ ◁ (assocCounit X' Y' Z').hom) ⊗≫
        𝟙 (assocInv X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h) ≫ assoc X' Y' Z') := by
          bicategory
    _ = 𝟙 ((f ⊗ₘ g ⊗ₘ h) ≫ assocInv X' Y' Z' ≫ assoc X' Y' Z') ⊗≫
        (assocCounit X Y Z).inv ▷ ((f ⊗ₘ g ⊗ₘ h) ≫ assocInv X' Y' Z' ≫ assoc X' Y' Z') ⊗≫
        assocInv X Y Z ◁ (_ ◁ (assocCounit X' Y' Z').hom ≫ (assocNat f g h).inv ▷ _) ⊗≫
        𝟙 (assocInv X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h) ≫ assoc X' Y' Z') := by
          rw [← whisker_exchange]
    _ = 𝟙 ((f ⊗ₘ g ⊗ₘ h) ≫ assocInv X' Y' Z' ≫ assoc X' Y' Z') ⊗≫
        (((assocCounit X Y Z).inv ▷ (f ⊗ₘ g ⊗ₘ h)) ▷ _ ≫ _ ◁ (assocCounit X' Y' Z').hom) ⊗≫
        assocInv X Y Z ◁ (assocNat f g h).inv ⊗≫
        𝟙 (assocInv X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h) ≫ assoc X' Y' Z') := by
          bicategory
    _ = 𝟙 ((f ⊗ₘ g ⊗ₘ h) ≫ assocInv X' Y' Z' ≫ assoc X' Y' Z') ⊗≫
        (_ ◁ (assocCounit X' Y' Z').hom ≫ ((assocCounit X Y Z).inv ▷ (f ⊗ₘ g ⊗ₘ h)) ▷ _) ⊗≫
        assocInv X Y Z ◁ (assocNat f g h).inv ⊗≫
        𝟙 (assocInv X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h) ≫ assoc X' Y' Z') := by
          rw [← whisker_exchange]
    _ = _ := by
          bicategory

/-- W-M2: `π⁻¹` on `a_{PQ,R,T} · a_{P,Q,RT}` then the unit inserting `a_{PQ,R,T} · a•_{PQ,R,T}` in front is `a_{PQ,R,T}` whiskering the
first-variation of `π⁻¹` along `a_{PQ,R,T}` (the inner cell of `pentVar₂`). -/
theorem pentagonator_inv_unit_eq (P Q R T : B) :
    (pentagonator P Q R T).inv ≫ (λ_ _).inv ≫ (assocUnit (P ⊗ Q) R T).hom ▷ _ =
      assoc (P ⊗ Q) R T ◁ (varSrcFirst (assocCounit (P ⊗ Q) R T) (pentagonator P Q R T).symm).hom ≫ (α_ _ _ _).inv :=
  Cattrace.BraidedMonoidalBicategory.unit_hom_eq_whiskerLeft_varSrcFirst (assocUnit (P ⊗ Q) R T) (assocCounit (P ⊗ Q) R T)
    (assocUnit_assocCounit_left (P ⊗ Q) R T) (pentagonator P Q R T).symm

/-- W-M3: `π` on `(a_{P,Q,R} ⊗ T) · a_{P,QR,T} · (P ⊗ a_{Q,R,T})` then the unit inserting `(a_{P,Q,R} ⊗ T) · (a•_{P,Q,R} ⊗ T)` in front
is `(a_{P,Q,R} ⊗ T)` whiskering the first-variation of `π` along `a_{P,Q,R} ⊗ T`. -/
theorem pentagonator_whiskerRightUnit_eq (P Q R T : B) :
    (pentagonator P Q R T).hom ≫ (λ_ _).inv ≫ (whiskerRightEquivUnit (assocUnit P Q R) T).hom ▷ _ =
      (assoc P Q R ⊗ₘ 𝟙 T) ◁ (varSrcFirst (whiskerRightEquivCounit (assocCounit P Q R) T) (pentagonator P Q R T)).hom ≫
        (α_ _ _ _).inv :=
  Cattrace.BraidedMonoidalBicategory.unit_hom_eq_whiskerLeft_varSrcFirst (whiskerRightEquivUnit (assocUnit P Q R) T) (whiskerRightEquivCounit (assocCounit P Q R) T)
    (whiskerRightEquiv_assoc_left_triangle P Q R T) (pentagonator P Q R T)


end Cattrace.MonoidalBicategory
