import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocInvNatSymmVmateWeakMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTrianglesMirror
import Cattrace.Bicategory.Monoidal.BraidNatMate
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fTFBa

/-!
# Region 6f₄b₅k of the MIRROR mate identity: three frame mates for the boundaries of the slide block

Toolkit module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02): the mirror of SU2's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4b5k` (md5 6dd5b90e), generic in a monoidal bicategory; each declaration is the letterwise
mirror of SU2's at the same argument list:
* `assocNat_eq_unitInv_unit_assocInvNat` (M1ᵐ; SU2's `assocInvNat_eq_counit_counitInv_assocNat`): an inverse unit removing `a a•` after a letter, a unit
  inserting `a a•` before it and `a•`'s naturality square compose to `a`'s naturality square, the trailing `a•` untouched (G2 hand o5's
  `assocInvNat_symm_eq_vmate_weak_mirror` and the zigzag of `a• ⊣ a`, `assocUnit_assocCounit_left_mirror`);
* `pentRev_inv_counitInv_eq` (W-M2ᵐ), `pentRev_whiskerLeftCounitInv_eq` (W-M3ᵐ): `pentRev⁻¹` (resp. `pentRev`) followed by the inverse counit inserting
  the pair of its first source letter in front is that letter whiskering the first variation — instances of FBΘ-0
  `unit_hom_eq_whiskerLeft_varSrcFirst` (lower Region6fTFBa, generic) at the landed mirror triangles (ThreeBlockCells/AssocEquivTrianglesMirror).
Searched before writing (2026-12-02): no file under `lean/.sandbox/G2`, `G3`, `G4` cites `unit_hom_eq_whiskerLeft_varSrcFirst`; no twin exists.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace MonoidalBicategory
open scoped Cattrace.MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The letterwise mirror of `assocInvNat_eq_counit_counitInv_assocNat` (lower module Region6f4b5k). -/
theorem assocNat_eq_unitInv_unit_assocInvNat {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    𝟙 (((h ⊗ₘ g) ⊗ₘ f) ≫ assoc Z' Y' X' ≫ assocInv Z' Y' X') ⊗≫
      ((h ⊗ₘ g) ⊗ₘ f) ◁ (assocUnit Z' Y' X').inv ⊗≫
      (assocUnit Z Y X).hom ▷ ((h ⊗ₘ g) ⊗ₘ f) ⊗≫ assoc Z Y X ◁ (assocInvNat h g f).inv ⊗≫
      𝟙 (assoc Z Y X ≫ (h ⊗ₘ (g ⊗ₘ f)) ≫ assocInv Z' Y' X') =
      𝟙 (((h ⊗ₘ g) ⊗ₘ f) ≫ assoc Z' Y' X' ≫ assocInv Z' Y' X') ⊗≫
      (assocNat h g f).hom ▷ assocInv Z' Y' X' ⊗≫ 𝟙 (assoc Z Y X ≫ (h ⊗ₘ (g ⊗ₘ f)) ≫ assocInv Z' Y' X') := by
  have h' : (assocNat h g f).hom = (vmate ((assocUnit Z Y X).symm) ((assocCounit Z' Y' X').symm) (assocInvNat h g f).symm).inv := by
    rw [← assocInvNat_symm_eq_vmate_weak_mirror f g h]; rfl
  have zig := zigzag_inv_of_left_triangle ((assocCounit Z' Y' X').symm) ((assocUnit Z' Y' X').symm) (assocUnit_assocCounit_left_mirror X' Y' Z')
  simp only [Iso.symm_inv] at zig
  have zig' : (assocCounit Z' Y' X').hom ▷ assocInv Z' Y' X' = (α_ (assocInv Z' Y' X') (assoc Z' Y' X') (assocInv Z' Y' X')).hom ≫ assocInv Z' Y' X' ◁ (assocUnit Z' Y' X').inv ≫ (ρ_ (assocInv Z' Y' X')).hom ≫ (λ_ (assocInv Z' Y' X')).inv := by
    rw [← zig]; simp only [whiskerLeft_inv_hom_assoc, Iso.hom_inv_id_assoc]
  rw [h']
  simp only [vmate, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_symm_eq, Category.assoc]
  symm
  calc _ = 𝟙 (((h ⊗ₘ g) ⊗ₘ f) ≫ assoc Z' Y' X' ≫ assocInv Z' Y' X') ⊗≫
        (assocUnit Z Y X).hom ▷ (((h ⊗ₘ g) ⊗ₘ f) ≫ assoc Z' Y' X' ≫ assocInv Z' Y' X') ⊗≫
        assoc Z Y X ◁ ((assocInvNat h g f).inv ▷ (assoc Z' Y' X' ≫ assocInv Z' Y' X')) ⊗≫
        (assoc Z Y X ≫ (h ⊗ₘ (g ⊗ₘ f))) ◁ ((assocCounit Z' Y' X').hom ▷ assocInv Z' Y' X') ⊗≫
        𝟙 (assoc Z Y X ≫ (h ⊗ₘ (g ⊗ₘ f)) ≫ assocInv Z' Y' X') := by
          bicategory
    _ = 𝟙 (((h ⊗ₘ g) ⊗ₘ f) ≫ assoc Z' Y' X' ≫ assocInv Z' Y' X') ⊗≫
          (assocUnit Z Y X).hom ▷ (((h ⊗ₘ g) ⊗ₘ f) ≫ assoc Z' Y' X' ≫ assocInv Z' Y' X') ⊗≫
          assoc Z Y X ◁ ((assocInvNat h g f).inv ▷ (assoc Z' Y' X' ≫ assocInv Z' Y' X')) ⊗≫
          (assoc Z Y X ≫ (h ⊗ₘ (g ⊗ₘ f))) ◁ ((α_ (assocInv Z' Y' X') (assoc Z' Y' X') (assocInv Z' Y' X')).hom ≫ assocInv Z' Y' X' ◁ (assocUnit Z' Y' X').inv ≫ (ρ_ (assocInv Z' Y' X')).hom ≫ (λ_ (assocInv Z' Y' X')).inv) ⊗≫
          𝟙 (assoc Z Y X ≫ (h ⊗ₘ (g ⊗ₘ f)) ≫ assocInv Z' Y' X') := by
          rw [zig']
    _ = 𝟙 (((h ⊗ₘ g) ⊗ₘ f) ≫ assoc Z' Y' X' ≫ assocInv Z' Y' X') ⊗≫
          (assocUnit Z Y X).hom ▷ (((h ⊗ₘ g) ⊗ₘ f) ≫ assoc Z' Y' X' ≫ assocInv Z' Y' X') ⊗≫
          assoc Z Y X ◁ ((assocInvNat h g f).inv ▷ _ ≫ _ ◁ (assocUnit Z' Y' X').inv) ⊗≫
          𝟙 (assoc Z Y X ≫ (h ⊗ₘ (g ⊗ₘ f)) ≫ assocInv Z' Y' X') := by
          bicategory
    _ = 𝟙 (((h ⊗ₘ g) ⊗ₘ f) ≫ assoc Z' Y' X' ≫ assocInv Z' Y' X') ⊗≫
          (assocUnit Z Y X).hom ▷ (((h ⊗ₘ g) ⊗ₘ f) ≫ assoc Z' Y' X' ≫ assocInv Z' Y' X') ⊗≫
          assoc Z Y X ◁ (_ ◁ (assocUnit Z' Y' X').inv ≫ (assocInvNat h g f).inv ▷ _) ⊗≫
          𝟙 (assoc Z Y X ≫ (h ⊗ₘ (g ⊗ₘ f)) ≫ assocInv Z' Y' X') := by
          rw [← whisker_exchange]
    _ = 𝟙 (((h ⊗ₘ g) ⊗ₘ f) ≫ assoc Z' Y' X' ≫ assocInv Z' Y' X') ⊗≫
          (((assocUnit Z Y X).hom ▷ ((h ⊗ₘ g) ⊗ₘ f)) ▷ _ ≫ _ ◁ (assocUnit Z' Y' X').inv) ⊗≫
          assoc Z Y X ◁ (assocInvNat h g f).inv ⊗≫ 𝟙 (assoc Z Y X ≫ (h ⊗ₘ (g ⊗ₘ f)) ≫ assocInv Z' Y' X') := by
          bicategory
    _ = 𝟙 (((h ⊗ₘ g) ⊗ₘ f) ≫ assoc Z' Y' X' ≫ assocInv Z' Y' X') ⊗≫
          (_ ◁ (assocUnit Z' Y' X').inv ≫ ((assocUnit Z Y X).hom ▷ ((h ⊗ₘ g) ⊗ₘ f)) ▷ _) ⊗≫
          assoc Z Y X ◁ (assocInvNat h g f).inv ⊗≫ 𝟙 (assoc Z Y X ≫ (h ⊗ₘ (g ⊗ₘ f)) ≫ assocInv Z' Y' X') := by
          rw [← whisker_exchange]
    _ = _ := by
          bicategory

/-- The letterwise mirror of `pentagonator_inv_unit_eq` (lower module Region6f4b5k). -/
theorem pentRev_inv_counitInv_eq (P Q R T : B) :
    (pentRev T R Q P).inv ≫ (λ_ _).inv ≫ (assocCounit T R (Q ⊗ P)).inv ▷ _ =
      assocInv T R (Q ⊗ P) ◁ (varSrcFirst ((assocUnit T R (Q ⊗ P)).symm) (pentRev T R Q P).symm).hom ≫ (α_ _ _ _).inv :=
  Cattrace.BraidedMonoidalBicategory.unit_hom_eq_whiskerLeft_varSrcFirst ((assocCounit T R (Q ⊗ P)).symm) ((assocUnit T R (Q ⊗ P)).symm) (assocUnit_assocCounit_left_mirror (Q ⊗ P) R T) (pentRev T R Q P).symm

/-- The letterwise mirror of `pentagonator_whiskerRightUnit_eq` (lower module Region6f4b5k). -/
theorem pentRev_whiskerLeftCounitInv_eq (P Q R T : B) :
    (pentRev T R Q P).hom ≫ (λ_ _).inv ≫ (whiskerLeftEquivUnit T ((assocCounit R Q P).symm)).hom ▷ _ =
      (𝟙 T ⊗ₘ assocInv R Q P) ◁ (varSrcFirst (whiskerLeftEquivCounit T ((assocUnit R Q P).symm)) (pentRev T R Q P)).hom ≫ (α_ _ _ _).inv :=
  Cattrace.BraidedMonoidalBicategory.unit_hom_eq_whiskerLeft_varSrcFirst (whiskerLeftEquivUnit T ((assocCounit R Q P).symm)) (whiskerLeftEquivCounit T ((assocUnit R Q P).symm)) (whiskerRightEquiv_assocUnit_assocCounit_left_mirror P Q R T) (pentRev T R Q P)


end MonoidalBicategory
end Cattrace

