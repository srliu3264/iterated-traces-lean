import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocInvNatSymmVmateWeakMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTrianglesMirror
import Cattrace.Bicategory.Monoidal.BraidNatMate
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fTFBa

/-!
# BRK-Bᵐ(LA), right strand — kit: the frame mates

Brick for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02; CS's fit of 2026-12-02: the twin at the
lower argument lists, beside the lower brick). The right-strand twin of SU2's `BrickSlideBoundaryRAiK` (md5 469a58e3), generic in the letters: the boundary of
a right strand passing `Z ⊗ b` (the left-whiskered Breen slide) and then the slide across `a`. Every declaration is the letterwise mirror (BB's `cs/s3/gm.py`: objects reversed, `assoc ↔ assocInv`, `hexR ↔ hexS` and their variations `hexSVarFirst/Last ↔ hexRVarFirst/Last`, `hexRVar₁ ↔ hexSVar₁`, `braidNat f g ↦ braidNat gᵐ fᵐ`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`)
of SU2's declaration of the same place, statement and proof, at the same argument list (`slideBoundaryRAi… ↦ slideRBoundaryLA…`; the slides are the twins `slideRAssocInvNF`/`slideRAssocNF` of Region6f4b1ᵐ/b2ᵐ and
`slideRWhisker…FreeBreen` of Region6fT20bᵐ).
Searched before writing (2026-12-02): `grep -rln unit_hom_eq_whiskerLeft_varSrcFirst lean/.sandbox/G2 G3 G4` finds no file; G2 hand o5's
`assocCounit_inv_last_pair_mirror` (AssocCounitLastPairMirror) is a different statement (one slot, `k6Gen`), not a twin of these.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace MonoidalBicategory
open scoped Cattrace.MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The letterwise mirror of `assocUnit_inv_whiskerRight_eq` (BrickSlideBoundaryRAiK), at the same arguments. -/
theorem assocCounit_hom_whiskerRight_eq (X Y Z : B) :
    (assocCounit Z Y X).hom ▷ assocInv Z Y X = (α_ (assocInv Z Y X) (assoc Z Y X) (assocInv Z Y X)).hom ≫ assocInv Z Y X ◁ (assocUnit Z Y X).inv ≫ (ρ_ (assocInv Z Y X)).hom ≫ (λ_ (assocInv Z Y X)).inv := by
  have zig := zigzag_inv_of_left_triangle ((assocCounit Z Y X).symm) ((assocUnit Z Y X).symm) (assocUnit_assocCounit_left_mirror X Y Z)
  simp only [Iso.symm_inv] at zig
  rw [← zig]; simp only [whiskerLeft_inv_hom_assoc, Iso.hom_inv_id_assoc]

/-- The letterwise mirror of `assocNat_inv_unitInv_eq_assocInvNat` (BrickSlideBoundaryRAiK), at the same arguments. -/
theorem assocInvNat_inv_counit_eq_assocNat {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    𝟙 (assocInv Z Y X ≫ ((h ⊗ₘ g) ⊗ₘ f) ≫ assoc Z' Y' X') ⊗≫
      (assocInvNat h g f).inv ▷ assoc Z' Y' X' ⊗≫ (h ⊗ₘ (g ⊗ₘ f)) ◁ (assocCounit Z' Y' X').hom ⊗≫
      𝟙 (h ⊗ₘ (g ⊗ₘ f)) = 𝟙 (assocInv Z Y X ≫ ((h ⊗ₘ g) ⊗ₘ f) ≫ assoc Z' Y' X') ⊗≫
      assocInv Z Y X ◁ (assocNat h g f).hom ⊗≫ (assocCounit Z Y X).hom ▷ (h ⊗ₘ (g ⊗ₘ f)) ⊗≫
      𝟙 (h ⊗ₘ (g ⊗ₘ f)) := by
  have h' : (assocNat h g f).hom = (vmate ((assocUnit Z Y X).symm) ((assocCounit Z' Y' X').symm) (assocInvNat h g f).symm).inv := by
    rw [← assocInvNat_symm_eq_vmate_weak_mirror f g h]; rfl
  have zig := zigzag_inv_of_left_triangle ((assocCounit Z Y X).symm) ((assocUnit Z Y X).symm) (assocUnit_assocCounit_left_mirror X Y Z)
  simp only [Iso.symm_inv] at zig
  rw [h']
  simp only [vmate, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_symm_eq, Category.assoc]
  symm
  calc _ = 𝟙 (assocInv Z Y X ≫ ((h ⊗ₘ g) ⊗ₘ f) ≫ assoc Z' Y' X') ⊗≫
        (assocInv Z Y X ◁ (assocUnit Z Y X).hom) ▷ (((h ⊗ₘ g) ⊗ₘ f) ≫ assoc Z' Y' X') ⊗≫
        (assocInv Z Y X ≫ assoc Z Y X) ◁ ((assocInvNat h g f).inv ▷ assoc Z' Y' X') ⊗≫
        (assocInv Z Y X ≫ assoc Z Y X ≫ (h ⊗ₘ (g ⊗ₘ f))) ◁ (assocCounit Z' Y' X').hom ⊗≫
        (assocCounit Z Y X).hom ▷ (h ⊗ₘ (g ⊗ₘ f)) ⊗≫
        𝟙 (h ⊗ₘ (g ⊗ₘ f)) := by
          bicategory
    _ = 𝟙 (assocInv Z Y X ≫ ((h ⊗ₘ g) ⊗ₘ f) ≫ assoc Z' Y' X') ⊗≫
          (assocInv Z Y X ◁ (assocUnit Z Y X).hom) ▷ (((h ⊗ₘ g) ⊗ₘ f) ≫ assoc Z' Y' X') ⊗≫
          (assocInv Z Y X ≫ assoc Z Y X) ◁ ((assocInvNat h g f).inv ▷ assoc Z' Y' X') ⊗≫
          ((assocInv Z Y X ≫ assoc Z Y X) ◁ ((h ⊗ₘ (g ⊗ₘ f)) ◁ (assocCounit Z' Y' X').hom) ≫ (assocCounit Z Y X).hom ▷ ((h ⊗ₘ (g ⊗ₘ f)) ≫ 𝟙 (Z' ⊗ (Y' ⊗ X')))) ⊗≫
          𝟙 (h ⊗ₘ (g ⊗ₘ f)) := by
          bicategory
    _ = 𝟙 (assocInv Z Y X ≫ ((h ⊗ₘ g) ⊗ₘ f) ≫ assoc Z' Y' X') ⊗≫
          (assocInv Z Y X ◁ (assocUnit Z Y X).hom) ▷ (((h ⊗ₘ g) ⊗ₘ f) ≫ assoc Z' Y' X') ⊗≫
          (assocInv Z Y X ≫ assoc Z Y X) ◁ ((assocInvNat h g f).inv ▷ assoc Z' Y' X') ⊗≫
          ((assocCounit Z Y X).hom ▷ ((h ⊗ₘ (g ⊗ₘ f)) ≫ assocInv Z' Y' X' ≫ assoc Z' Y' X') ≫ 𝟙 (Z ⊗ (Y ⊗ X)) ◁ ((h ⊗ₘ (g ⊗ₘ f)) ◁ (assocCounit Z' Y' X').hom)) ⊗≫
          𝟙 (h ⊗ₘ (g ⊗ₘ f)) := by
          rw [whisker_exchange]
    _ = 𝟙 (assocInv Z Y X ≫ ((h ⊗ₘ g) ⊗ₘ f) ≫ assoc Z' Y' X') ⊗≫
          (assocInv Z Y X ◁ (assocUnit Z Y X).hom) ▷ (((h ⊗ₘ g) ⊗ₘ f) ≫ assoc Z' Y' X') ⊗≫
          ((assocInv Z Y X ≫ assoc Z Y X) ◁ ((assocInvNat h g f).inv ▷ assoc Z' Y' X') ≫ (assocCounit Z Y X).hom ▷ (((h ⊗ₘ (g ⊗ₘ f)) ≫ assocInv Z' Y' X') ≫ assoc Z' Y' X')) ⊗≫
          (h ⊗ₘ (g ⊗ₘ f)) ◁ (assocCounit Z' Y' X').hom ⊗≫
          𝟙 (h ⊗ₘ (g ⊗ₘ f)) := by
          bicategory
    _ = 𝟙 (assocInv Z Y X ≫ ((h ⊗ₘ g) ⊗ₘ f) ≫ assoc Z' Y' X') ⊗≫
          (assocInv Z Y X ◁ (assocUnit Z Y X).hom) ▷ (((h ⊗ₘ g) ⊗ₘ f) ≫ assoc Z' Y' X') ⊗≫
          ((assocCounit Z Y X).hom ▷ ((assocInv Z Y X ≫ ((h ⊗ₘ g) ⊗ₘ f)) ≫ assoc Z' Y' X') ≫ 𝟙 (Z ⊗ (Y ⊗ X)) ◁ ((assocInvNat h g f).inv ▷ assoc Z' Y' X')) ⊗≫
          (h ⊗ₘ (g ⊗ₘ f)) ◁ (assocCounit Z' Y' X').hom ⊗≫
          𝟙 (h ⊗ₘ (g ⊗ₘ f)) := by
          rw [whisker_exchange]
    _ = 𝟙 (assocInv Z Y X ≫ ((h ⊗ₘ g) ⊗ₘ f) ≫ assoc Z' Y' X') ⊗≫
          (assocInv Z Y X ◁ (assocUnit Z Y X).hom ≫ (α_ (assocInv Z Y X) (assoc Z Y X) (assocInv Z Y X)).inv ≫ (assocCounit Z Y X).hom ▷ assocInv Z Y X) ▷ (((h ⊗ₘ g) ⊗ₘ f) ≫ assoc Z' Y' X') ⊗≫
          (assocInvNat h g f).inv ▷ assoc Z' Y' X' ⊗≫ (h ⊗ₘ (g ⊗ₘ f)) ◁ (assocCounit Z' Y' X').hom ⊗≫
          𝟙 (h ⊗ₘ (g ⊗ₘ f)) := by
          bicategory
    _ = _ := by
          rw [zig]; bicategory

/-- The letterwise mirror of `pentagonator_inv_whiskerRightUnitInv_eq` (BrickSlideBoundaryRAiK), at the same arguments. -/
theorem pentRev_inv_whiskerLeftCounit_eq (P Q R T : B) :
    (whiskerLeftEquivUnit T ((assocCounit R Q P).symm)).inv ▷ (assocInv T R (Q ⊗ P) ≫ assocInv (T ⊗ R) Q P) ≫ (λ_ ((assocInv T R (Q ⊗ P) ≫ assocInv (T ⊗ R) Q P))).hom ≫ (pentRev T R Q P).inv =
      (α_ (𝟙 T ⊗ₘ assocInv R Q P) (𝟙 T ⊗ₘ assoc R Q P) ((assocInv T R (Q ⊗ P) ≫ assocInv (T ⊗ R) Q P))).hom ≫ (𝟙 T ⊗ₘ assocInv R Q P) ◁ (varSrcFirst (whiskerLeftEquivCounit T ((assocUnit R Q P).symm)) (pentRev T R Q P)).inv := by
  have h := Cattrace.BraidedMonoidalBicategory.unit_hom_eq_whiskerLeft_varSrcFirst (whiskerLeftEquivUnit T ((assocCounit R Q P).symm)) (whiskerLeftEquivCounit T ((assocUnit R Q P).symm)) (whiskerRightEquiv_assocUnit_assocCounit_left_mirror P Q R T) (pentRev T R Q P)
  rw [← cancel_epi ((pentRev T R Q P).hom ≫ (λ_ ((assocInv T R (Q ⊗ P) ≫ assocInv (T ⊗ R) Q P))).inv ≫ (whiskerLeftEquivUnit T ((assocCounit R Q P).symm)).hom ▷ (assocInv T R (Q ⊗ P) ≫ assocInv (T ⊗ R) Q P))]
  conv_rhs => rw [h]
  simp only [Category.assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, whiskerLeft_hom_inv]

end MonoidalBicategory
end Cattrace

