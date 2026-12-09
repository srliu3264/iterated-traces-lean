import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3GBv
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT12

/-!
# Region 6fTPBhᵐ: brick PB'Θᵐ, the head move

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of RB's `Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fTPBh` (md5 0ffd9853). The statement is RB's `tpb_head`
through the Θ-side mirror dictionary (`a ↔ a•` with the letters reversed, `R ⊗ − ↔ − ⊗ R`, `hexS S' S R' ↔ hexR R' S S'`, `pentRevShift R R' S' S ↦ pentRevShiftMirror S S' R' R`, `whiskerLeftEquivCounit R (assocCounit S' S R') ↦ whiskerRightEquivCounit (assocUnit R' S S').symm R`, `assocInvNat f g h ↦ assocNat hᵐ gᵐ fᵐ`, `tensorIdRight (braid R R') S' S ↦ tensorIdLeft S S' (braid R' R)`; the two cells of `cyclicShiftMirrorKillThetaROpenCore` in their landed forms `(whiskerRightEquivCounit (assocCounit R' S S') R).symm`, `(whiskerRightEquivUnit (assocUnit S S' R') R).symm`, so RB's `whiskerLeftEquivUnit R (assocUnit S' S R')` and `whiskerLeftEquivCounit R (assocCounit R' S' S)` appear with `hom`/`inv` exchanged). The proof is RB's on the mirror adjunction `a_{R',S,S'} ⊗ R ⊣ a•_{R',S,S'} ⊗ R`: the generic `counit_hom_whiskerRight_of_triangle` (RB's Region6f3GBv,
cited) on the left triangle `whiskerRightEquiv_assocUnit_assocCounit_left R' S S' R` read in the chain's symm forms (`whiskerRightEquivCounit_symm_eq`).
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- (PB'Θᵐ-head) `(a_{R',S,S'} ⊗ R) ◁ ((η_{R',S,S'} ⊗ R)⁻¹ ▷ rest) = (ε … ⊗ R) ▷ ((a_{R',S,S'} ⊗ R) ≫ rest)` — the mirror of RB's `tpb_head`. -/
theorem tpbMirror_head (R R' S S' : B) :
    ((assoc R' S S' ⊗ₘ 𝟙 R)) ◁ (((whiskerRightEquivCounit (assocCounit R' S S') R).hom) ▷ ((braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R'))) =
    𝟙 _ ⊗≫ ((whiskerRightEquivCounit (assocUnit R' S S').symm R).hom) ▷ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R')) ⊗≫ 𝟙 _ := by
  have hT : (whiskerRightEquivCounit (assocUnit R' S S').symm R).inv ▷ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (α_ _ _ _).hom ≫
      (assoc R' S S' ⊗ₘ 𝟙 R) ◁ ((whiskerRightEquivCounit (assocCounit R' S S') R).symm).inv = (λ_ _).hom ≫ (ρ_ _).inv := by
    have h := whiskerRightEquiv_assocUnit_assocCounit_left R' S S' R
    rwa [whiskerRightEquivCounit_symm_eq, Iso.symm_inv, Iso.symm_inv]
  have h := counit_hom_whiskerRight_of_triangle (whiskerRightEquivCounit (assocCounit R' S S') R).symm (whiskerRightEquivCounit (assocUnit R' S S').symm R) hT
  have h' : (assoc R' S S' ⊗ₘ 𝟙 R) ◁ (whiskerRightEquivCounit (assocCounit R' S S') R).hom =
      (α_ _ _ _).inv ≫ (whiskerRightEquivCounit (assocUnit R' S S').symm R).hom ▷ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
    rw [h]; simp only [Iso.symm_inv, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]
  calc _ = 𝟙 _ ⊗≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ◁ (whiskerRightEquivCounit (assocCounit R' S S') R).hom) ▷ ((braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R')) ⊗≫ 𝟙 _ := by
          bicategory
    _ = _ := by
          rw [h']
          bicategory

end BraidedMonoidalBicategory
end Cattrace
