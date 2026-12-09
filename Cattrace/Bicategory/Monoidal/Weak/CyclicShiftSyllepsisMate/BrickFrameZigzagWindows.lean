import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideBoundaryRAiK

/-!
# Frame windows of `a ⊣ a•`: three zigzags in block form and the inverse form of M1′

Generic kit of the frame junction JT-1 of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand LA2, 2026-12-02; CS2's `BRIEF_JT_20261202.md`,
`REMAINING_20261202.md` §4c: "each pure-frame identity is a move chain of pentagon mates, unit cancellations, swaps"). A frame junction compares
two chains of cells on one word; the move engine rewrites a WINDOW of consecutive cells by an equation of `⊗≫`-blocks on the window's own
letters. The triangle identities of the associator equivalence are landed with explicit associators and unitors
(`Weak/ThreeBlockCells/AssocEquivTriangles`); here they are in the block form a window needs — the unit inserting a pair and the counit
removing the overlapping pair compose to the identity of the letter that stays:

* `assocInv_unit_counit_window X Y Z` — on the letter `a•`: `a• ◁ η`, then `ε ▷ a•` (the right triangle of `a ⊣ a•`);
* `assoc_unit_counit_window X Y Z` — on the letter `a`: `η ▷ a`, then `a ◁ ε` (the left triangle);
* `whiskerLeft_assoc_unitOfCounit_counit_window X Y Z W` — on the letter `X ⊗ a_{Y,Z,W}`, the unit written as the paths of
  `cyclicShiftBHead₁` write it, `(whiskerLeftEquivCounit X (assocUnit Y Z W).symm).symm` (equal to `whiskerLeftEquivUnit X (assocUnit Y Z W)`,
  `whiskerLeftEquivCounit_symm_eq`), then the counit `whiskerLeftEquivCounit X (assocCounit Y Z W)`;
* `unit_assocNat_eq_unit_assocInvNat_inv f g h` — M1′ (`assocNat_inv_unitInv_eq_assocInvNat`, BrickSlideBoundaryRAiK) with both sides
  inverted: on the letter `(f ⊗ g) ⊗ h`, the unit of `a_{X',Y',Z'}` behind the letter and `a`'s square moving the letter across `a` equal
  the unit of `a_{X,Y,Z}` in front of the letter and the inverse of `a•`'s square under the leading `a`. Proof: the two sides are the
  `.hom` of two isomorphisms whose `.inv` are the two sides of M1′ (`Iso.ext_inv`); coherence in between.

No coherence theorem; binder `[MonoidalBicategoryWeak B]`, namespace `Cattrace.MonoidalBicategory`. Mirror (BB): the same lemmas serve the mirror.
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory
namespace Cattrace.MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The right triangle of `a ⊣ a•` as a window: on the letter `a•_{X,Y,Z}`, the unit inserting `a a•` behind it and the counit removing
`a• a` in front compose to the identity. -/
theorem assocInv_unit_counit_window (X Y Z : B) :
    𝟙 (assocInv X Y Z) ⊗≫ assocInv X Y Z ◁ (assocUnit X Y Z).hom ⊗≫ (assocCounit X Y Z).hom ▷ assocInv X Y Z ⊗≫ 𝟙 (assocInv X Y Z) =
      𝟙 (assocInv X Y Z) := by
  calc _ = (ρ_ (assocInv X Y Z)).inv ≫ assocInv X Y Z ◁ (assocUnit X Y Z).hom ≫
        (α_ (assocInv X Y Z) (assoc X Y Z) (assocInv X Y Z)).inv ≫ (assocCounit X Y Z).hom ▷ assocInv X Y Z ≫
        (λ_ (assocInv X Y Z)).hom := by bicategory
    _ = _ := assocUnit_assocCounit_right_id X Y Z

/-- The left triangle of `a ⊣ a•` as a window: on the letter `a_{X,Y,Z}`, the unit inserting `a a•` in front of it and the counit removing
`a• a` behind compose to the identity. -/
theorem assoc_unit_counit_window (X Y Z : B) :
    𝟙 (assoc X Y Z) ⊗≫ (assocUnit X Y Z).hom ▷ assoc X Y Z ⊗≫ assoc X Y Z ◁ (assocCounit X Y Z).hom ⊗≫ 𝟙 (assoc X Y Z) =
      𝟙 (assoc X Y Z) := by
  calc _ = (λ_ (assoc X Y Z)).inv ≫ (assocUnit X Y Z).hom ▷ assoc X Y Z ≫
        (α_ (assoc X Y Z) (assocInv X Y Z) (assoc X Y Z)).hom ≫ assoc X Y Z ◁ (assocCounit X Y Z).hom ≫
        (ρ_ (assoc X Y Z)).hom := by bicategory
    _ = _ := assocUnit_assocCounit_left_id X Y Z

/-- The left triangle of `X ⊗ a ⊣ X ⊗ a•` as a window, the unit in the form `(whiskerLeftEquivCounit X (assocUnit Y Z W).symm).symm`: on the
letter `X ⊗ a_{Y,Z,W}`, that unit in front and the counit `whiskerLeftEquivCounit X (assocCounit Y Z W)` behind compose to the identity. -/
theorem whiskerLeft_assoc_unitOfCounit_counit_window (X Y Z W : B) :
    𝟙 (𝟙 X ⊗ₘ assoc Y Z W) ⊗≫ (whiskerLeftEquivCounit X (assocUnit Y Z W).symm).inv ▷ (𝟙 X ⊗ₘ assoc Y Z W) ⊗≫
        (𝟙 X ⊗ₘ assoc Y Z W) ◁ (whiskerLeftEquivCounit X (assocCounit Y Z W)).hom ⊗≫ 𝟙 (𝟙 X ⊗ₘ assoc Y Z W) =
      𝟙 (𝟙 X ⊗ₘ assoc Y Z W) := by
  rw [whiskerLeftEquivCounit_symm_eq X (assocUnit Y Z W), Iso.symm_inv]
  calc _ = (λ_ (𝟙 X ⊗ₘ assoc Y Z W)).inv ≫ (whiskerLeftEquivUnit X (assocUnit Y Z W)).hom ▷ (𝟙 X ⊗ₘ assoc Y Z W) ≫
        (α_ (𝟙 X ⊗ₘ assoc Y Z W) (𝟙 X ⊗ₘ assocInv Y Z W) (𝟙 X ⊗ₘ assoc Y Z W)).hom ≫
        (𝟙 X ⊗ₘ assoc Y Z W) ◁ (whiskerLeftEquivCounit X (assocCounit Y Z W)).hom ≫ (ρ_ (𝟙 X ⊗ₘ assoc Y Z W)).hom := by bicategory
    _ = _ := whiskerLeftEquiv_assocUnit_assocCounit_left_id X Y Z W

/-- M1′ inverted: on the letter `(f ⊗ g) ⊗ h`, the unit of `a_{X',Y',Z'}` behind the letter and `a`'s naturality square moving the letter
across `a` equal the unit of `a_{X,Y,Z}` in front of the letter and the inverse of `a•`'s square under the leading `a`. -/
theorem unit_assocNat_eq_unit_assocInvNat_inv {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    𝟙 ((f ⊗ₘ g) ⊗ₘ h) ⊗≫ ((f ⊗ₘ g) ⊗ₘ h) ◁ (assocUnit X' Y' Z').hom ⊗≫ (assocNat f g h).hom ▷ assocInv X' Y' Z' ⊗≫
        𝟙 (assoc X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h)) ≫ assocInv X' Y' Z') =
      𝟙 ((f ⊗ₘ g) ⊗ₘ h) ⊗≫ (assocUnit X Y Z).hom ▷ ((f ⊗ₘ g) ⊗ₘ h) ⊗≫ assoc X Y Z ◁ (assocInvNat f g h).inv ⊗≫
        𝟙 (assoc X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h)) ≫ assocInv X' Y' Z') := by
  have key : (Iso.refl _ ≪⊗≫ whiskerLeftIso ((f ⊗ₘ g) ⊗ₘ h) (assocUnit X' Y' Z') ≪⊗≫
        whiskerRightIso (assocNat f g h) (assocInv X' Y' Z') ≪⊗≫ Iso.refl _ :
        (f ⊗ₘ g) ⊗ₘ h ≅ assoc X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h)) ≫ assocInv X' Y' Z') =
      Iso.refl _ ≪⊗≫ whiskerRightIso (assocUnit X Y Z) ((f ⊗ₘ g) ⊗ₘ h) ≪⊗≫
        whiskerLeftIso (assoc X Y Z) (assocInvNat f g h).symm ≪⊗≫ Iso.refl _ := by
    apply Iso.ext_inv
    simp only [bicategoricalIsoComp, Iso.trans_inv, Iso.refl_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
    calc _ = 𝟙 (assoc X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h)) ≫ assocInv X' Y' Z') ⊗≫
          (assocNat f g h).inv ▷ assocInv X' Y' Z' ⊗≫
          ((f ⊗ₘ g) ⊗ₘ h) ◁ (assocUnit X' Y' Z').inv ⊗≫
          𝟙 ((f ⊗ₘ g) ⊗ₘ h) := by bicategory
      _ = 𝟙 (assoc X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h)) ≫ assocInv X' Y' Z') ⊗≫
          assoc X Y Z ◁ (assocInvNat f g h).hom ⊗≫
          (assocUnit X Y Z).inv ▷ ((f ⊗ₘ g) ⊗ₘ h) ⊗≫
          𝟙 ((f ⊗ₘ g) ⊗ₘ h) := assocNat_inv_unitInv_eq_assocInvNat f g h
      _ = _ := by bicategory
  have key' := congrArg Iso.hom key
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at key'
  calc _ = _ := by bicategory
    _ = _ := key'
    _ = _ := by bicategory

end Cattrace.MonoidalBicategory
