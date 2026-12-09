import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.Blk25

/-!
# EqStepsA25, continued after `g1eABlk25x1` (its module `Blk25`)
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedVariables false

noncomputable section
/-- Ladder square (25, 11): carry move `g1eACarry24Step11` (at 3) before the slot brick (at 5), disjoint factors. -/
theorem g1eALad25x11 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (g1eAD25x10 d M N P).hom ≫ (g1eACarry25Step11 d M N P).hom =
      (g1eACarry24Step11 d M N P).hom ≫ (g1eAD25x11 d M N P).hom := by
  symm
  simp only [g1eAD25x10, g1eAD25x11, g1eACarry24Step11, g1eACarry25Step11, g1eAD25x10Aux1, g1eAD25x11Aux1, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, ← Bicategory.whiskerLeft_comp]
  rw [← associator_naturality_right, ← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc]

/-- Ladder square (25, 12): carry move `g1eACarry24Step12` (at 2) before the slot brick (at 5), disjoint factors. -/
theorem g1eALad25x12 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (g1eAD25x11 d M N P).hom ≫ (g1eACarry25Step12 d M N P).hom =
      (g1eACarry24Step12 d M N P).hom ≫ (g1eAD25x12 d M N P).hom := by
  symm
  simp only [g1eAD25x11, g1eAD25x12, g1eACarry24Step12, g1eACarry25Step12, g1eAD25x11Aux1, g1eAD25x12Aux1, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, ← Bicategory.whiskerLeft_comp]
  rw [← associator_naturality_right, ← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc]

/-- Ladder square (25, 13): the slot brick (2 ↦ 2 at 5) before carry move `g1eACarry24Step13` (at 15), disjoint factors. -/
theorem g1eALad25x13 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (g1eAD25x12 d M N P).hom ≫ (g1eACarry25Step13 d M N P).hom =
      (g1eACarry24Step13 d M N P).hom ≫ (g1eAD25x13 d M N P).hom := by
  simp only [g1eAD25x12, g1eAD25x13, g1eACarry24Step13, g1eACarry25Step13, g1eAD25x12Aux1, g1eAD25x13Aux1, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, ← Bicategory.whiskerLeft_comp]
  rw [← associator_naturality_right, ← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc]

/-- Ladder square (25, 14): the slot brick (2 ↦ 2 at 5) before carry move `g1eACarry24Step14` (at 14), disjoint factors. -/
theorem g1eALad25x14 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (g1eAD25x13 d M N P).hom ≫ (g1eACarry25Step14 d M N P).hom =
      (g1eACarry24Step14 d M N P).hom ≫ (g1eAD25x14 d M N P).hom := by
  simp only [g1eAD25x13, g1eAD25x14, g1eACarry24Step14, g1eACarry25Step14, g1eAD25x13Aux1, g1eAD25x14Aux1, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, ← Bicategory.whiskerLeft_comp]
  rw [← associator_naturality_right, ← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc]

/-- Ladder square (25, 15): the slot brick (2 ↦ 2 at 5) before carry move `g1eACarry24Step15` (at 13), disjoint factors. -/
theorem g1eALad25x15 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (g1eAD25x14 d M N P).hom ≫ (g1eACarry25Step15 d M N P).hom =
      (g1eACarry24Step15 d M N P).hom ≫ (g1eAD25x15 d M N P).hom := by
  simp only [g1eAD25x14, g1eAD25x15, g1eACarry24Step15, g1eACarry25Step15, g1eAD25x14Aux1, g1eAD25x15Aux1, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, ← Bicategory.whiskerLeft_comp]
  rw [← associator_naturality_right, ← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc]

/-- Ladder square (25, 16): the slot brick (2 ↦ 2 at 5) before carry move `g1eACarry24Step16` (at 12), disjoint factors. -/
theorem g1eALad25x16 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (g1eAD25x15 d M N P).hom ≫ (g1eACarry25Step16 d M N P).hom =
      (g1eACarry24Step16 d M N P).hom ≫ (g1eAD25x16 d M N P).hom := by
  simp only [g1eAD25x15, g1eAD25x16, g1eACarry24Step16, g1eACarry25Step16, g1eAD25x15Aux1, g1eAD25x16Aux1, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, ← Bicategory.whiskerLeft_comp]
  rw [← associator_naturality_right, ← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc]

/-- Step 25 of the slot program at `Z₁` against γ₁'s step `gamma1JStep27` through the bridges: the opening square and the ladder composed. -/
theorem g1eASq25 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (g1sAStep25 d M N P (gamma1SlotZ1 d)).hom ≫ (g1eABr25 d M N P).hom =
      (g1eABr24 d M N P).hom ≫ (gamma1JStep27 d M N P).hom := by
  simp only [g1eABr25, g1eABr24, g1eACarry25, g1eACarry24, Iso.trans_hom, Category.assoc]
  rw [reassoc_of% g1eAOpenSq25 d M N P, reassoc_of% g1eALad25x1 d M N P, reassoc_of% g1eALad25x2 d M N P, reassoc_of% g1eALad25x3 d M N P, reassoc_of% g1eALad25x4 d M N P, reassoc_of% g1eALad25x5 d M N P, reassoc_of% g1eALad25x6 d M N P, reassoc_of% g1eALad25x7 d M N P, reassoc_of% g1eALad25x8 d M N P, reassoc_of% g1eABlk25x1 d M N P, reassoc_of% g1eALad25x11 d M N P, reassoc_of% g1eALad25x12 d M N P, reassoc_of% g1eALad25x13 d M N P, reassoc_of% g1eALad25x14 d M N P, reassoc_of% g1eALad25x15 d M N P, g1eALad25x16 d M N P, ← g1eAD25x16_eq]

end

end TwoDualizableData

end Cattrace
