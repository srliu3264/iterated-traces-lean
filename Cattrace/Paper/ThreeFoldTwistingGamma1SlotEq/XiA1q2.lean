import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCore1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Jump
import Cattrace.Bicategory.Monoidal.SlotUnitForms.MergeAssoc
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCore
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpBundle

/-!
# XiA1, continued after `g1eAXiCore1` (its module `XiCore1`)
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
/-- **Ξ-block stretch square (A1)**: the slot's steps 13-15 (`C_1` jumps under `ccA*`, `ccA`; merge → `β1^Z`) against γ₁'s Jumps 7-13 (`C_1` under 8, 7, 6, 5;
three merges → `β1`) through the bridges of words 12 (after Jumps 4-6) and 15: the reordered carry, the opening squares, the 33 ladders and the core. -/
theorem g1eAXiSq1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (g1sAStep13 d M N P (gamma1SlotZ1 d)).hom ≫ (g1sAStep14 d M N P (gamma1SlotZ1 d)).hom ≫ (g1sAStep15 d M N P (gamma1SlotZ1 d)).hom ≫ (g1eABr15 d M N P).hom =
      (g1eABr12J d M N P).hom ≫ (gamma1JStep7 d M N P).hom ≫ (gamma1JStep8 d M N P).hom ≫ (gamma1JStep9 d M N P).hom ≫ (gamma1JStep10 d M N P).hom ≫ (gamma1JStep11 d M N P).hom ≫ (gamma1JStep12 d M N P).hom ≫ (gamma1JStep13 d M N P).hom := by
  simp only [g1eABr15, g1eABr12J, g1eABr12, g1eACarry12, Iso.trans_hom, Category.assoc]
  rw [g1eACarry15_alt d M N P, reassoc_of% g1eAXi1Open15 d M N P, reassoc_of% g1eAXi1Open14 d M N P, reassoc_of% g1eAXi1Open13 d M N P, reassoc_of% g1eAXi1Lad15x0 d M N P, reassoc_of% g1eAXi1Lad14x0 d M N P, reassoc_of% g1eAXi1Lad13x0 d M N P, reassoc_of% g1eAXi1Lad15x1 d M N P, reassoc_of% g1eAXi1Lad14x1 d M N P, reassoc_of% g1eAXi1Lad13x1 d M N P, reassoc_of% g1eAXi1Lad15x2 d M N P, reassoc_of% g1eAXi1Lad14x2 d M N P, reassoc_of% g1eAXi1Lad13x2 d M N P, reassoc_of% g1eAXi1Lad15x3 d M N P, reassoc_of% g1eAXi1Lad14x3 d M N P, reassoc_of% g1eAXi1Lad13x3 d M N P, reassoc_of% g1eAXi1Lad15x4 d M N P, reassoc_of% g1eAXi1Lad14x4 d M N P, reassoc_of% g1eAXi1Lad13x4 d M N P, reassoc_of% g1eAXi1Lad15x5 d M N P, reassoc_of% g1eAXi1Lad14x5 d M N P, reassoc_of% g1eAXi1Lad13x5 d M N P, reassoc_of% g1eAXi1Lad15x6 d M N P, reassoc_of% g1eAXi1Lad14x6 d M N P, reassoc_of% g1eAXi1Lad13x6 d M N P, reassoc_of% g1eAXi1Lad15x7 d M N P, reassoc_of% g1eAXi1Lad14x7 d M N P, reassoc_of% g1eAXi1Lad13x7 d M N P, reassoc_of% g1eAXi1Lad15x8 d M N P, reassoc_of% g1eAXi1Lad14x8 d M N P, reassoc_of% g1eAXi1Lad13x8 d M N P, reassoc_of% g1eAXi1Lad15x9 d M N P, reassoc_of% g1eAXi1Lad14x9 d M N P, reassoc_of% g1eAXi1Lad13x9 d M N P, reassoc_of% g1eAXi1Lad15x10 d M N P, reassoc_of% g1eAXi1Lad14x10 d M N P, reassoc_of% g1eAXi1Lad13x10 d M N P, g1eAXiCore1 d M N P]

end

end TwoDualizableData

end Cattrace
