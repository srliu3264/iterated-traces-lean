import Cattrace.Bicategory.Monoidal.Quasistrict

/-! # `Cattrace.Paper.ThreeBlockOpeningsS7.SplitTools2`: the unit-block tensor law (generic layer of the S7 sorting)

`U_{X ⊗ Y} ⊗ f = a ⊙ (U_X ⊗ (U_Y ⊗ f)) ⊙ a^•` up to the casts along `tensorObj_assoc` — the left-unit-block companion of the landed
`tensorHom_id_id_assoc`/`id_tensorHom_id_assoc` (`Cattrace.Bicategory.Monoidal.Gray`), which do not cover `𝟙 (X ⊗ Y) ⊗ₘ f`. Found and proved by G1's
hand G for the mirror instance (`…S7M.Frames`, `s7m_id_tensorObj_tensorHom`); stated here once for both instances (PLAN.md §8.16). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

section Generic
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- `U_{X ⊗ Y} ⊗ f = a_{X,Y,Z} ⊙ (U_X ⊗ (U_Y ⊗ f)) ⊙ a^•_{X,Y,Z'}` (the casts along `tensorObj_assoc`): the unit block `X ⊗ Y` on the left of
`f` is the two unit strands. -/
theorem s7_id_tensorObj_tensorHom (X Y : B) {Z Z' : B} (f : Z ⟶ Z') :
    𝟙 (X ⊗ Y) ⊗ₘ f = eqToHom (tensorObj_assoc X Y Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ f)) ≫ eqToHom (tensorObj_assoc X Y Z').symm := by
  rw [← id_tensorHom_id X Y, tensorHom_assoc]

end Generic

end MonoidalBicategory

end Cattrace
