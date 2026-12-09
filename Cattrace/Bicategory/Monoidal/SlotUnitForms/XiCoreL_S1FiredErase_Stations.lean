import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_S1H_4
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitStrandErase

/-! # `XiCoreL_S1FiredErase_Stations`: the fifteen stations of the s1-extraction chain are proper words (facts for the erase ladder) -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
theorem xcLS1_fe_st0 (d : TwoDualizableData A) : ((xcLS1_HWZ d)).Proper := Word.proper_of_properB _ rfl
set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
theorem xcLS1_fe_st1 (d : TwoDualizableData A) : ((xcLS1_HW1 d)).Proper := Word.proper_of_properB _ rfl
set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
theorem xcLS1_fe_st2 (d : TwoDualizableData A) : ((xcLS1_HW2 d)).Proper := Word.proper_of_properB _ rfl
set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
theorem xcLS1_fe_st3 (d : TwoDualizableData A) : ((xcLS1_HW3 d)).Proper := Word.proper_of_properB _ rfl
set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
theorem xcLS1_fe_st4 (d : TwoDualizableData A) : ((xcLS1_HW4 d)).Proper := Word.proper_of_properB _ rfl
set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
theorem xcLS1_fe_st5 (d : TwoDualizableData A) : ((xcLS1_HW5 d)).Proper := Word.proper_of_properB _ rfl
set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
theorem xcLS1_fe_st6 (d : TwoDualizableData A) : ((xcLS1_HW6 d)).Proper := Word.proper_of_properB _ rfl
set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
theorem xcLS1_fe_st7 (d : TwoDualizableData A) : ((xcLS1_HW7 d)).Proper := Word.proper_of_properB _ rfl
set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
theorem xcLS1_fe_st8 (d : TwoDualizableData A) : ((xcLS1_HW8 d)).Proper := Word.proper_of_properB _ rfl
set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
theorem xcLS1_fe_st9 (d : TwoDualizableData A) : ((xcLS1_HW9 d)).Proper := Word.proper_of_properB _ rfl
set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
theorem xcLS1_fe_st10 (d : TwoDualizableData A) : ((xcLS1_HW10 d)).Proper := Word.proper_of_properB _ rfl
set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
theorem xcLS1_fe_st11 (d : TwoDualizableData A) : ((xcLS1_HW11 d)).Proper := Word.proper_of_properB _ rfl
set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
theorem xcLS1_fe_st12 (d : TwoDualizableData A) : ((xcLS1_HW12 d)).Proper := Word.proper_of_properB _ rfl
set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
theorem xcLS1_fe_st13 (d : TwoDualizableData A) : ((xcLS1_HW13 d)).Proper := Word.proper_of_properB _ rfl
set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
theorem xcLS1_fe_st14 (d : TwoDualizableData A) : ((xcLS1_HWPi d)).Proper := Word.proper_of_properB _ rfl

end TwoDualizableData

end Cattrace
