import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1UnitSide.Words

/-! # `XiCoreL_S1UnitSide.Subst`: the reshaping bookkeeping of the station on the ten strands (G1)

Support for `xcLS1_unitSide` (G1 worker ab2520c9, 2026-10-30; prefix `xcLS1_u`). The bookkeeping cell between the station `xcLS1_HWPi` and
its G4 shape `xcLS1_uR`, both filled by the pair `A ⊗ A*` as ONE strand (the form `Word.transport` and `Letter6.xcLS1_t_squarePaste_rebr`
produce), is the bookkeeping cell between the two words on the TEN strands (the form of the cell's `rebr`s, `XiCoreL_S1Transport.Defs`):
`rebr_subst` of the bookkeeping node, the two hom-types being definitionally equal on these concrete words (`Obj.eval_fill_subst` by
`rfl`). One theorem, because this definitional check is the expensive step of the assembly (about 10 s per check): everything downstream
uses the equation by name. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

set_option maxHeartbeats 4000000 in
/-- The reshaping bookkeeping of the station, filled by the pair as one strand, is the one on the ten strands (`rebr_subst`). -/
theorem xcLS1_u_ρX_eq (d : TwoDualizableData A) :
    rebr ((xcLS1_HWPi d).fill (A ⊗ d.dual)) ((xcLS1_uR d).fill (A ⊗ d.dual)) (xcLS1_uR_brX d) =
      rebr (xcLS1_tHWPiσ d) (xcLS1_uRσ d) (xcLS1_uR_brσ d) :=
  (eq_of_heq (rebr_subst (xcLS1_tPair d) (unitObj B) (xcLS1_HWPi d) (xcLS1_uR d) (xcLS1_uR_brσ d) (xcLS1_uR_brX d))).symm

end

end TwoDualizableData

end Cattrace
