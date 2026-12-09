import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1UnitSide.Skel

/-! # `XiCoreL_S1UnitSide.CellSkel`: the unit-side cell is the inverse of a letter skeleton (G1)

Support for `xcLS1_unitSide` (G1 worker ab2520c9, 2026-10-30; prefix `xcLS1_u`). `xcLS1_uCell` (Defs) is the inverse of the letter skeleton
`xcLS1_tlift_skel` (Lift) on the station `xcLS1_HWPi`, with the sink forms `xcLS1_tSinkS`, `xcLS1_tSinkT`, the merge `xcLS1_tAInMerge`, the
identity merge at the end station and the inverses of the cell's two bookkeeping `rebr`s (`Skel.xcLS1_u_cell_shape_eq_skel`). One theorem:
its elaboration meets the station's 9-strand filling (the transport's) and its 10-strand form (the cell's `rebr`) and pays their
definitional comparison once. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- **The unit-side cell is the inverse of a skeleton** on the station `xcLS1_HWPi`. -/
theorem xcLS1_uCell_eq (d : TwoDualizableData A) :
    xcLS1_uCell d =
      (xcLS1_tlift_skel _ _ _ (Iso.refl _) _ _
          (rebr (Word.comp (xcLS1_tAIn d) (xcLS1_tHWPiσ d)) (Word.comp (xcLS1_tW50 d) (xcLS1_tAOut d)) (xcLS1_tBr50 d)).symm _ _
          (xcLS1_tSinkT d) _ _ _ _ (Word.transport d.coevDual (xcLS1_HWPi d))
          (Word.eraseNat (xcLS1_HWPi d) (xcLS1_feHWPip d) (xcLS1_feHWPih d)) _ (xcLS1_tSinkS d) _
          (rebr (xcLS1_tW45 d) (xcLS1_feHWPie d) (xcLS1_tBr45' d)).symm (xcLS1_tAInMerge d)).symm := by
  unfold xcLS1_uCell
  exact xcLS1_u_cell_shape_eq_skel

end

end TwoDualizableData

end Cattrace
