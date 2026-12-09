import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailParts

/-! # `XiCoreL_S1Id_TailSubst`: `xcLS1_cellH` at the frame-Z filling, retyped, is the chain on the refined stations

G2 worker ad5f, 2026-10-27, for `XiCoreL_S1Id_Tail` (stage (C) of a652's plan). The one equation of the Tail's stage (C):
`xcLS1_tail_cellHs d` (XiCoreL_S1Id_TailParts: `xcLS1_cellH d (xcLS1_tail_H d)` retyped on the refined stations) is
`xcLS1_tail_chainS d`, the chain on the refined stations, by `eq_of_heq` of `xcLS1_tail_heq`. In its own module: the one
`eq_of_heq` compares the two readings of the stations `xcLS1_HWZ`, `xcLS1_HWPi` by `Word.eval`, ≈ 12 s under load. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

/-- **`xcLS1_cellH` at the frame-Z filling, retyped, is the chain on the refined stations.** -/
theorem xcLS1_tail_subst (d : TwoDualizableData A) : xcLS1_tail_cellHs d = xcLS1_tail_chainS d := by
  delta xcLS1_tail_cellHs
  apply eq_of_heq
  exact (xcLS1_tail_heq d).symm

end TwoDualizableData

end Cattrace
