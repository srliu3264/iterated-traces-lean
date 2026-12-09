import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1UnitSide.StairSkel
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1UnitSide.CellSkel
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1UnitSide.Subst

/-! # `XiCoreL_S1UnitSide.Assembly`: the staircase of (U) is the unit-side cell (G1)

Support for `xcLS1_unitSide` (G1 worker ab2520c9, 2026-10-30; prefix `xcLS1_u`). Both sides of the segment identity are inverses of letter
skeletons: the staircase of G4's seven bricks (`StairSkel.xcLS1_uStair_symm_skel`, on the station in G4's shape) and the cell
(`CellSkel.xcLS1_uCell_eq`, on the station itself). `Skel.xcLS1_u_skel_assemble'` compares them with the kappa identity `Rebr.xcLS1_u_hκ`,
the reshaping of the square `Squares.xcLS1_u_hSP` (its bookkeeping carried to the ten strands by `Subst.xcLS1_u_ρX_eq`) and the fired
identity `Rebr.xcLS1_u_hE`: **`xcLS1_u_stair_eq_cell`**; with `Stair.xcLS1_u_lhs_eq` this is the statement `xcLS1_unitSide`. Footprint: the
bookkeeping node (`rebr`, `rebr_subst`, `rebr_transport`, `rebr_eraseNat`), nothing else. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

set_option maxHeartbeats 4000000 in
/-- **The staircase of G4's seven bricks is the unit-side cell.** -/
theorem xcLS1_u_stair_eq_cell (d : TwoDualizableData A) : xcLS1_uStair d = xcLS1_uCell d := by
  rw [← Iso.symm_symm_eq (xcLS1_uStair d), xcLS1_uStair_symm_skel, xcLS1_uCell_eq]
  congr 1
  exact (xcLS1_u_skel_assemble' _ _ _ _ _ _ _ (rebr (xcLS1_tHWPiσ d) (xcLS1_uRσ d) (xcLS1_uR_brσ d))
    (rebr ((xcLS1_HWPi d).fill (A ⊗ d.dual)) ((xcLS1_uR d).fill (A ⊗ d.dual)) (xcLS1_uR_brX d)) _ _ _ _ _ _ _ _ _ _ _ _ _
    (rebr (xcLS1_feHWPie d) (xcLS1_uRe d) (xcLS1_uR_brE d)) _ _ (xcLS1_u_hκ d) (xcLS1_u_hSP d) (xcLS1_u_ρX_eq d) (xcLS1_u_hE d)).symm

end

end TwoDualizableData

end Cattrace
