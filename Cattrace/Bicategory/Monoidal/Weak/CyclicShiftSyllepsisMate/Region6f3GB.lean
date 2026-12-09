import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3GBsA
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3GBsB
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3GBsC

/-!
# Region 6f₃GB: brick GB — `cyclicShiftGBLHS` is a frame cell

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand RB, 2026-11-18; DESIGN57.md §7.5.D'''' brick GB, CS's left-hand side
`cyclicShiftGBLHS` of Region6f3f4, the frame `cyclicShiftGBFrame` of Region6f3GBf). Both sides are opened to their atoms (Region6f3GBo: slide_W's tail in
units form `slideWHexTail_eq_units`, `pentVar₃` as its two variations of the pentagonator, `KitR²`'s unit as `(whiskerLeftEquivUnit S' (assocUnit R' R S))⁻¹`);
the left-hand side is converted to block form in three segments (`gb_c1`–`gb_c3`); the moves `gb_m1`–`gb_m7` let cells on disjoint letters pass each other;
the S'-story `gb_m8a`–`gb_m8d` (the unit `S' ⊗ η_{R',R,S}` cancels against `KitR²`'s, the tail identity `gb_tail`, the hexagon `S' ⊗ hexS R' R S` cancels) and
the S-story `gb_m9a`–`gb_m9d` (the counit `ε_{S',R',R} ⊗ S` cancels against slide_W's, the head identity `gb_head`, the hexagon `hexS R' R S' ⊗ S` cancels)
leave the frame cells; the tail cells pass the head cells and the pentagonator (`gb_m10`), and the frame cells in block form are the frame opened (`gb_m11`).
The three stages `gb_stageA`–`gb_stageC` are the rewrite chain.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(GB)** `cyclicShiftGBLHS` is the frame cell `cyclicShiftGBFrame` (DESIGN57.md §7.5.D'''' brick GB). -/
theorem gbLHS_eq_frame (R R' S S' : B) : cyclicShiftGBLHS R R' S S' = cyclicShiftGBFrame R R' S S' := by
  ext
  rw [gb_stageA, gb_stageB, gb_stageC]

end BraidedMonoidalBicategory
end Cattrace
