import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.Weak.Basic

/-!
# The pentagon cell of step R3 of `Θ_R` is the inverse of `pentVar₂`

DAG node `lem_three_block_swaps_residue_tetra_right` (region S4 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), part `TetraRight/PentR3Form`: G2 hand t2, 2026-12-02. Source: Stay's variations of the pentagonator
(`literature/stay-compact-closed-bicategories/src/ccb.tex` l. 1664, `π_2`; l. 666–688, "reversing an edge"). The statement is the agent's.

`cyclicShiftPentR3 R R' S S'` (the step R3 of `cyclicShiftBraidR`, `Cattrace.Bicategory.Monoidal.CyclicShiftBraiding`) is the pentagonator
`π_{S,R',R,S'}` varied along `a_{S⊗R',R,S'}` and `S ⊗ a_{R',R,S'}`; `pentVar₂ S R' R S'` (`Weak/Basic`) is `π⁻¹_{S,R',R,S'}` varied along the same two
edges. They are inverse to each other on the nose, so the bricks of the back residue of the right tetrahedron (`TetraRight/FaceA`, `FaceB`) are
stated with `pentVar₂` and need no braided binder. (The twin for step R0, `cyclicShiftPentR0 R R' S S' = (pentagonCell S' S R' R).symm`, is G3
hand PX's, in the parts of `tetraRight_front_tail`.)
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- The pentagon cell of step R3 is `pentVar₂` inverted: both are the unit of `S ⊗ a_{R',R,S'}`, the pentagonator `π_{S,R',R,S'}` and the counit of
`a_{S⊗R',R,S'}`, in this order, between the same associators and unitors of `B`. Proof: unfold the two variations; `bicategory`. -/
theorem cyclicShiftPentR3_eq_pentVar₂_symm (R R' S S' : B) :
    cyclicShiftPentR3 R R' S S' = (pentVar₂ S R' R S').symm := by
  ext
  simp only [cyclicShiftPentR3, pentVar₂, varTgtLast, varSrcFirst, varSrcLast, varTgtFirst, bicategoricalIsoComp, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv]
  bicategory

end Cattrace.BraidedMonoidalBicategory
