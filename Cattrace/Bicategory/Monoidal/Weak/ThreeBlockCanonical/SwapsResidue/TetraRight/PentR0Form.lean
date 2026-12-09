import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.Strands
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonCellForms

/-!
# The pentagon cell of step R0 of `Θ_R` and `closeRebracket` are the inverse of `pentagonCell`

DAG node `lem_three_block_swaps_residue_tetra_right` (region S4 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), part `TetraRight/PentR0Form`: G3 hand PX for G2's hand t2, 2026-12-02 (text protocol). Source: Stay's
variations of the pentagonator (`literature/stay-compact-closed-bicategories/src/ccb.tex` l. 666–688, "reversing an edge"). The statements are the
agent's. The twin, for step R0, of `TetraRight/PentR3Form` (`cyclicShiftPentR3_eq_pentVar₂_symm`, G2 hand t2).

`cyclicShiftPentR0 R R' S S'` (the step R0 of `cyclicShiftBraidR`, `Cattrace.Bicategory.Monoidal.CyclicShiftBraiding`) is the pentagonator
`π_{S',S,R',R}` varied along `a_{S',S,R'} ⊗ R`, `a_{S',S⊗R',R}` and `a_{S',S,R'⊗R}`; `pentagonCell S' S R' R` (`Weak/Basic`) is `π⁻¹_{S',S,R',R}` varied along the
same three edges; `closeRebracket Y Y' Z Z'` (`ThreeBlockCanonical/Strands`) is `pentagonInvPair Y' Y Z' Z` with the last edge reversed. All three are
one cell: the two below are `pentagonCell` inverted, on the nose. They need a braided (sylleptic) binder only because of the modules in which
`cyclicShiftPentR0` and `closeRebracket` are defined; the forms over the monoidal binder are in `Weak/ThreeBlockCells/PentagonCellForms`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

section Sylleptic

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- The pentagon cell of step R0 is `pentagonCell` inverted: both are the inverse counit of `a_{S',S⊗R',R}`, the inverse counit of `a_{S',S,R'} ⊗ R`, the
pentagonator `π_{S',S,R',R}` and the inverse unit of `a_{S',S,R'⊗R}`, in this order, between the same associators and unitors of `B`. Proof: unfold
the variations; `bicategory`. -/
theorem cyclicShiftPentR0_eq_pentagonCell_symm (R R' S S' : B) :
    cyclicShiftPentR0 R R' S S' = (pentagonCell S' S R' R).symm := by
  ext
  simp only [cyclicShiftPentR0, pentagonCell, varTgtLast, varSrcFirst, varSrcLast, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv]
  bicategory

end Sylleptic

section Braided

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- `closeRebracket` is `pentagonCell` inverted: its definition is the right side of `pentagonCell_symm_eq_pentagonInvPair_unit`
(`Weak/ThreeBlockCells/PentagonCellForms`) at `(Y', Y, Z', Z)`. -/
theorem closeRebracket_eq_pentagonCell_symm (Y Y' Z Z' : B) :
    closeRebracket Y Y' Z Z' = (pentagonCell Y' Y Z' Z).symm :=
  (pentagonCell_symm_eq_pentagonInvPair_unit Y' Y Z' Z).symm

end Braided

end Cattrace.BraidedMonoidalBicategory
