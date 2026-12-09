import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue.TailPentagonPairY5N
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue.TailPentagonPairY9G
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue.F2Block

/-!
# R4a `openingsResidue_tail_pentagon_pair_y` — the pair-Y head of the residue (O)'s tail pentagon identity

Part of `lem_three_block_openings_residue_tail_pentagon` (R4 of the residue (O) = `threeBlockOpeningsResidue_weak`, instance of
`lem_three_block_cyclic_shift_compat_weak`), cut by faces (su's RESIDUE_O_PLAN v1.5 §R4a, statement accepted 2026-11-18 11:23Z). G1 hand LA.

The left tail reaches the cut word `openingsResidueTailMid` by `openingsResiduePairYLeft` (`topTailShift`'s cells, TailPentagonPairY1) and then
RB's `openingsResiduePairZRight` (TailPentagonPairZ) carries it to `openingsResidueTailShift`; the right tail `openingsResidueRightTail` goes
there directly. R4a states that the two composites agree — the F1 + F2 + M1 + M2 identity. PROOF: both sides have been rewritten, atom by atom,
to one and the same chain of 22 factors of landed cells (`leftSide_L8_LA`, TailPentagonPairY4…Y5N: the left side; `rightTail_C59_LA`,
TailPentagonPairY2…Y9G: the right tail, through the F2 brick `f2block_eq` (F2Block, G3 UE2) and the top brick `fiveStrand_inv_tensorLeft_letters`
(RB)); the two right-hand sides are byte-identical, so the two rewrites close the goal. Binder as `Strands` (the statement names the Strands isos).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

section TailPentagon

variable (X X' Y Y' Z Z' : B)

/-- **R4a (`openingsResidue_tail_pentagon_pair_y`)**: the left tail's pair-Y half followed by RB's `openingsResiduePairZRight` equals the whole
right tail, as 2-cells `openingsResidueTailTop ⟶ openingsResidueTailShift` (the plan's `PairYLeft.hom = (RightTail ≪⊗≫ PairZRight.symm).hom`
composed with `PairZRight.hom`). Proof: the two sides' chains `leftSide_L8_LA` (TailPentagonPairY5N) and `rightTail_C59_LA` (TailPentagonPairY9G)
are the same text. -/
theorem openingsResidue_tail_pentagon_pair_y :
    (openingsResiduePairYLeft X X' Y Y' Z Z').hom ≫ (openingsResiduePairZRight X X' Y Y' Z Z').hom =
      (openingsResidueRightTail X X' Y Y' Z Z').hom := by
  rw [leftSide_L8_LA, rightTail_C59_LA]

end TailPentagon

end Cattrace.BraidedMonoidalBicategory
