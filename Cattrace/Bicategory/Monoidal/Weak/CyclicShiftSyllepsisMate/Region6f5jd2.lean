import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5jd0
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5jd2aa

/-!
# Region 6f₅jd₂ (junction JD-2): behind the far move → `cyclicShiftMinWord` — the slide cells' frames against `cyclicShiftReduce₀`'s (STATEMENT STUB)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (statement G1 hand CS, 2026-12-02; `REMAINING_20261202.md` §4d). The two chains are
defined in Region6f₅jd₀ between the same two words; they carry the same moves in the same order — the kill of `S'×S · S×S'`, `whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis S' S) R') R` (the same cell on both sides), and the kill of the pair `S×R' · R'×S`, `whiskerLeftEquivCounit S' (whiskerRightEquivCounit (syllepsis S R') R)` (the same cell: it is the first cell of `cyclicShiftBPairClose`) — and different frame cells.

Cells. Path (20): `strandSlideAssocInv R S' S R'` (11), the unit pair removed, the kill, a counit, a counit, `assocNat (𝟙 S') (braid S R') (𝟙 R)`, the kill of the pair, three counits. Reduction side (31): `cyclicShiftBJDFrame` inverted (9), `cyclicShiftReduce₀Step5` (6), `cyclicShiftReduce₀Step6` (13 with `cyclicShiftFrameC`), `cyclicShiftBPairClose` (3).

Proof in words. Unfold both chains to their cells; carry the frame difference through each move (interchange with frame cells on other letters;
the naturality of `a`/`a•` at the move's letter, the `a•`-squares as mates of the `a`-squares); the pure-frame identities between the moves are
pentagon mates, triangle identities and inverse pairs, as in the junctions JT-1–3 (`BRIEF_JT_20261202.md`). Hints: the inverted frame's first eight cells cancel against the path's unit pair and against `cyclicShiftReduce₀Step5`'s first three cells and the pair's opening frame (the inverted four frame cells of Step 1 meet the path's counit, `assocNat (𝟙 S') (braid S R') (𝟙 R)` and `cyclicShiftBPairClose`'s frame: `pentVar₂ S' S R' R` is the one pentagon cell there); what is left is `cyclicShiftReduce₀Step6` — `cyclicShiftFrameC` (`pentRev R S' S R'`), `pentVar₂ S' R S R'` inverted, `pentagonator S' S R R'` inverted, units and counits — against `strandSlideAssocInv R S' S R'` (`pentRev R S' S R'` first, `pentVar₂ S' R S R'` inverted, `pentVar₁ S' S R R'`, `pentRev S' S R' R` inverted) and the three closing counits. No coherence theorem
is used; the chain engines apply.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **Junction JD-2.** -/
theorem bJunctionD₂ (R R' S S' : B) : cyclicShiftBJDPath₂ R R' S S' = cyclicShiftBJDRed₂ R R' S S' := by
  have hl := bJunctionDTwo_path_bridge R R' S S'
  have hr := bJunctionDTwo_route_bridge R R' S S'
  rw [bJunctionDTwo_chain_eq R R' S S'] at hl
  exact hl.trans hr.symm

end BraidedMonoidalBicategory
end Cattrace
