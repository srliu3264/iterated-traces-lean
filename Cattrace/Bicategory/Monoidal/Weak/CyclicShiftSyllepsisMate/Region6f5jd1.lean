import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5jd0
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5jd1t

/-!
# Region 6f₅jd₁ (junction JD-1): behind `K(S',R')` → behind the far move `braidInterchange S' R S R'` — the slide cells' frames against `cyclicShiftReduce₀`'s (STATEMENT STUB)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (statement G1 hand CS, 2026-12-02; `REMAINING_20261202.md` §4d). The two chains are
defined in Region6f₅jd₀ between the same two words; they carry the same moves in the same order — `YBi(R;S',S)` = `tensorRightIso₆₆ (breenFramedIsoMirror R S' S).symm R'` and the far move `braidInterchange S' R S R'` — the same two cells in the same slot forms on both sides — and different frame cells.

Cells. Path (31): the four frame cells of `cyclicShiftBHStep₁` on the pair (`pentVar₂ S' S R' R`, a unit, `a` passes `S×R'`, a counit pair), six frame cells on `S'×S`, `R×S` (`a` passes `R×S`; `a•` passes `S'×S`, a unit pair, `pentRev R S S' R'`, a counit), `strandSlideAssoc R S S' R'` (14), `strandSlideWhiskerRight R S' S R'` (7). Reduction side (20): `cyclicShiftReduce₀Step3` (`cyclicShiftFrameB`, an `a`-square, a counit pair, the Yang–Baxter cell), `cyclicShiftReduce₀Step4` (`pentagonator S S' R R'`, two `a`-squares, the far move), `cyclicShiftBJDFrame` (9).

Proof in words. Unfold both chains to their cells; carry the frame difference through each move (interchange with frame cells on other letters;
the naturality of `a`/`a•` at the move's letter, the `a•`-squares as mates of the `a`-squares); the pure-frame identities between the moves are
pentagon mates, triangle identities and inverse pairs, as in the junctions JT-1–3 (`BRIEF_JT_20261202.md`). Hints: the pair's four frame cells are the last four cells of `cyclicShiftBJDFrame` — exchange them out first (they act on the letters behind `a_{S'⊗S,R',R}` and on it; the cells of `cyclicShiftReduce₀Step3`, `Step4` act in front); the path's cell `(assocInvNat (𝟙 R) (braid S' S) (𝟙 R')).symm` is the inverse of the first cell of `strandSlideWhiskerRight R S' S R'`; `cyclicShiftFrameB`'s `pentVar₂ S R S' R'` against the slide's `pentVar₂ S R S' R'` (sixth cell of `strandSlideAssoc R S S' R'`); `pentagonator S S' R R'` and `pentRev S S' R' R` (in the frame) against the slide's `pentVar₁ S S' R R'`, `pentVar₂ S S' R' R`; `pentRev R S S' R'` against the slide's `(pentRev R S S' R').symm`. No coherence theorem
is used; the chain engines apply.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **Junction JD-1.** -/
theorem bJunctionD₁ (R R' S S' : B) : cyclicShiftBJDPath₁ R R' S S' = cyclicShiftBJDRed₁ R R' S S' := by
  have hl := bJunctionDOne_path_bridge R R' S S'
  have hr := bJunctionDOne_route_bridge R R' S S'
  rw [bJunctionDOne_chain_eq R R' S S'] at hl
  exact hl.trans hr.symm

end BraidedMonoidalBicategory
end Cattrace
