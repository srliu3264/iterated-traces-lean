import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4e1f

/-!
# Region 6f₄e₁: the normal form of `Λ_R` as its chain of segments — the cut: the head cell as the segments of the slide head

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand BB4, 2026-12-02: the finer cut of hand SU3's module
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4e1`, md5 ff077816 before the cut). That module is ONE statement — the 2-cell
of a chain definition is the frame cell followed by the `⊗≫` block of its named segments — proved there by one coherence call (92–94 s).
The statement is kept word for word and the proof is CUT, as in the mirror module of the same name (lead's condition of 2026-12-02; SU3's
recipe): the cells of the definition and the segments of the statement are grouped into parts — raw definitions, cut from the two texts as
they stand, so that the two regroupings are associativity only (CS2's device of Region6f5b0) —, each part is compared by the original proof's
script on its own cells, the parts are glued in groups (a second level, coherence on opaque cells), and the statement is one coherence
call on the frame cell and the opaque groups.
The definition `cyclicShiftLambdaRNF` (Region6f4b10, landed) has eight cells behind its frame cell; the first is the slide head
`slideHexSMidNFHead S R S' R'` (Region6f4b10a: seven cells) in its context, and the statement has the head's seven cells as its segments
1–7. Parts: the head cell with the head's cells 1–4 / 5–7 (segments 1–4, 5–7), the cells 2–5 (segments 8–11), the cells 6–8 (segments 12–14).
This module: `lambdaRNFHalf₁_hom` — the 2-cell of the head cell is the glue of the parts 1, 2 of the statement's block, whiskered by the
g'-block: the head cell as its halves, the two part lemmas, coherence on two opaque cells.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 2000000 in
/-- The head cell of `cyclicShiftLambdaRNF`, as a 2-cell: the segments 1–7 of the statement (grouped), whiskered by the g'-block. -/
theorem lambdaRNFHalf₁_hom (R R' S S' : B) :
    (cyclicShiftLambdaRNFHeadCell R R' S S').hom =
      𝟙 _ ⊗≫ cyclicShiftLambdaRNFSegHalf₁ R R' S S' ▷ (assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ blockBraidWordR R' R S' S ≫ blockBraidBack R' R S' S) ⊗≫ 𝟙 _ := by
  rw [lambdaRNFHeadCell_hom, lambdaRNFPart₁_hom, lambdaRNFPart₂_hom]
  unfold cyclicShiftLambdaRNFSegHalf₁
  bicategory

end BraidedMonoidalBicategory
end Cattrace
