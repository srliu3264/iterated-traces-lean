import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5j0
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5j2s

/-!
# Region 6f₅j₂ (junction JT-2): after `K(S',S)` → after `K(S',R')` — the path's frames against the slide cells' frames (STATEMENT STUB)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (statement G1 hand CS, 2026-12-02; `REMAINING_20261202.md` §4c). The two chains are
defined in Region6f₅j₀ between the same two words; they carry the same moves in the same order — `F` = `(braidInterchange R' R S' S).symm`, `YBi(R;S',R')` = `tensorRightIso₆₆ (breenFramedIsoMirror R S' R').symm S`, the kill `whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis S' R') R) S` — the same three cells in the same slot forms on both sides — and different frame cells.

Cells. Path: the six cells of `cyclicShiftBCSeven`, the first ten of `cyclicShiftBCTen`, the three of `cyclicShiftFrameD`, the Yang–Baxter cell, the kill — 21 cells; route: the fourteen cells of `strandSlideAssoc R R' S' S`, the nine of `strandSlideNWinLeft R S' R' S` — 23 cells.

Proof in words. Unfold both chains to their cells. Carry the frame difference through each move: the three moves stand in the same slot form on
both sides (where the kill changes slot, by the SL lemma named below), so each passage is an interchange of the move with frame cells on other
letters or the naturality of `a`/`a•` at the move's letter (`assocNat`/`assocInvNat` with `tensorIdLeft/Right`; `assocInvNat` is the mate of
`assocNat`: `assocInvNat_eq_counit_counitInv_assocNat`, `assocNat_inv_unitInv_eq_assocInvNat`, Region6f4b5k and its kit). What is left between
two moves is a pure-frame identity: pentagon cells and their mates (`pentRev`, `pentVar₁–₄`, `pentagonator`; the mate relations are the
definitions of the variations and the lemmas of the `fullMate`/`DemateTransparency` kit), units and counits of `a ⊣ a•` (triangle identities),
inverse pairs. Hints: three groups of frame cells, each on its own letters: (i) on `R×R'` and `S'×R'`: `cyclicShiftBCTen`'s cells 1–5 against the slide's cells 1–5 and the window's cell 7 (`pentVar₁ R R' S' S` with a counit against `pentRev R R' S' S` with two unit pairs); (ii) on `R×S'`: cells 6–7 and `cyclicShiftFrameD` against the slide's cells 6–8 (`pentagonator R' R S' S` against `pentVar₂ R' R S' S`); (iii) on `R×S`, `R'×S'`: `cyclicShiftBCSeven`'s `pentRev R' S' S R` and cells 8–10 against the slide's cells 9–14 and the window's cells 1–6 (`pentVar₁ R' S' R S`, `pentVar₂ R' S' S R`). No coherence theorem is used; the chain engines (SU2's `moves2`/`gen_bnd` on a trimmed window; CR's chain engine
with its reducer: inverse pairs, triangle identities, `a•`'s naturality as the mate of `a`'s; `Cattrace.Bicategory.HeadAction` for chains on
right-nested words) apply.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **Junction JT-2.** -/
theorem bJunction₂ (R R' S S' : B) : cyclicShiftBJPath₂ R R' S S' = cyclicShiftBJRoute₂ R R' S S' := by
  have hl := bJunctionTwo_path_bridge R R' S S'
  have hr := bJunctionTwo_route_bridge R R' S S'
  rw [bJunctionTwo_chain_eq R R' S S'] at hl
  exact hl.trans hr.symm

end BraidedMonoidalBicategory
end Cattrace
