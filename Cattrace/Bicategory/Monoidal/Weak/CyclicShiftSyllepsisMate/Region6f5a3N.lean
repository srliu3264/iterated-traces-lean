import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5a2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5a3T
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandSlideAssocUnkill

/-!
# Region 6f₅a₃N: the normal form of the P′-side on the P′-letters — `cyclicShiftPPrimeCoreNF`

Part module of Region6f5a (`pPrime_eq_nf`, the normal form of the P′-side of `M₁₆`; `lem_cyclic_shift_braiding_syllepsis_compat`, Stage 3, HEAD
block; G1 hand RB2, 2026-12-02; CS's REMAINING_20261202 §2; the plan of hand RB accepted by the designer: the four strand identities instead
of a flat chain with boundary bricks). The `P'`-side of `M₁₆` is the first factor of `middleM₁₆_split`: the blocks `F₀` (brick PB's frame), `Y₁` (the un-kill of `S×R'`, `S×R` under
`S' ⊗ −` with the closing of `S' ⊗ hexRTgt S R' R`), `Y₂` (the merge `hexR⁻¹_{S,S',R'⊗R}`, then the four letter slides of `S`) and `GBF` (brick GB's
frame). Its normal form keeps the six moves `U(S,R')`, `U(S,R)`, `YBi(S;R',S')`, the two far moves, `YBi(S;R,S')` and no hexagon: the path's closing
of the block crossing `b_{S,S'⊗(R'⊗R)}` cancels against the opening of the slide block (brick `strandBlockCloseR_eq_Path`), the four letter slides
are LA's strand cells (Region6f5a1), and the un-kill of `S×R` passes into the type-A slide in block form (brick
`strandSlideAssocUnkill_eq_Block`).

* `cyclicShiftPPrimeCoreNF R R' S S'`: the normal form on the `P'`-letters, fourteen named cells in order:
  `cyclicShiftPBFrame` (brick PB's frame); the counit of `a_{S'⊗S,R',R}`; the unit of `a_{S',S,R'⊗R}`, the inverse counit of `S' ⊗ a_{S,R',R}` and
  the un-kill `U(S,R') = (whiskerLeftEquivCounit S' (whiskerRightEquivCounit (syllepsis S R') R))⁻¹` — the three cells of `cyclicShiftBPairOpen`
  (Step 1 of `cyclicShiftBHead₁`), in its order; the pair `(S' ⊗ a_{R',S,R}) (S' ⊗ a•_{R',S,R})` inserted between the letters of that pair;
  `strandSlideAssocUnkillBlock S S' R' R` — the type-A slide of `S` across `a_{S',R',R}` with the un-kill of `S×R` inside it, five cells
  (BrickStrandSlideAssocUnkill): the head `strandSlideAssocHead S S' R' R` of the slide, the un-kill
  `U(S,R) = (whiskerLeftEquivCounit (S' ⊗ R') (syllepsis S R))⁻¹` in block form, its second letter across `a_{S',R',S⊗R}`
  (`(tensorIdLeft S' R' (braid R S))⁻¹`, `assocNat (𝟙 S') (𝟙 R') (braid R S)`), the pentagon variation
  `varSrcFirst (assocCounit (S' ⊗ R') R S) (pentagonator S' R' R S).symm`; the two unfusions of
  `S ⊗ hexSTgt R' R S'`; `strandSlideWhiskerRight S R' S' R` (the Yang–Baxter `tensorRightIso₆₆ (breenFramedIsoMirror S R' S').symm R` and the far
  move `braidInterchange R' S S' R`); `strandSlideAssocInv S R' S' R`; `strandSlideWhiskerLeft S R' R S'` (the far move
  `(braidInterchange S R R' S').symm` and the Yang–Baxter `tensorLeftIso₆₆ R' (breenFramedIsoMirror S R S').symm`); the closing
  `(strandBlockOpenR S R' R S')⁻¹` of the block crossing into `b_{S,R'⊗(R⊗S')}`; `cyclicShiftGBFrame` (brick GB's frame).
* `pPrimeCoreNF_hom_eq_cells`: the normal form at the level of 2-cells, as a `⊗≫` block of nine cells — the last six cells of the slide block
  folded into `cyclicShiftSlideWHexMidStrandTail R R' S S'` (Region6f5a3T), the four cells that the move chain of Region6f5a3M1–M2 produces
  pinned as one window. One coherence proof.

The last cell `(strandBlockOpenR S R' R S')⁻¹` before `cyclicShiftGBFrame` is the closing of BRK-B(E|A): followed by the head
`slideC1Head S R S' R'` of `Λ_R`'s first slide it is `slideBoundaryEA S R' R S'` (BrickSlideBoundaryEA) cell for cell.

Names of the cells in the docstrings: `PB` is `cyclicShiftPBFrame R R' S S'`, `GB` is `cyclicShiftGBFrame R R' S S'`; `A1` is the counit of
`a_{S'⊗S,R',R}`, `A2` the unit of `a_{S',S,R'⊗R}`, `eY` the counit of `S' ⊗ a_{S,R',R}`; `kA`, `kM`, `kN` are the three counits of
`syllepsisHexRStrandsW S' S R' R`: the kill of `S×R'` (`whiskerLeftEquivCounit S' (whiskerRightEquivCounit (syllepsis S R') R)`), the inverse unit
of `a_{R',S,R}` under `S' ⊗ −`, the kill of `S×R` in nested form; `c1f7` is the hexagon `(tensorLeftIso₃₃ S' (hexR S R' R))⁻¹`, `c1f10` the hexagon
`(hexR S S' (R' ⊗ R))⁻¹`, `eX` the counit of `a_{S,S',R'⊗R}`, `eB` the counit of `a_{S',R'⊗R,S}`, `eT` the counit of `S' ⊗ a_{R',R,S}`, `c1u3` the unit of
`a_{S',R'⊗R,S}`; `oR1` is the opening `strandBlockOpenR S S' R' R`, `sA` the type-A slide `strandSlideAssoc S S' R' R`; `sAU` is
`strandSlideAssocUnkillBlock S S' R' R` (BrickStrandSlideAssocUnkill: the head of the type-A slide, the un-kill of `S×R` in block form
`(whiskerLeftEquivCounit (S' ⊗ R') (syllepsis S R))⁻¹`, its second letter across `a_{S',R',S⊗R}`, a pentagon variation); `sT` is
`cyclicShiftSlideWHexMidStrandTail R R' S S'` (Region6f5a3T: the two unfusions of `S ⊗ hexSTgt R' R S'`, `strandSlideWhiskerRight S R' S' R`,
`strandSlideAssocInv S R' S' R`, `strandSlideWhiskerLeft S R' R S'`, `(strandBlockOpenR S R' R S')⁻¹`); `⁻¹` marks the inverse cell.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The normal form of the `P'`-side of `M₁₆` on the `P'`-letters: fourteen named cells (module docstring). -/
def cyclicShiftPPrimeCoreNF (R R' S S' : B) :
    blockStrandWord S R' R S' ≫ assoc (S' ⊗ S) R' R ≅
      braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ blockBraidWordR R' R S' S ≫ blockBraidBack R' R S' S :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftPBFrame R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) (assocCounit (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) (assocUnit S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S' S (R' ⊗ R)) (whiskerRightIso ((whiskerLeftEquivCounit S' (assocCounit S R' R)).symm) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) (whiskerRightIso ((whiskerLeftEquivCounit S' (whiskerRightEquivCounit (syllepsis S R') R)).symm) ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ (braid S R' ⊗ₘ 𝟙 R))) (whiskerRightIso (((whiskerLeftEquivCounit S' (assocUnit R' S R).symm)).symm) ((𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ hexSTgt R' R S')) (whiskerRightIso (strandSlideAssocUnkillBlock S S' R' R) ((𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso ((tensorLeftComp S (𝟙 R' ⊗ₘ braid R S') (assocInv R' S' R ≫ (braid R' S' ⊗ₘ 𝟙 R))).symm) (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid S R') ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (whiskerRightIso ((tensorLeftComp S (assocInv R' S' R) (braid R' S' ⊗ₘ 𝟙 R)).symm) (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid S R') ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R)) (whiskerRightIso (strandSlideWhiskerRight S R' S' R) ((assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (whiskerRightIso (strandSlideAssocInv S R' S' R) (((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso (strandSlideWhiskerLeft S R' R S') ((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R)) ≪⊗≫
    whiskerRightIso ((strandBlockOpenR S R' R S').symm) (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso (braid S (R' ⊗ (R ⊗ S'))) (cyclicShiftGBFrame R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- The normal form of the `P'`-side as the `⊗≫` block of nine cells (the last six cells of the slide block folded into
`cyclicShiftSlideWHexMidStrandTail R R' S S'`), the four cells that the move chain produces pinned as one window; coherence. -/
theorem pPrimeCoreNF_hom_eq_cells (R R' S S' : B) :
    (cyclicShiftPPrimeCoreNF R R' S S').hom =
    𝟙 (blockStrandWord S R' R S' ≫ assoc (S' ⊗ S) R' R) ⊗≫
        (cyclicShiftPBFrame R R' S S').hom ▷ (assoc (S' ⊗ S) R' R) ⊗≫
        ((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ◁ ((assocCounit (S' ⊗ S) R' R).hom) ⊗≫
        ((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ◁ ((assocUnit S' S (R' ⊗ R)).hom) ⊗≫
        ((𝟙 S ⊗ₘ hexSTgt R' R S')) ◁ ((𝟙 ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S' S (R' ⊗ R)) ⊗≫
            ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S' S (R' ⊗ R)) ◁ ((whiskerLeftEquivCounit S' (assocCounit S R' R)).inv) ⊗≫
            ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) ◁ ((whiskerLeftEquivCounit S' (whiskerRightEquivCounit (syllepsis S R') R)).inv ▷ ((𝟙 S' ⊗ₘ assoc S R' R))) ⊗≫
            ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ (braid S R' ⊗ₘ 𝟙 R))) ◁ (((whiskerLeftEquivCounit S' (assocUnit R' S R).symm)).inv ▷ ((𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ⊗≫
            (strandSlideAssocUnkillBlock S S' R' R).hom ▷ ((𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R)) ⊗≫
            𝟙 (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid S R') ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ▷ (assocInv S' S (R' ⊗ R))) ⊗≫
        (cyclicShiftSlideWHexMidStrandTail R R' S S').hom ▷ ((assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R)) ⊗≫
        (braid S (R' ⊗ (R ⊗ S'))) ◁ ((cyclicShiftGBFrame R R' S S').hom) ⊗≫
        𝟙 (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ blockBraidWordR R' R S' S ≫ blockBraidBack R' R S' S) := by
  unfold cyclicShiftPPrimeCoreNF
  simp only [cyclicShiftSlideWHexMidStrandTail, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
