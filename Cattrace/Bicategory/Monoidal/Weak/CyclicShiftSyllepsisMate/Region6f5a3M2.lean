import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5a3M1

/-!
# Region 6f₅a₃: the normal form of the P′-side, the moves — moves 3–3 of 3

Part module of Region6f5a (`pPrime_eq_nf`, the normal form of the P′-side of `M₁₆`; `lem_cyclic_shift_braiding_syllepsis_compat`,
Stage 3, HEAD block; G1 hand RB2, 2026-12-02, with SU2's move engine). The `P'`-side of `M₁₆` is the first factor of `middleM₁₆_split`: the blocks `F₀` (brick PB's frame), `Y₁` (the un-kill of `S×R'`, `S×R` under
`S' ⊗ −` with the closing of `S' ⊗ hexRTgt S R' R`), `Y₂` (the merge `hexR⁻¹_{S,S',R'⊗R}`, then the four letter slides of `S`) and `GBF` (brick GB's
frame). Its normal form keeps the six moves `U(S,R')`, `U(S,R)`, `YBi(S;R',S')`, the two far moves, `YBi(S;R,S')` and no hexagon: the path's closing
of the block crossing `b_{S,S'⊗(R'⊗R)}` cancels against the opening of the slide block (brick `strandBlockCloseR_eq_Path`), the four letter slides
are LA's strand cells (Region6f5a1), and the un-kill of `S×R` passes into the type-A slide in block form (brick
`strandSlideAssocUnkill_eq_Block`).
Of the cells of the blocks (the un-kill written as its three counits, the slide block in strand form) the moves change twelve: from
the inserted pair of `S' ⊗ a_{S,R',R}` to the type-A slide, on the letters `(S ⊗ a_{S',R',R}) ⊙ a•_{S,S',R'⊗R} ⊙ (b_{S,S'} ⊗ (R'⊗R)) ⊙
a_{S',S,R'⊗R}` and the letters inserted behind them. This module: a part of the hom-level move chain of these twelve cells to the four
cells of the normal form, on their own letters. A move is the rewrite of a window of consecutive cells by a brick or the
cancellation of an inverse pair; each theorem is a calc through the pinned forms of its moves.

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

set_option maxHeartbeats 1000000 in
/-- The nested un-kill of `S×R`, the two inserted pairs and the type-A slide `strandSlideAssoc S S' R' R` are the cell `strandSlideAssocUnkillBlock S S' R' R` (the brick `strandSlideAssocUnkill_hom_eq_Block` at `S S' R' R`, its five cells folded into the definition). -/
theorem pPrimeCore_unkillA (R R' S S' : B) :
    𝟙 ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ (braid S R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc R' S R)) ⊗≫
            ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ (braid S R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc R' S R)) ◁ ((whiskerLeftEquivCounit S' (whiskerLeftEquivCounit R' (syllepsis S R))).inv) ⊗≫
            ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ (braid S R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R))) ◁ ((whiskerLeftEquivCounit S' (assocCounit R' R S)).inv ▷ ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)))) ⊗≫
            ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ (braid S R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S)) ◁ ((assocCounit S' (R' ⊗ R) S).inv ▷ ((𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)))) ⊗≫
            (strandSlideAssoc S S' R' R).hom ▷ (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S))) ⊗≫
            𝟙 (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid S R') ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S))) =
    𝟙 ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ (braid S R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc R' S R)) ⊗≫
            (strandSlideAssocUnkillBlock S S' R' R).hom ⊗≫
            𝟙 (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid S R') ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S))) := by
  refine (strandSlideAssocUnkill_hom_eq_Block S S' R' R).trans ?_
  simp only [strandSlideAssocUnkillBlock, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left'_iso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  bicategory

/-- Moves 3–3 of the boundary of the P′-side: the window `kN⁻¹ eT⁻¹ eB⁻¹ sA` is rewritten to `sAU` by `pPrimeCore_unkillA`. -/
theorem pPrimeCore_moves₂ (R R' S S' : B) :
    𝟙 ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S' S (R' ⊗ R)) ⊗≫
        ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S' S (R' ⊗ R)) ◁ ((whiskerLeftEquivCounit S' (assocCounit S R' R)).inv) ⊗≫
        ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) ◁ ((whiskerLeftEquivCounit S' (whiskerRightEquivCounit (syllepsis S R') R)).inv ▷ ((𝟙 S' ⊗ₘ assoc S R' R))) ⊗≫
        ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ (braid S R' ⊗ₘ 𝟙 R))) ◁ (((whiskerLeftEquivCounit S' (assocUnit R' S R).symm)).inv ▷ ((𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ⊗≫
        ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ (braid S R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc R' S R)) ◁ ((whiskerLeftEquivCounit S' (whiskerLeftEquivCounit R' (syllepsis S R))).inv ▷ ((𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ⊗≫
        ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ (braid S R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R))) ◁ ((whiskerLeftEquivCounit S' (assocCounit R' R S)).inv ▷ ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ⊗≫
        ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ (braid S R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S)) ◁ ((assocCounit S' (R' ⊗ R) S).inv ▷ ((𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ⊗≫
        (strandSlideAssoc S S' R' R).hom ▷ (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R)) ⊗≫
        𝟙 (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid S R') ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R)) =
    𝟙 ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S' S (R' ⊗ R)) ⊗≫
        ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S' S (R' ⊗ R)) ◁ ((whiskerLeftEquivCounit S' (assocCounit S R' R)).inv) ⊗≫
        ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) ◁ ((whiskerLeftEquivCounit S' (whiskerRightEquivCounit (syllepsis S R') R)).inv ▷ ((𝟙 S' ⊗ₘ assoc S R' R))) ⊗≫
        ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ (braid S R' ⊗ₘ 𝟙 R))) ◁ (((whiskerLeftEquivCounit S' (assocUnit R' S R).symm)).inv ▷ ((𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ⊗≫
        (strandSlideAssocUnkillBlock S S' R' R).hom ▷ ((𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R)) ⊗≫
        𝟙 (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid S R') ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R)) := by
  calc _ = 𝟙 ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S' S (R' ⊗ R)) ⊗≫
        ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S' S (R' ⊗ R)) ◁ ((whiskerLeftEquivCounit S' (assocCounit S R' R)).inv) ⊗≫
        ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) ◁ ((whiskerLeftEquivCounit S' (whiskerRightEquivCounit (syllepsis S R') R)).inv ▷ ((𝟙 S' ⊗ₘ assoc S R' R))) ⊗≫
        ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ (braid S R' ⊗ₘ 𝟙 R))) ◁ (((whiskerLeftEquivCounit S' (assocUnit R' S R).symm)).inv ▷ ((𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ⊗≫
        (𝟙 ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ (braid S R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc R' S R)) ⊗≫
            ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ (braid S R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc R' S R)) ◁ ((whiskerLeftEquivCounit S' (whiskerLeftEquivCounit R' (syllepsis S R))).inv) ⊗≫
            ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ (braid S R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R))) ◁ ((whiskerLeftEquivCounit S' (assocCounit R' R S)).inv ▷ ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)))) ⊗≫
            ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ (braid S R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S)) ◁ ((assocCounit S' (R' ⊗ R) S).inv ▷ ((𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)))) ⊗≫
            (strandSlideAssoc S S' R' R).hom ▷ (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S))) ⊗≫
            𝟙 (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid S R') ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)))) ▷ ((𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R)) ⊗≫
        𝟙 (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid S R') ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R)) := by bicategory
    _ = _ := by
      conv_lhs => rw [pPrimeCore_unkillA R R' S S']
      bicategory

end BraidedMonoidalBicategory
end Cattrace
