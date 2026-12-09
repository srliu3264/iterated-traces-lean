import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5a2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5a3T
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5ak

/-!
# Region 6f₅a₃: the core of the P′-side as a block of cells — `pPrimeCore_hom_eq_cells`

Part module of Region6f5a (`pPrime_eq_nf`, the normal form of the P′-side of `M₁₆`; `lem_cyclic_shift_braiding_syllepsis_compat`, Stage 3, HEAD
block; G1 hand RB2, 2026-12-02). `cyclicShiftPPrimeCore R R' S S'` (Region6f5a2) is four cells; with `cyclicShiftRCoreSuffixA`,
`cyclicShiftPPartLeft`, `cyclicShiftRCoreSuffixBL` unfolded, the slide block in strand form with its tail as one cell
(`slideWHexMid_eq_strand`, Region6f5a1; `slideWHexMidStrand_eq_tail`, Region6f5a3T) and the un-kill written as its three counits
(`syllepsisHexRStrandsW_eq_three`, Region6f5ak) it is a chain of seventeen cells. This module states that chain at the level of 2-cells, as a `⊗≫`
block in which the twelve cells that the moves of Region6f5a3M1–M2 change stand as one window — whiskered on the left by
`S ⊗ hexSTgt R' R S'` and on the right by `a•_{S',S,R'⊗R}` — between the three cells in front of them (`cyclicShiftPBFrame`, the counit of
`a_{S'⊗S,R',R}`, the unit of `a_{S',S,R'⊗R}`) and the two cells behind (the tail of the slide block, `cyclicShiftGBFrame`). One coherence proof.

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
/-- The core of the `P'`-side as the `⊗≫` block of its seventeen cells, the twelve cells of the move chain pinned as one window: `cyclicShiftRCoreSuffixA`,
`cyclicShiftPPartLeft`, `cyclicShiftRCoreSuffixBL` unfolded, the slide block in strand form with its tail as one cell (`slideWHexMid_eq_strand`,
`slideWHexMidStrand_eq_tail`), the un-kill as its three counits (`syllepsisHexRStrandsW_eq_three`); coherence. -/
theorem pPrimeCore_hom_eq_cells (R R' S S' : B) :
    (cyclicShiftPPrimeCore R R' S S').hom =
    𝟙 (blockStrandWord S R' R S' ≫ assoc (S' ⊗ S) R' R) ⊗≫
        (cyclicShiftPBFrame R R' S S').hom ▷ (assoc (S' ⊗ S) R' R) ⊗≫
        ((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ◁ ((assocCounit (S' ⊗ S) R' R).hom) ⊗≫
        ((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ◁ ((assocUnit S' S (R' ⊗ R)).hom) ⊗≫
        ((𝟙 S ⊗ₘ hexSTgt R' R S')) ◁ ((𝟙 ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S' S (R' ⊗ R)) ⊗≫
            ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S' S (R' ⊗ R)) ◁ ((whiskerLeftEquivCounit S' (assocCounit S R' R)).inv) ⊗≫
            ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) ◁ ((whiskerLeftEquivCounit S' (whiskerRightEquivCounit (syllepsis S R') R)).inv ▷ ((𝟙 S' ⊗ₘ assoc S R' R))) ⊗≫
            ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ (braid S R' ⊗ₘ 𝟙 R))) ◁ (((whiskerLeftEquivCounit S' (assocUnit R' S R).symm)).inv ▷ ((𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ⊗≫
            ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ (braid S R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc R' S R)) ◁ ((whiskerLeftEquivCounit S' (whiskerLeftEquivCounit R' (syllepsis S R))).inv ▷ ((𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ⊗≫
            ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) ◁ ((tensorLeftIso₃₃ S' (hexR S R' R)).inv ▷ ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ⊗≫
            ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S' S (R' ⊗ R)) ◁ ((whiskerLeftEquivCounit S' (assocCounit S R' R)).hom ▷ ((𝟙 S' ⊗ₘ braid S (R' ⊗ R)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ⊗≫
            ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ braid S (R' ⊗ R))) ◁ ((assocCounit S' (R' ⊗ R) S).inv ▷ ((𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ⊗≫
            ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R)) ◁ ((hexR S S' (R' ⊗ R)).inv ▷ (assocInv S' (R' ⊗ R) S ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ⊗≫
            ((𝟙 S ⊗ₘ assoc S' R' R)) ◁ ((assocCounit S S' (R' ⊗ R)).hom ▷ (braid S (S' ⊗ (R' ⊗ R)) ≫ assoc S' (R' ⊗ R) S ≫ assocInv S' (R' ⊗ R) S ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ⊗≫
            ((𝟙 S ⊗ₘ assoc S' R' R) ≫ braid S (S' ⊗ (R' ⊗ R))) ◁ ((assocUnit S' (R' ⊗ R) S).inv ▷ (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ⊗≫
            ((𝟙 S ⊗ₘ assoc S' R' R)) ◁ ((strandBlockOpenR S S' R' R).hom ▷ (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ⊗≫
            (strandSlideAssoc S S' R' R).hom ▷ (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R)) ⊗≫
            𝟙 (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid S R') ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ▷ (assocInv S' S (R' ⊗ R))) ⊗≫
        (cyclicShiftSlideWHexMidStrandTail R R' S S').hom ▷ ((assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R)) ⊗≫
        (braid S (R' ⊗ (R ⊗ S'))) ◁ ((cyclicShiftGBFrame R R' S S').hom) ⊗≫
        𝟙 (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ blockBraidWordR R' R S' S ≫ blockBraidBack R' R S' S) := by
  unfold cyclicShiftPPrimeCore cyclicShiftRCoreSuffixA cyclicShiftPPartLeft cyclicShiftRCoreSuffixBL
  rw [slideWHexMid_eq_strand, slideWHexMidStrand_eq_tail, syllepsisHexRStrandsW_eq_three]
  simp only [Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv, bicategoricalIsoComp,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso,
    BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
