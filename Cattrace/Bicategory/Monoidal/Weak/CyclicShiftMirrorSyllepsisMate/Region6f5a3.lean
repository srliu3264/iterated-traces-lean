import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5a2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5a3T
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4ck

/-!
# Region 6f5a3 of the MIRROR mate identity: the core of the P′ᵐ-side as a block of cells — `pPrimeCoreMirror_hom_eq_cells`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02): the mirror of RB2's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5a3` (md5 c413083d; Stage 3 HEAD block, Region6f5a `pPrime_eq_nf`: the normal form of the P′ᵐ-side of `Mᵐ₁₆`). The core with its cells unfolded, the slide block in strand form with its tail as one cell and the un-kill as its three counits, as a `⊗≫` block in
which the twelve cells that the moves change stand as one window. One coherence proof. The bricks are the right-strand twins `strandRBlockCloseL_eq_Path` (BrickStrandRBlockClose) and `strandRSlideAssocInvUnkill_eq_Block`
(BrickStrandRSlideAssocInvUnkill); the un-kill as its three counits is SU2's `syllepsisHexSStrandsWR_eq_three` (lower Region6f4ck), the mirror of RB2's
`syllepsisHexRStrandsW_eq_three`.
Letterwise mirror by hand BB's generator (`gen_region.py` on `gm.py`, run from `BB3/s3/`: objects reversed, `assoc ↔ assocInv`, `hexR ↔ hexS`,
`pentagonator ↔ pentRev`, `assocNat ↔ assocInvNat`, `tensorLeftComp ↔ tensorRightComp`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`,
`assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `cyclicShiftX ↦ cyclicShiftMirrorX` at the same
`R R' S S'`; generic declarations are twins at the lower argument lists: `slide… ↦ slideR…`, `HexS ↦ HexR`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `pPrimeCore_hom_eq_cells` (lower module Region6f5a3). -/
theorem pPrimeCoreMirror_hom_eq_cells (R R' S S' : B) :
    (cyclicShiftMirrorPPrimeCore R R' S S').hom =
      𝟙 (strandBlockWord S' R R' S ≫ assocInv R R' (S ⊗ S')) ⊗≫
      (cyclicShiftMirrorPBFrame R R' S S').hom ▷ (assocInv R R' (S ⊗ S')) ⊗≫
      ((hexRTgt S' R R' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ◁ ((assocUnit R R' (S ⊗ S')).inv) ⊗≫
      ((hexRTgt S' R R' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ◁ ((assocCounit (R ⊗ R') S S').inv) ⊗≫
      ((hexRTgt S' R R' ⊗ₘ 𝟙 S)) ◁ ((𝟙 ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S') ⊗≫ ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S') ◁ ((whiskerRightEquivCounit ((assocUnit R R' S).symm) S').inv) ⊗≫ ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S')) ◁ ((whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis R' S)) S').inv ▷ ((assocInv R R' S ⊗ₘ 𝟙 S'))) ⊗≫ ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid R' S) ⊗ₘ 𝟙 S')) ◁ (((whiskerRightEquivCounit (assocCounit R S R') S')).inv ▷ (((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S'))) ⊗≫ ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid R' S) ⊗ₘ 𝟙 S') ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) ◁ ((whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis R S) R') S').inv ▷ ((assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S'))) ⊗≫ ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S')) ◁ ((tensorRightIso₃₃ (hexS R R' S) S').inv ▷ (((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S'))) ⊗≫ ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S') ◁ ((whiskerRightEquivCounit ((assocUnit R R' S).symm) S').hom ▷ ((braid (R ⊗ R') S ⊗ₘ 𝟙 S') ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S'))) ⊗≫ ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ (braid (R ⊗ R') S ⊗ₘ 𝟙 S')) ◁ ((assocUnit S (R ⊗ R') S').hom ▷ ((assocInv S R R' ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S'))) ⊗≫ ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S) ◁ ((hexS (R ⊗ R') S' S).inv ▷ (assoc S (R ⊗ R') S' ≫ assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S'))) ⊗≫ ((assocInv R R' S' ⊗ₘ 𝟙 S)) ◁ ((assocUnit (R ⊗ R') S' S).inv ▷ (braid ((R ⊗ R') ⊗ S') S ≫ assocInv S (R ⊗ R') S' ≫ assoc S (R ⊗ R') S' ≫ assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S'))) ⊗≫ ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ braid ((R ⊗ R') ⊗ S') S) ◁ ((assocCounit S (R ⊗ R') S').hom ▷ (assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S'))) ⊗≫ ((assocInv R R' S' ⊗ₘ 𝟙 S)) ◁ ((strandRBlockOpenL S S' R' R).hom ▷ (assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S'))) ⊗≫ (strandRSlideAssocInv S S' R' R).hom ▷ (assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S')) ⊗≫ 𝟙 (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S'))) ▷ (assoc (R ⊗ R') S S')) ⊗≫
      (cyclicShiftMirrorSlideWHexMidStrandTail R R' S S').hom ▷ ((𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ⊗≫
      (braid ((S' ⊗ R) ⊗ R') S) ◁ ((cyclicShiftMirrorGBFrame R R' S S').hom) ⊗≫
      𝟙 (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≫ blockBraidFront S S' R R' ≫ blockBraidWordL S S' R R' ≫ blockBraidBack S S' R R') := by
  unfold cyclicShiftMirrorPPrimeCore cyclicShiftMirrorRCoreSuffixA cyclicShiftMirrorPPartLeft cyclicShiftMirrorRCoreSuffixBL
  rw [slideWHexMidMirror_eq_strand, slideWHexMidStrandMirror_eq_tail, syllepsisHexSStrandsWR_eq_three]
  simp only [Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  bicategory

end BraidedMonoidalBicategory
end Cattrace

