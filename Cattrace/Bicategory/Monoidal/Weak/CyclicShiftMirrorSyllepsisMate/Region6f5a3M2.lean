import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5a3M1

/-!
# Region 6f5a3M2 of the MIRROR mate identity: the normal form of the P′ᵐ-side, the moves — move 3 of 3

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02): the mirror of RB2's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5a3M2` (md5 20f3e3da; Stage 3 HEAD block, Region6f5a `pPrime_eq_nf`: the normal form of the P′ᵐ-side of `Mᵐ₁₆`). `pPrimeCoreMirror_unkillA` and `pPrimeCoreMirror_moves₂`. The bricks are the right-strand twins `strandRBlockCloseL_eq_Path` (BrickStrandRBlockClose) and `strandRSlideAssocInvUnkill_eq_Block`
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
/-- The letterwise mirror of `pPrimeCore_unkillA` (lower module Region6f5a3M2). -/
theorem pPrimeCoreMirror_unkillA (R R' S S' : B) :
    𝟙 ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid R' S) ⊗ₘ 𝟙 S') ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) ⊗≫
      ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid R' S) ⊗ₘ 𝟙 S') ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) ◁ ((whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis R S) R') S').inv) ⊗≫
      ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid R' S) ⊗ₘ 𝟙 S') ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S')) ◁ ((whiskerRightEquivCounit ((assocUnit S R R').symm) S').inv ▷ (((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S'))) ⊗≫
      ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid R' S) ⊗ₘ 𝟙 S') ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S')) ◁ ((assocUnit S (R ⊗ R') S').hom ▷ ((assocInv S R R' ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S'))) ⊗≫
      (strandRSlideAssocInv S S' R' R).hom ▷ (assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S')) ⊗≫
      𝟙 (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S')) =
      𝟙 ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid R' S) ⊗ₘ 𝟙 S') ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) ⊗≫
      (strandRSlideAssocInvUnkillBlock S S' R' R).hom ⊗≫
      𝟙 (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S')) := by
  refine (strandRSlideAssocInvUnkill_hom_eq_Block S S' R' R).trans ?_
  simp only [strandRSlideAssocInvUnkillBlock, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  bicategory

/-- The letterwise mirror of `pPrimeCore_moves₂` (lower module Region6f5a3M2). -/
theorem pPrimeCoreMirror_moves₂ (R R' S S' : B) :
    𝟙 ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S') ⊗≫
      ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S') ◁ ((whiskerRightEquivCounit ((assocUnit R R' S).symm) S').inv) ⊗≫
      ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S')) ◁ ((whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis R' S)) S').inv ▷ ((assocInv R R' S ⊗ₘ 𝟙 S'))) ⊗≫
      ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid R' S) ⊗ₘ 𝟙 S')) ◁ (((whiskerRightEquivCounit (assocCounit R S R') S')).inv ▷ (((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S'))) ⊗≫
      ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid R' S) ⊗ₘ 𝟙 S') ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) ◁ ((whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis R S) R') S').inv ▷ ((assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S'))) ⊗≫
      ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid R' S) ⊗ₘ 𝟙 S') ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S')) ◁ ((whiskerRightEquivCounit ((assocUnit S R R').symm) S').inv ▷ (((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S'))) ⊗≫
      ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid R' S) ⊗ₘ 𝟙 S') ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S')) ◁ ((assocUnit S (R ⊗ R') S').hom ▷ ((assocInv S R R' ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S'))) ⊗≫
      (strandRSlideAssocInv S S' R' R).hom ▷ (assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S')) ⊗≫
      𝟙 (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S')) =
      𝟙 ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S') ⊗≫
      ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S') ◁ ((whiskerRightEquivCounit ((assocUnit R R' S).symm) S').inv) ⊗≫
      ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S')) ◁ ((whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis R' S)) S').inv ▷ ((assocInv R R' S ⊗ₘ 𝟙 S'))) ⊗≫
      ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid R' S) ⊗ₘ 𝟙 S')) ◁ (((whiskerRightEquivCounit (assocCounit R S R') S')).inv ▷ (((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S'))) ⊗≫
      (strandRSlideAssocInvUnkillBlock S S' R' R).hom ▷ ((assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S')) ⊗≫
      𝟙 (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S')) := by
  calc _ = 𝟙 ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S') ⊗≫
        ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S') ◁ ((whiskerRightEquivCounit ((assocUnit R R' S).symm) S').inv) ⊗≫
        ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S')) ◁ ((whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis R' S)) S').inv ▷ ((assocInv R R' S ⊗ₘ 𝟙 S'))) ⊗≫
        ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid R' S) ⊗ₘ 𝟙 S')) ◁ (((whiskerRightEquivCounit (assocCounit R S R') S')).inv ▷ (((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S'))) ⊗≫
        (𝟙 ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid R' S) ⊗ₘ 𝟙 S') ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) ⊗≫
        ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid R' S) ⊗ₘ 𝟙 S') ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) ◁ ((whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis R S) R') S').inv) ⊗≫
        ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid R' S) ⊗ₘ 𝟙 S') ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S')) ◁ ((whiskerRightEquivCounit ((assocUnit S R R').symm) S').inv ▷ (((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S'))) ⊗≫
        ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid R' S) ⊗ₘ 𝟙 S') ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S')) ◁ ((assocUnit S (R ⊗ R') S').hom ▷ ((assocInv S R R' ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S'))) ⊗≫
        (strandRSlideAssocInv S S' R' R).hom ▷ (assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S')) ⊗≫
        𝟙 (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S'))) ▷ ((assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S')) ⊗≫
        𝟙 (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S')) := by bicategory
    _ = _ := by
      conv_lhs => rw [pPrimeCoreMirror_unkillA R R' S S']
      bicategory

end BraidedMonoidalBicategory
end Cattrace

