import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5a1

/-!
# Region 6f5a3T of the MIRROR mate identity: the tail of the slide block of the P′ᵐ-side in strand form

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02): the mirror of RB2's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5a3T` (md5 6a31aded; Stage 3 HEAD block, Region6f5a `pPrime_eq_nf`: the normal form of the P′ᵐ-side of `Mᵐ₁₆`). `cyclicShiftMirrorSlideWHexMidStrandTail R R' S S'` (the last six cells of the strand form `cyclicShiftMirrorSlideWHexMidStrand`, mirror Region6f5a1) and
`slideWHexMidStrandMirror_eq_tail` (definitions and coherence).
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

/-- The letterwise mirror of `cyclicShiftSlideWHexMidStrandTail` (lower module Region6f5a3T). -/
def cyclicShiftMirrorSlideWHexMidStrandTail (R R' S S' : B) :
    (hexRTgt S' R R' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≅
      braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso ((tensorRightComp (braid S' R ⊗ₘ 𝟙 R') (assoc R S' R' ≫ (𝟙 R ⊗ₘ braid S' R')) S).symm) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S')) ≪⊗≫
    whiskerLeftIso (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) (whiskerRightIso ((tensorRightComp (assoc R S' R') (𝟙 R ⊗ₘ braid S' R') S).symm) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S'))) ≪⊗≫
    whiskerLeftIso (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) (strandRSlideWhiskerLeft S R' S' R) ≪⊗≫
    whiskerLeftIso (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) (whiskerRightIso (strandRSlideAssoc S R' S' R) ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')))) ≪⊗≫
    whiskerRightIso (strandRSlideWhiskerRight S R' R S') ((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R'))) ≪⊗≫
    whiskerRightIso ((strandRBlockOpenL S R' R S').symm) ((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `slideWHexMidStrand_eq_tail` (lower module Region6f5a3T). -/
theorem slideWHexMidStrandMirror_eq_tail (R R' S S' : B) :
    cyclicShiftMirrorSlideWHexMidStrand R R' S S' =
      (Iso.refl _ ≪⊗≫ whiskerLeftIso ((hexRTgt S' R R' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (strandRBlockOpenL S S' R' R) ≪⊗≫
      whiskerLeftIso ((hexRTgt S' R R' ⊗ₘ 𝟙 S)) (strandRSlideAssocInv S S' R' R) ≪⊗≫
      whiskerRightIso (cyclicShiftMirrorSlideWHexMidStrandTail R R' S S') ((𝟙 S ⊗ₘ assocInv R R' S')) ≪⊗≫
      Iso.refl _) := by
  unfold cyclicShiftMirrorSlideWHexMidStrand cyclicShiftMirrorSlideWHexMidStrandTail
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  bicategory

end BraidedMonoidalBicategory
end Cattrace

