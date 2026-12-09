import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f3f1
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandRSlideAi
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandRSlideL
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandRSlideR
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandRSlideA

/-!
# Region 6f₅a₁ of the MIRROR mate identity: the four-slide block of the P′ᵐ-side in strand form — moves (part 1)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02): the mirror of RB's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5a1M1` (md5 159313c9; Stage 3 HEAD block, Region6f5a `pPrime_eq_nf`). Hom-level move chain `slideWHexMidMirror_strand_moves…` with the four right-strand slide identities (BrickStrandRSlideL/R/A/Ai).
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

/-- The letterwise mirror of `slideWHexMid_strand_moves₁` (lower module Region6f5a1M1). -/
theorem slideWHexMidMirror_strand_moves₁ (R R' S S' : B) :
    𝟙 ((hexRTgt S' R R' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ braid ((R ⊗ R') ⊗ S') S) ⊗≫
      ((hexRTgt S' R R' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) ◁ ((strandRBlockOpenL S S' R' R).hom) ⊗≫
      ((hexRTgt S' R R' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) ◁ ((strandRBlockOpenL S S' R' R).inv) ⊗≫
      ((hexRTgt S' R R' ⊗ₘ 𝟙 S)) ◁ ((braidNat (assocInv R R' S') (𝟙 S)).hom) ⊗≫
      ((hexRTgt S' R R' ⊗ₘ 𝟙 S)) ◁ ((strandRBlockOpenR S S' R' R).hom ▷ ((𝟙 S ⊗ₘ assocInv R R' S'))) ⊗≫
      (tensorRightComp (braid S' R ⊗ₘ 𝟙 R') (assoc R S' R' ≫ (𝟙 R ⊗ₘ braid S' R')) S).inv ▷ (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S')) ⊗≫
      (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) ◁ ((tensorRightComp (assoc R S' R') (𝟙 R ⊗ₘ braid S' R') S).inv ▷ (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S'))) ⊗≫
      (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S)) ◁ ((strandRBlockOpenR S S' R' R).inv ▷ ((𝟙 S ⊗ₘ assocInv R R' S'))) ⊗≫
      (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ◁ ((braidNat (𝟙 R ⊗ₘ braid S' R') (𝟙 S)).hom ▷ ((𝟙 S ⊗ₘ assocInv R R' S'))) ⊗≫
      (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ◁ ((strandRBlockOpenR S R' S' R).hom ▷ ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S'))) ⊗≫
      (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ◁ ((strandRBlockOpenR S R' S' R).inv ▷ ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S'))) ⊗≫
      (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) ◁ ((braidNat (assoc R S' R') (𝟙 S)).hom ▷ ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S'))) ⊗≫
      (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) ◁ ((strandRBlockOpenL S R' S' R).hom ▷ ((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S'))) ⊗≫
      (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) ◁ ((strandRBlockOpenL S R' S' R).inv ▷ ((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S'))) ⊗≫
      (braidNat (braid S' R ⊗ₘ 𝟙 R') (𝟙 S)).hom ▷ ((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S')) ⊗≫
      (strandRBlockOpenL S R' R S').hom ▷ ((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S')) ⊗≫
      (strandRBlockOpenL S R' R S').inv ▷ ((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S')) ⊗≫
      𝟙 (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S')) =
      𝟙 ((hexRTgt S' R R' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ braid ((R ⊗ R') ⊗ S') S) ⊗≫
      ((hexRTgt S' R R' ⊗ₘ 𝟙 S)) ◁ ((braidNat (assocInv R R' S') (𝟙 S)).hom) ⊗≫
      (tensorRightComp (braid S' R ⊗ₘ 𝟙 R') (assoc R S' R' ≫ (𝟙 R ⊗ₘ braid S' R')) S).inv ▷ (braid (R ⊗ (R' ⊗ S')) S ≫ (𝟙 S ⊗ₘ assocInv R R' S')) ⊗≫
      (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) ◁ ((tensorRightComp (assoc R S' R') (𝟙 R ⊗ₘ braid S' R') S).inv ▷ (braid (R ⊗ (R' ⊗ S')) S ≫ (𝟙 S ⊗ₘ assocInv R R' S'))) ⊗≫
      (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ◁ ((braidNat (𝟙 R ⊗ₘ braid S' R') (𝟙 S)).hom ▷ ((𝟙 S ⊗ₘ assocInv R R' S'))) ⊗≫
      (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ◁ ((strandRBlockOpenR S R' S' R).hom ▷ ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S'))) ⊗≫
      (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ◁ ((strandRBlockOpenR S R' S' R).inv ▷ ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S'))) ⊗≫
      (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) ◁ ((braidNat (assoc R S' R') (𝟙 S)).hom ▷ ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S'))) ⊗≫
      (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) ◁ ((strandRBlockOpenL S R' S' R).hom ▷ ((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S'))) ⊗≫
      (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) ◁ ((strandRBlockOpenL S R' S' R).inv ▷ ((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S'))) ⊗≫
      (braidNat (braid S' R ⊗ₘ 𝟙 R') (𝟙 S)).hom ▷ ((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S')) ⊗≫
      (strandRBlockOpenL S R' R S').hom ▷ ((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S')) ⊗≫
      (strandRBlockOpenL S R' R S').inv ▷ ((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S')) ⊗≫
      𝟙 (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S')) := by
  calc _ = 𝟙 ((hexRTgt S' R R' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ braid ((R ⊗ R') ⊗ S') S) ⊗≫
        ((hexRTgt S' R R' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) ◁ (((strandRBlockOpenL S S' R' R).hom ≫ (strandRBlockOpenL S S' R' R).inv)) ⊗≫
        ((hexRTgt S' R R' ⊗ₘ 𝟙 S)) ◁ ((braidNat (assocInv R R' S') (𝟙 S)).hom) ⊗≫
        ((hexRTgt S' R R' ⊗ₘ 𝟙 S)) ◁ ((strandRBlockOpenR S S' R' R).hom ▷ ((𝟙 S ⊗ₘ assocInv R R' S'))) ⊗≫
        (tensorRightComp (braid S' R ⊗ₘ 𝟙 R') (assoc R S' R' ≫ (𝟙 R ⊗ₘ braid S' R')) S).inv ▷ (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S')) ⊗≫
        (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) ◁ ((tensorRightComp (assoc R S' R') (𝟙 R ⊗ₘ braid S' R') S).inv ▷ (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S'))) ⊗≫
        (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S)) ◁ ((strandRBlockOpenR S S' R' R).inv ▷ ((𝟙 S ⊗ₘ assocInv R R' S'))) ⊗≫
        (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ◁ ((braidNat (𝟙 R ⊗ₘ braid S' R') (𝟙 S)).hom ▷ ((𝟙 S ⊗ₘ assocInv R R' S'))) ⊗≫
        (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ◁ ((strandRBlockOpenR S R' S' R).hom ▷ ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S'))) ⊗≫
        (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ◁ ((strandRBlockOpenR S R' S' R).inv ▷ ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S'))) ⊗≫
        (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) ◁ ((braidNat (assoc R S' R') (𝟙 S)).hom ▷ ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S'))) ⊗≫
        (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) ◁ ((strandRBlockOpenL S R' S' R).hom ▷ ((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S'))) ⊗≫
        (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) ◁ ((strandRBlockOpenL S R' S' R).inv ▷ ((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S'))) ⊗≫
        (braidNat (braid S' R ⊗ₘ 𝟙 R') (𝟙 S)).hom ▷ ((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S')) ⊗≫
        (strandRBlockOpenL S R' R S').hom ▷ ((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S')) ⊗≫
        (strandRBlockOpenL S R' R S').inv ▷ ((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S')) ⊗≫
        𝟙 (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S')) := by bicategory
    _ = 𝟙 ((hexRTgt S' R R' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ braid ((R ⊗ R') ⊗ S') S) ⊗≫
          ((hexRTgt S' R R' ⊗ₘ 𝟙 S)) ◁ ((braidNat (assocInv R R' S') (𝟙 S)).hom) ⊗≫
          (_ ◁ (strandRBlockOpenR S S' R' R).hom ≫ (𝟙 ((hexRTgt S' R R' ⊗ₘ 𝟙 S)) ⊗≫ (tensorRightComp (braid S' R ⊗ₘ 𝟙 R') (assoc R S' R' ≫ (𝟙 R ⊗ₘ braid S' R')) S).inv ⊗≫ (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) ◁ ((tensorRightComp (assoc R S' R') (𝟙 R ⊗ₘ braid S' R') S).inv) ⊗≫ 𝟙 (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S))) ▷ _) ▷ ((𝟙 S ⊗ₘ assocInv R R' S')) ⊗≫
          (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S)) ◁ ((strandRBlockOpenR S S' R' R).inv ▷ ((𝟙 S ⊗ₘ assocInv R R' S'))) ⊗≫
          (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ◁ ((braidNat (𝟙 R ⊗ₘ braid S' R') (𝟙 S)).hom ▷ ((𝟙 S ⊗ₘ assocInv R R' S'))) ⊗≫
          (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ◁ ((strandRBlockOpenR S R' S' R).hom ▷ ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S'))) ⊗≫
          (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ◁ ((strandRBlockOpenR S R' S' R).inv ▷ ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S'))) ⊗≫
          (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) ◁ ((braidNat (assoc R S' R') (𝟙 S)).hom ▷ ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S'))) ⊗≫
          (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) ◁ ((strandRBlockOpenL S R' S' R).hom ▷ ((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S'))) ⊗≫
          (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) ◁ ((strandRBlockOpenL S R' S' R).inv ▷ ((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S'))) ⊗≫
          (braidNat (braid S' R ⊗ₘ 𝟙 R') (𝟙 S)).hom ▷ ((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S')) ⊗≫
          (strandRBlockOpenL S R' R S').hom ▷ ((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S')) ⊗≫
          (strandRBlockOpenL S R' R S').inv ▷ ((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S')) ⊗≫
          𝟙 (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S')) := by
      conv_lhs => rw [Iso.hom_inv_id]
      bicategory
    _ = 𝟙 ((hexRTgt S' R R' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ braid ((R ⊗ R') ⊗ S') S) ⊗≫
          ((hexRTgt S' R R' ⊗ₘ 𝟙 S)) ◁ ((braidNat (assocInv R R' S') (𝟙 S)).hom) ⊗≫
          (tensorRightComp (braid S' R ⊗ₘ 𝟙 R') (assoc R S' R' ≫ (𝟙 R ⊗ₘ braid S' R')) S).inv ▷ (braid (R ⊗ (R' ⊗ S')) S ≫ (𝟙 S ⊗ₘ assocInv R R' S')) ⊗≫
          (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) ◁ ((tensorRightComp (assoc R S' R') (𝟙 R ⊗ₘ braid S' R') S).inv ▷ (braid (R ⊗ (R' ⊗ S')) S ≫ (𝟙 S ⊗ₘ assocInv R R' S'))) ⊗≫
          (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S)) ◁ (((strandRBlockOpenR S S' R' R).hom ≫ (strandRBlockOpenR S S' R' R).inv) ▷ ((𝟙 S ⊗ₘ assocInv R R' S'))) ⊗≫
          (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ◁ ((braidNat (𝟙 R ⊗ₘ braid S' R') (𝟙 S)).hom ▷ ((𝟙 S ⊗ₘ assocInv R R' S'))) ⊗≫
          (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ◁ ((strandRBlockOpenR S R' S' R).hom ▷ ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S'))) ⊗≫
          (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ◁ ((strandRBlockOpenR S R' S' R).inv ▷ ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S'))) ⊗≫
          (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) ◁ ((braidNat (assoc R S' R') (𝟙 S)).hom ▷ ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S'))) ⊗≫
          (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) ◁ ((strandRBlockOpenL S R' S' R).hom ▷ ((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S'))) ⊗≫
          (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) ◁ ((strandRBlockOpenL S R' S' R).inv ▷ ((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S'))) ⊗≫
          (braidNat (braid S' R ⊗ₘ 𝟙 R') (𝟙 S)).hom ▷ ((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S')) ⊗≫
          (strandRBlockOpenL S R' R S').hom ▷ ((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S')) ⊗≫
          (strandRBlockOpenL S R' R S').inv ▷ ((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S')) ⊗≫
          𝟙 (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S')) := by
      conv_lhs => rw [whisker_exchange]
      bicategory
    _ = _ := by
      conv_lhs => rw [Iso.hom_inv_id]
      bicategory

end BraidedMonoidalBicategory
end Cattrace

