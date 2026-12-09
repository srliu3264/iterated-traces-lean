import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTetrahedronRWordFRM1

/-!
# BRK-Tᵐ on words, right strand — the f-side: the route in normal form (moves, part 2)

Brick for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02; CS's fit of 2026-12-02 for the
right-strand twins: at the lower argument lists, beside the lower brick). The right-strand twin of LA's `BrickTetrahedronWordFRM2` (md5 b5b1e339): part of `triangleSlideRSideLast_eq_route` (hom-level move chain).
Every declaration is the letterwise mirror (hand BB's generic mirror `gm.py`, run from `BB3/s3/`: objects reversed, `assoc ↔ assocInv`, `assocNat ↔ assocInvNat`, `hexR ↔ hexS` with their variations, `pentagonator ↔ pentRev`, `pentVar₁/₂ X Y Z W ↦ pentVar₁/₂Mirror W Z Y X`, `tensorIdLeft ↔ tensorIdRight`, `tensorLeftIso… X e ↔ tensorRightIso… eᵐ X`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `braidNat f g ↦ braidNat gᵐ fᵐ`, `braidInterchange X Y Z W ↦ (braidInterchange W Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`)
of the lower declaration of the same place, statement and proof, at the same argument list (`triangleSlide… ↦ triangleSlideR…`, `braidNat_triangle… ↦ braidNatR_triangle…`; the slide cells and openings are those of BrickStrandRSlideCells).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letterwise mirror of `triangleSlideRouteLastFlat_moves₂` (BrickTetrahedronWordFRM2), at the same arguments. -/
theorem triangleSlideRRouteLastFlat_moves₂ (X Y Z W : B) :
    𝟙 ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ ((𝟙 Y ⊗ₘ braid W Z) ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid W X)) ≫ (𝟙 Y ⊗ₘ assocInv Z X W) ≫ (𝟙 Y ⊗ₘ (braid Z X ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc X Z W) ≫ assocInv Y X (Z ⊗ W) ≫ (braid Y X ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc X Y (Z ⊗ W)) ⊗≫
      ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ ((𝟙 Y ⊗ₘ braid W Z) ⊗ₘ 𝟙 X)) ◁ ((strandRBlockOpenR X W Z Y).inv) ⊗≫
      ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc Y W Z ⊗ₘ 𝟙 X)) ◁ ((braidNat (𝟙 Y ⊗ₘ braid W Z) (𝟙 X)).hom) ⊗≫
      ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) ◁ ((braidNat (assoc Y W Z) (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z)))) ⊗≫
      ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X)) ◁ ((braidNat (braid W Y ⊗ₘ 𝟙 Z) (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ assoc Y W Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z)))) ⊗≫
      ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X)) ◁ ((braidNat (assocInv W Y Z) (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ (braid W Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z)))) ⊗≫
      ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X)) ◁ ((strandRBlockOpenR X Z Y W).hom ▷ ((𝟙 X ⊗ₘ assocInv W Y Z) ≫ (𝟙 X ⊗ₘ (braid W Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z)))) ⊗≫
      ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X)) ◁ ((strandRBlockOpenR X Z Y W).inv ▷ ((𝟙 X ⊗ₘ assocInv W Y Z) ≫ (𝟙 X ⊗ₘ (braid W Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z)))) ⊗≫
      ((assoc W Z Y ⊗ₘ 𝟙 X)) ◁ ((braidNat (𝟙 W ⊗ₘ braid Z Y) (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ assocInv W Y Z) ≫ (𝟙 X ⊗ₘ (braid W Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z)))) ⊗≫
      ((assoc W Z Y ⊗ₘ 𝟙 X)) ◁ ((strandRBlockOpenR X Y Z W).hom ▷ ((𝟙 X ⊗ₘ (𝟙 W ⊗ₘ braid Z Y)) ≫ (𝟙 X ⊗ₘ assocInv W Y Z) ≫ (𝟙 X ⊗ₘ (braid W Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z)))) ⊗≫
      ((assoc W Z Y ⊗ₘ 𝟙 X)) ◁ ((strandRBlockOpenR X Y Z W).inv ▷ ((𝟙 X ⊗ₘ (𝟙 W ⊗ₘ braid Z Y)) ≫ (𝟙 X ⊗ₘ assocInv W Y Z) ≫ (𝟙 X ⊗ₘ (braid W Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z)))) ⊗≫
      (braidNat (assoc W Z Y) (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ (𝟙 W ⊗ₘ braid Z Y)) ≫ (𝟙 X ⊗ₘ assocInv W Y Z) ≫ (𝟙 X ⊗ₘ (braid W Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z))) ⊗≫
      (strandRBlockOpenL X Y Z W).hom ▷ ((𝟙 X ⊗ₘ assoc W Z Y) ≫ (𝟙 X ⊗ₘ (𝟙 W ⊗ₘ braid Z Y)) ≫ (𝟙 X ⊗ₘ assocInv W Y Z) ≫ (𝟙 X ⊗ₘ (braid W Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z))) ⊗≫
      (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ (assoc W Z X ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid Z X) ⊗ₘ 𝟙 Y) ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y) ◁ ((tensorLeftComp₆ X (assoc W Z Y) (𝟙 W ⊗ₘ braid Z Y) (assocInv W Y Z) (braid W Y ⊗ₘ 𝟙 Z) (assoc Y W Z) (𝟙 Y ⊗ₘ braid W Z)).hom) ⊗≫
      (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ (assoc W Z X ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid Z X) ⊗ₘ 𝟙 Y) ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y) ◁ ((tensorLeftIso₁₁ X (breenFramedIsoMirrorR W Z Y)).hom) ⊗≫
      (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ (assoc W Z X ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid Z X) ⊗ₘ 𝟙 Y) ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y) ◁ ((tensorLeftComp₆ X (braid W Z ⊗ₘ 𝟙 Y) (assoc Z W Y) (𝟙 Z ⊗ₘ braid W Y) (assocInv Z Y W) (braid Z Y ⊗ₘ 𝟙 W) (assoc Y Z W)).inv) ⊗≫
      𝟙 (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ (assoc W Z X ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid Z X) ⊗ₘ 𝟙 Y) ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) ≫ (𝟙 X ⊗ₘ (braid Z Y ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y Z W)) =
      𝟙 ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ ((𝟙 Y ⊗ₘ braid W Z) ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid W X)) ≫ (𝟙 Y ⊗ₘ assocInv Z X W) ≫ (𝟙 Y ⊗ₘ (braid Z X ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc X Z W) ≫ assocInv Y X (Z ⊗ W) ≫ (braid Y X ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc X Y (Z ⊗ W)) ⊗≫
      ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ ((𝟙 Y ⊗ₘ braid W Z) ⊗ₘ 𝟙 X)) ◁ ((strandRBlockOpenR X W Z Y).inv) ⊗≫
      ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc Y W Z ⊗ₘ 𝟙 X)) ◁ ((braidNat (𝟙 Y ⊗ₘ braid W Z) (𝟙 X)).hom) ⊗≫
      ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) ◁ ((braidNat (assoc Y W Z) (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z)))) ⊗≫
      ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X)) ◁ ((braidNat (braid W Y ⊗ₘ 𝟙 Z) (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ assoc Y W Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z)))) ⊗≫
      ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X)) ◁ ((braidNat (assocInv W Y Z) (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ (braid W Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z)))) ⊗≫
      ((assoc W Z Y ⊗ₘ 𝟙 X)) ◁ ((braidNat (𝟙 W ⊗ₘ braid Z Y) (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ assocInv W Y Z) ≫ (𝟙 X ⊗ₘ (braid W Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z)))) ⊗≫
      (braidNat (assoc W Z Y) (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ (𝟙 W ⊗ₘ braid Z Y)) ≫ (𝟙 X ⊗ₘ assocInv W Y Z) ≫ (𝟙 X ⊗ₘ (braid W Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z))) ⊗≫
      (strandRBlockOpenL X Y Z W).hom ▷ ((𝟙 X ⊗ₘ assoc W Z Y) ≫ (𝟙 X ⊗ₘ (𝟙 W ⊗ₘ braid Z Y)) ≫ (𝟙 X ⊗ₘ assocInv W Y Z) ≫ (𝟙 X ⊗ₘ (braid W Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z))) ⊗≫
      (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ (assoc W Z X ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid Z X) ⊗ₘ 𝟙 Y) ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y) ◁ ((tensorLeftComp₆ X (assoc W Z Y) (𝟙 W ⊗ₘ braid Z Y) (assocInv W Y Z) (braid W Y ⊗ₘ 𝟙 Z) (assoc Y W Z) (𝟙 Y ⊗ₘ braid W Z)).hom) ⊗≫
      (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ (assoc W Z X ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid Z X) ⊗ₘ 𝟙 Y) ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y) ◁ ((tensorLeftIso₁₁ X (breenFramedIsoMirrorR W Z Y)).hom) ⊗≫
      (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ (assoc W Z X ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid Z X) ⊗ₘ 𝟙 Y) ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y) ◁ ((tensorLeftComp₆ X (braid W Z ⊗ₘ 𝟙 Y) (assoc Z W Y) (𝟙 Z ⊗ₘ braid W Y) (assocInv Z Y W) (braid Z Y ⊗ₘ 𝟙 W) (assoc Y Z W)).inv) ⊗≫
      𝟙 (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ (assoc W Z X ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid Z X) ⊗ₘ 𝟙 Y) ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) ≫ (𝟙 X ⊗ₘ (braid Z Y ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y Z W)) := by
  calc _ = 𝟙 ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ ((𝟙 Y ⊗ₘ braid W Z) ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid W X)) ≫ (𝟙 Y ⊗ₘ assocInv Z X W) ≫ (𝟙 Y ⊗ₘ (braid Z X ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc X Z W) ≫ assocInv Y X (Z ⊗ W) ≫ (braid Y X ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc X Y (Z ⊗ W)) ⊗≫
        ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ ((𝟙 Y ⊗ₘ braid W Z) ⊗ₘ 𝟙 X)) ◁ ((strandRBlockOpenR X W Z Y).inv) ⊗≫
        ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc Y W Z ⊗ₘ 𝟙 X)) ◁ ((braidNat (𝟙 Y ⊗ₘ braid W Z) (𝟙 X)).hom) ⊗≫
        ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) ◁ ((braidNat (assoc Y W Z) (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z)))) ⊗≫
        ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X)) ◁ ((braidNat (braid W Y ⊗ₘ 𝟙 Z) (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ assoc Y W Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z)))) ⊗≫
        ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X)) ◁ ((braidNat (assocInv W Y Z) (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ (braid W Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z)))) ⊗≫
        ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X)) ◁ (((strandRBlockOpenR X Z Y W).hom ≫ (strandRBlockOpenR X Z Y W).inv) ▷ ((𝟙 X ⊗ₘ assocInv W Y Z) ≫ (𝟙 X ⊗ₘ (braid W Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z)))) ⊗≫
        ((assoc W Z Y ⊗ₘ 𝟙 X)) ◁ ((braidNat (𝟙 W ⊗ₘ braid Z Y) (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ assocInv W Y Z) ≫ (𝟙 X ⊗ₘ (braid W Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z)))) ⊗≫
        ((assoc W Z Y ⊗ₘ 𝟙 X)) ◁ ((strandRBlockOpenR X Y Z W).hom ▷ ((𝟙 X ⊗ₘ (𝟙 W ⊗ₘ braid Z Y)) ≫ (𝟙 X ⊗ₘ assocInv W Y Z) ≫ (𝟙 X ⊗ₘ (braid W Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z)))) ⊗≫
        ((assoc W Z Y ⊗ₘ 𝟙 X)) ◁ ((strandRBlockOpenR X Y Z W).inv ▷ ((𝟙 X ⊗ₘ (𝟙 W ⊗ₘ braid Z Y)) ≫ (𝟙 X ⊗ₘ assocInv W Y Z) ≫ (𝟙 X ⊗ₘ (braid W Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z)))) ⊗≫
        (braidNat (assoc W Z Y) (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ (𝟙 W ⊗ₘ braid Z Y)) ≫ (𝟙 X ⊗ₘ assocInv W Y Z) ≫ (𝟙 X ⊗ₘ (braid W Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z))) ⊗≫
        (strandRBlockOpenL X Y Z W).hom ▷ ((𝟙 X ⊗ₘ assoc W Z Y) ≫ (𝟙 X ⊗ₘ (𝟙 W ⊗ₘ braid Z Y)) ≫ (𝟙 X ⊗ₘ assocInv W Y Z) ≫ (𝟙 X ⊗ₘ (braid W Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z))) ⊗≫
        (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ (assoc W Z X ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid Z X) ⊗ₘ 𝟙 Y) ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y) ◁ ((tensorLeftComp₆ X (assoc W Z Y) (𝟙 W ⊗ₘ braid Z Y) (assocInv W Y Z) (braid W Y ⊗ₘ 𝟙 Z) (assoc Y W Z) (𝟙 Y ⊗ₘ braid W Z)).hom) ⊗≫
        (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ (assoc W Z X ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid Z X) ⊗ₘ 𝟙 Y) ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y) ◁ ((tensorLeftIso₁₁ X (breenFramedIsoMirrorR W Z Y)).hom) ⊗≫
        (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ (assoc W Z X ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid Z X) ⊗ₘ 𝟙 Y) ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y) ◁ ((tensorLeftComp₆ X (braid W Z ⊗ₘ 𝟙 Y) (assoc Z W Y) (𝟙 Z ⊗ₘ braid W Y) (assocInv Z Y W) (braid Z Y ⊗ₘ 𝟙 W) (assoc Y Z W)).inv) ⊗≫
        𝟙 (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ (assoc W Z X ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid Z X) ⊗ₘ 𝟙 Y) ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) ≫ (𝟙 X ⊗ₘ (braid Z Y ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y Z W)) := by bicategory
    _ = 𝟙 ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ ((𝟙 Y ⊗ₘ braid W Z) ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid W X)) ≫ (𝟙 Y ⊗ₘ assocInv Z X W) ≫ (𝟙 Y ⊗ₘ (braid Z X ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc X Z W) ≫ assocInv Y X (Z ⊗ W) ≫ (braid Y X ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc X Y (Z ⊗ W)) ⊗≫
          ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ ((𝟙 Y ⊗ₘ braid W Z) ⊗ₘ 𝟙 X)) ◁ ((strandRBlockOpenR X W Z Y).inv) ⊗≫
          ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc Y W Z ⊗ₘ 𝟙 X)) ◁ ((braidNat (𝟙 Y ⊗ₘ braid W Z) (𝟙 X)).hom) ⊗≫
          ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) ◁ ((braidNat (assoc Y W Z) (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z)))) ⊗≫
          ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X)) ◁ ((braidNat (braid W Y ⊗ₘ 𝟙 Z) (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ assoc Y W Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z)))) ⊗≫
          ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X)) ◁ ((braidNat (assocInv W Y Z) (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ (braid W Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z)))) ⊗≫
          ((assoc W Z Y ⊗ₘ 𝟙 X)) ◁ ((braidNat (𝟙 W ⊗ₘ braid Z Y) (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ assocInv W Y Z) ≫ (𝟙 X ⊗ₘ (braid W Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z)))) ⊗≫
          ((assoc W Z Y ⊗ₘ 𝟙 X)) ◁ (((strandRBlockOpenR X Y Z W).hom ≫ (strandRBlockOpenR X Y Z W).inv) ▷ ((𝟙 X ⊗ₘ (𝟙 W ⊗ₘ braid Z Y)) ≫ (𝟙 X ⊗ₘ assocInv W Y Z) ≫ (𝟙 X ⊗ₘ (braid W Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z)))) ⊗≫
          (braidNat (assoc W Z Y) (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ (𝟙 W ⊗ₘ braid Z Y)) ≫ (𝟙 X ⊗ₘ assocInv W Y Z) ≫ (𝟙 X ⊗ₘ (braid W Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z))) ⊗≫
          (strandRBlockOpenL X Y Z W).hom ▷ ((𝟙 X ⊗ₘ assoc W Z Y) ≫ (𝟙 X ⊗ₘ (𝟙 W ⊗ₘ braid Z Y)) ≫ (𝟙 X ⊗ₘ assocInv W Y Z) ≫ (𝟙 X ⊗ₘ (braid W Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z))) ⊗≫
          (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ (assoc W Z X ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid Z X) ⊗ₘ 𝟙 Y) ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y) ◁ ((tensorLeftComp₆ X (assoc W Z Y) (𝟙 W ⊗ₘ braid Z Y) (assocInv W Y Z) (braid W Y ⊗ₘ 𝟙 Z) (assoc Y W Z) (𝟙 Y ⊗ₘ braid W Z)).hom) ⊗≫
          (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ (assoc W Z X ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid Z X) ⊗ₘ 𝟙 Y) ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y) ◁ ((tensorLeftIso₁₁ X (breenFramedIsoMirrorR W Z Y)).hom) ⊗≫
          (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ (assoc W Z X ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid Z X) ⊗ₘ 𝟙 Y) ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y) ◁ ((tensorLeftComp₆ X (braid W Z ⊗ₘ 𝟙 Y) (assoc Z W Y) (𝟙 Z ⊗ₘ braid W Y) (assocInv Z Y W) (braid Z Y ⊗ₘ 𝟙 W) (assoc Y Z W)).inv) ⊗≫
          𝟙 (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ (assoc W Z X ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid Z X) ⊗ₘ 𝟙 Y) ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) ≫ (𝟙 X ⊗ₘ (braid Z Y ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y Z W)) := by
      conv_lhs => rw [Iso.hom_inv_id]
      bicategory
    _ = _ := by
      conv_lhs => rw [Iso.hom_inv_id]
      bicategory

end BraidedMonoidalBicategory
end Cattrace

