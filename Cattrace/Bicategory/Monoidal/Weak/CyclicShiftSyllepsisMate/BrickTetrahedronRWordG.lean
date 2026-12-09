import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTetrahedronRWordGRM2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTetrahedronRWordEnds
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickBraidNatRSix
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandRSlideL
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandRSlideR
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandRSlideAi
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandRSlideA

/-!
# BRK-Tᵐ on words, right strand — the g-side: `triangleSlideRSideFirst` is the route "θ, then X passes g"

Brick for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02; CS's fit of 2026-12-02 for the
right-strand twins: at the lower argument lists, beside the lower brick). The right-strand twin of LA's `BrickTetrahedronWordG` (md5 b3304c55): `triangleSlideRRouteFirst X Y Z W` (the Yang–Baxter cell of the triangle, then the six slide cells of the right strand) and
`triangleSlideRSideFirst_eq_route`.
Every declaration is the letterwise mirror (hand BB's generic mirror `gm.py`, run from `BB3/s3/`: objects reversed, `assoc ↔ assocInv`, `assocNat ↔ assocInvNat`, `hexR ↔ hexS` with their variations, `pentagonator ↔ pentRev`, `pentVar₁/₂ X Y Z W ↦ pentVar₁/₂Mirror W Z Y X`, `tensorIdLeft ↔ tensorIdRight`, `tensorLeftIso… X e ↔ tensorRightIso… eᵐ X`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `braidNat f g ↦ braidNat gᵐ fᵐ`, `braidInterchange X Y Z W ↦ (braidInterchange W Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`)
of the lower declaration of the same place, statement and proof, at the same argument list (`triangleSlide… ↦ triangleSlideR…`, `braidNat_triangle… ↦ braidNatR_triangle…`; the slide cells and openings are those of BrickStrandRSlideCells).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letterwise mirror of `triangleSlideRouteFirst` (BrickTetrahedronWordG), at the same arguments. -/
def triangleSlideRRouteFirst (X Y Z W : B) :
    triangleSlideRWordSrc X Y Z W ≅ triangleSlideRWordTgt X Y Z W :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirrorR W Z Y) X) (assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid W X)) ≫ (𝟙 Y ⊗ₘ assocInv Z X W) ≫ (𝟙 Y ⊗ₘ (braid Z X ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc X Z W) ≫ assocInv Y X (Z ⊗ W) ≫ (braid Y X ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc X Y (Z ⊗ W)) ≪⊗≫
    whiskerLeftIso (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid W Y) ⊗ₘ 𝟙 X) ≫ (assocInv Z Y W ⊗ₘ 𝟙 X) ≫ ((braid Z Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 X)) (strandRSlideAssoc X W Z Y) ≪⊗≫
    whiskerLeftIso (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid W Y) ⊗ₘ 𝟙 X) ≫ (assocInv Z Y W ⊗ₘ 𝟙 X)) (whiskerRightIso (strandRSlideWhiskerRight X W Y Z) ((𝟙 X ⊗ₘ assoc Y Z W))) ≪⊗≫
    whiskerLeftIso (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid W Y) ⊗ₘ 𝟙 X)) (whiskerRightIso (strandRSlideAssocInv X W Y Z) ((𝟙 X ⊗ₘ (braid Z Y ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ≪⊗≫
    whiskerLeftIso (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X)) (whiskerRightIso (strandRSlideWhiskerLeft X Y W Z) ((𝟙 X ⊗ₘ assocInv Z Y W) ≫ (𝟙 X ⊗ₘ (braid Z Y ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ≪⊗≫
    whiskerLeftIso (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) (whiskerRightIso (strandRSlideAssoc X Y W Z) ((𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) ≫ (𝟙 X ⊗ₘ (braid Z Y ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ≪⊗≫
    whiskerRightIso (strandRSlideWhiskerRight X Y Z W) ((𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) ≫ (𝟙 X ⊗ₘ (braid Z Y ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `triangleSlideSideFirst_eq_route` (BrickTetrahedronWordG), at the same arguments. -/
theorem triangleSlideRSideFirst_eq_route (X Y Z W : B) :
    triangleSlideRSideFirst X Y Z W = triangleSlideRRouteFirst X Y Z W := by
  have hflip : tensorRightIso₆₆ (breenFramedIsoMirrorR W Z Y) X = tensorRightComp₆ (assoc W Z Y) (𝟙 W ⊗ₘ braid Z Y) (assocInv W Y Z) (braid W Y ⊗ₘ 𝟙 Z) (assoc Y W Z) (𝟙 Y ⊗ₘ braid W Z) X ≪≫ tensorRightIso₁₁ (breenFramedIsoMirrorR W Z Y) X ≪≫ (tensorRightComp₆ (braid W Z ⊗ₘ 𝟙 Y) (assoc Z W Y) (𝟙 Z ⊗ₘ braid W Y) (assocInv Z Y W) (braid Z Y ⊗ₘ 𝟙 W) (assoc Y Z W) X).symm := rfl
  unfold triangleSlideRSideFirst triangleSlideRRouteFirst
  rw [triangleSlideROpenSrc_eq, triangleSlideROpenTgt_eq, ← braidNatR_triangle_eq_Open', braidNat_comp_id₆, hflip, strandRSlideAssoc_eq X W Z Y, strandRSlideWhiskerRight_eq X W Y Z, strandRSlideAssocInv_eq X W Y Z, strandRSlideWhiskerLeft_eq X Y W Z, strandRSlideAssoc_eq X Y W Z, strandRSlideWhiskerRight_eq X Y Z W]
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  calc _ = 𝟙 ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ ((𝟙 Y ⊗ₘ braid W Z) ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid W X)) ≫ (𝟙 Y ⊗ₘ assocInv Z X W) ≫ (𝟙 Y ⊗ₘ (braid Z X ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc X Z W) ≫ assocInv Y X (Z ⊗ W) ≫ (braid Y X ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc X Y (Z ⊗ W)) ⊗≫
        ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ ((𝟙 Y ⊗ₘ braid W Z) ⊗ₘ 𝟙 X)) ◁ ((strandRBlockOpenR X W Z Y).inv) ⊗≫
        (tensorRightComp₆ (assoc W Z Y) (𝟙 W ⊗ₘ braid Z Y) (assocInv W Y Z) (braid W Y ⊗ₘ 𝟙 Z) (assoc Y W Z) (𝟙 Y ⊗ₘ braid W Z) X).hom ▷ (braid (Y ⊗ (Z ⊗ W)) X) ⊗≫
        (tensorRightIso₁₁ (breenFramedIsoMirrorR W Z Y) X).hom ▷ (braid (Y ⊗ (Z ⊗ W)) X) ⊗≫
        (tensorRightComp₆ (braid W Z ⊗ₘ 𝟙 Y) (assoc Z W Y) (𝟙 Z ⊗ₘ braid W Y) (assocInv Z Y W) (braid Z Y ⊗ₘ 𝟙 W) (assoc Y Z W) X).inv ▷ (braid (Y ⊗ (Z ⊗ W)) X) ⊗≫
        (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid W Y) ⊗ₘ 𝟙 X) ≫ (assocInv Z Y W ⊗ₘ 𝟙 X) ≫ ((braid Z Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 X)) ◁ ((braidNat (assoc Y Z W) (𝟙 X)).hom) ⊗≫
        (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid W Y) ⊗ₘ 𝟙 X) ≫ (assocInv Z Y W ⊗ₘ 𝟙 X)) ◁ ((braidNat (braid Z Y ⊗ₘ 𝟙 W) (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ assoc Y Z W))) ⊗≫
        (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid W Y) ⊗ₘ 𝟙 X)) ◁ ((braidNat (assocInv Z Y W) (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ (braid Z Y ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ⊗≫
        (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X)) ◁ ((braidNat (𝟙 Z ⊗ₘ braid W Y) (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ assocInv Z Y W) ≫ (𝟙 X ⊗ₘ (braid Z Y ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ⊗≫
        (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ◁ ((braidNat (assoc Z W Y) (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) ≫ (𝟙 X ⊗ₘ (braid Z Y ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ⊗≫
        (braidNat (braid W Z ⊗ₘ 𝟙 Y) (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) ≫ (𝟙 X ⊗ₘ (braid Z Y ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ⊗≫
        (braid ((W ⊗ Z) ⊗ Y) X) ◁ ((tensorLeftComp₆ X (braid W Z ⊗ₘ 𝟙 Y) (assoc Z W Y) (𝟙 Z ⊗ₘ braid W Y) (assocInv Z Y W) (braid Z Y ⊗ₘ 𝟙 W) (assoc Y Z W)).hom) ⊗≫
        (strandRBlockOpenL X Y Z W).hom ▷ ((𝟙 X ⊗ₘ ((braid W Z ⊗ₘ 𝟙 Y) ≫ assoc Z W Y ≫ (𝟙 Z ⊗ₘ braid W Y) ≫ assocInv Z Y W ≫ (braid Z Y ⊗ₘ 𝟙 W) ≫ assoc Y Z W))) ⊗≫
        (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ (assoc W Z X ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid Z X) ⊗ₘ 𝟙 Y) ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y) ◁ ((tensorLeftComp₆ X (braid W Z ⊗ₘ 𝟙 Y) (assoc Z W Y) (𝟙 Z ⊗ₘ braid W Y) (assocInv Z Y W) (braid Z Y ⊗ₘ 𝟙 W) (assoc Y Z W)).inv) ⊗≫
        𝟙 (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ (assoc W Z X ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid Z X) ⊗ₘ 𝟙 Y) ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) ≫ (𝟙 X ⊗ₘ (braid Z Y ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y Z W)) := by bicategory
    _ = 𝟙 ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ ((𝟙 Y ⊗ₘ braid W Z) ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid W X)) ≫ (𝟙 Y ⊗ₘ assocInv Z X W) ≫ (𝟙 Y ⊗ₘ (braid Z X ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc X Z W) ≫ assocInv Y X (Z ⊗ W) ≫ (braid Y X ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc X Y (Z ⊗ W)) ⊗≫
          (tensorRightComp₆ (assoc W Z Y) (𝟙 W ⊗ₘ braid Z Y) (assocInv W Y Z) (braid W Y ⊗ₘ 𝟙 Z) (assoc Y W Z) (𝟙 Y ⊗ₘ braid W Z) X).hom ▷ (assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid W X)) ≫ (𝟙 Y ⊗ₘ assocInv Z X W) ≫ (𝟙 Y ⊗ₘ (braid Z X ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc X Z W) ≫ assocInv Y X (Z ⊗ W) ≫ (braid Y X ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc X Y (Z ⊗ W)) ⊗≫
          (tensorRightIso₁₁ (breenFramedIsoMirrorR W Z Y) X).hom ▷ (assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid W X)) ≫ (𝟙 Y ⊗ₘ assocInv Z X W) ≫ (𝟙 Y ⊗ₘ (braid Z X ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc X Z W) ≫ assocInv Y X (Z ⊗ W) ≫ (braid Y X ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc X Y (Z ⊗ W)) ⊗≫
          (tensorRightComp₆ (braid W Z ⊗ₘ 𝟙 Y) (assoc Z W Y) (𝟙 Z ⊗ₘ braid W Y) (assocInv Z Y W) (braid Z Y ⊗ₘ 𝟙 W) (assoc Y Z W) X).inv ▷ (assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid W X)) ≫ (𝟙 Y ⊗ₘ assocInv Z X W) ≫ (𝟙 Y ⊗ₘ (braid Z X ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc X Z W) ≫ assocInv Y X (Z ⊗ W) ≫ (braid Y X ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc X Y (Z ⊗ W)) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid W Y) ⊗ₘ 𝟙 X) ≫ (assocInv Z Y W ⊗ₘ 𝟙 X) ≫ ((braid Z Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 X) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ◁ ((strandRBlockOpenR X W Z Y).inv) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid W Y) ⊗ₘ 𝟙 X) ≫ (assocInv Z Y W ⊗ₘ 𝟙 X) ≫ ((braid Z Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 X)) ◁ ((braidNat (assoc Y Z W) (𝟙 X)).hom) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid W Y) ⊗ₘ 𝟙 X) ≫ (assocInv Z Y W ⊗ₘ 𝟙 X)) ◁ ((braidNat (braid Z Y ⊗ₘ 𝟙 W) (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ assoc Y Z W))) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid W Y) ⊗ₘ 𝟙 X)) ◁ ((braidNat (assocInv Z Y W) (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ (braid Z Y ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X)) ◁ ((braidNat (𝟙 Z ⊗ₘ braid W Y) (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ assocInv Z Y W) ≫ (𝟙 X ⊗ₘ (braid Z Y ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ◁ ((braidNat (assoc Z W Y) (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) ≫ (𝟙 X ⊗ₘ (braid Z Y ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ⊗≫
          (braidNat (braid W Z ⊗ₘ 𝟙 Y) (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) ≫ (𝟙 X ⊗ₘ (braid Z Y ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ⊗≫
          (strandRBlockOpenL X Y Z W).hom ▷ ((𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) ≫ (𝟙 X ⊗ₘ (braid Z Y ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ⊗≫
          𝟙 (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ (assoc W Z X ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid Z X) ⊗ₘ 𝟙 Y) ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) ≫ (𝟙 X ⊗ₘ (braid Z Y ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y Z W)) := (triangleSlideRSideFirstFlat_moves₁ X Y Z W)
    _ = 𝟙 ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ ((𝟙 Y ⊗ₘ braid W Z) ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid W X)) ≫ (𝟙 Y ⊗ₘ assocInv Z X W) ≫ (𝟙 Y ⊗ₘ (braid Z X ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc X Z W) ≫ assocInv Y X (Z ⊗ W) ≫ (braid Y X ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc X Y (Z ⊗ W)) ⊗≫
          (tensorRightComp₆ (assoc W Z Y) (𝟙 W ⊗ₘ braid Z Y) (assocInv W Y Z) (braid W Y ⊗ₘ 𝟙 Z) (assoc Y W Z) (𝟙 Y ⊗ₘ braid W Z) X).hom ▷ (assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid W X)) ≫ (𝟙 Y ⊗ₘ assocInv Z X W) ≫ (𝟙 Y ⊗ₘ (braid Z X ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc X Z W) ≫ assocInv Y X (Z ⊗ W) ≫ (braid Y X ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc X Y (Z ⊗ W)) ⊗≫
          (tensorRightIso₁₁ (breenFramedIsoMirrorR W Z Y) X).hom ▷ (assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid W X)) ≫ (𝟙 Y ⊗ₘ assocInv Z X W) ≫ (𝟙 Y ⊗ₘ (braid Z X ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc X Z W) ≫ assocInv Y X (Z ⊗ W) ≫ (braid Y X ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc X Y (Z ⊗ W)) ⊗≫
          (tensorRightComp₆ (braid W Z ⊗ₘ 𝟙 Y) (assoc Z W Y) (𝟙 Z ⊗ₘ braid W Y) (assocInv Z Y W) (braid Z Y ⊗ₘ 𝟙 W) (assoc Y Z W) X).inv ▷ (assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid W X)) ≫ (𝟙 Y ⊗ₘ assocInv Z X W) ≫ (𝟙 Y ⊗ₘ (braid Z X ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc X Z W) ≫ assocInv Y X (Z ⊗ W) ≫ (braid Y X ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc X Y (Z ⊗ W)) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid W Y) ⊗ₘ 𝟙 X) ≫ (assocInv Z Y W ⊗ₘ 𝟙 X) ≫ ((braid Z Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 X) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ◁ ((strandRBlockOpenR X W Z Y).inv) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid W Y) ⊗ₘ 𝟙 X) ≫ (assocInv Z Y W ⊗ₘ 𝟙 X) ≫ ((braid Z Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 X)) ◁ ((braidNat (assoc Y Z W) (𝟙 X)).hom) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid W Y) ⊗ₘ 𝟙 X) ≫ (assocInv Z Y W ⊗ₘ 𝟙 X) ≫ ((braid Z Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 X)) ◁ ((strandRBlockOpenL X W Z Y).hom ▷ ((𝟙 X ⊗ₘ assoc Y Z W))) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid W Y) ⊗ₘ 𝟙 X) ≫ (assocInv Z Y W ⊗ₘ 𝟙 X) ≫ ((braid Z Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 X)) ◁ ((strandRBlockOpenL X W Z Y).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W))) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid W Y) ⊗ₘ 𝟙 X) ≫ (assocInv Z Y W ⊗ₘ 𝟙 X)) ◁ ((braidNat (braid Z Y ⊗ₘ 𝟙 W) (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ assoc Y Z W))) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid W Y) ⊗ₘ 𝟙 X) ≫ (assocInv Z Y W ⊗ₘ 𝟙 X)) ◁ ((strandRBlockOpenL X W Y Z).hom ▷ ((𝟙 X ⊗ₘ (braid Z Y ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid W Y) ⊗ₘ 𝟙 X) ≫ (assocInv Z Y W ⊗ₘ 𝟙 X)) ◁ ((strandRBlockOpenL X W Y Z).inv ▷ ((𝟙 X ⊗ₘ (braid Z Y ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid W Y) ⊗ₘ 𝟙 X)) ◁ ((braidNat (assocInv Z Y W) (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ (braid Z Y ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid W Y) ⊗ₘ 𝟙 X)) ◁ ((strandRBlockOpenR X W Y Z).hom ▷ ((𝟙 X ⊗ₘ assocInv Z Y W) ≫ (𝟙 X ⊗ₘ (braid Z Y ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid W Y) ⊗ₘ 𝟙 X)) ◁ ((strandRBlockOpenR X W Y Z).inv ▷ ((𝟙 X ⊗ₘ assocInv Z Y W) ≫ (𝟙 X ⊗ₘ (braid Z Y ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X)) ◁ ((braidNat (𝟙 Z ⊗ₘ braid W Y) (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ assocInv Z Y W) ≫ (𝟙 X ⊗ₘ (braid Z Y ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X)) ◁ ((strandRBlockOpenR X Y W Z).hom ▷ ((𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) ≫ (𝟙 X ⊗ₘ (braid Z Y ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X)) ◁ ((strandRBlockOpenR X Y W Z).inv ▷ ((𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) ≫ (𝟙 X ⊗ₘ (braid Z Y ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ◁ ((braidNat (assoc Z W Y) (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) ≫ (𝟙 X ⊗ₘ (braid Z Y ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ◁ ((strandRBlockOpenL X Y W Z).hom ▷ ((𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) ≫ (𝟙 X ⊗ₘ (braid Z Y ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ◁ ((strandRBlockOpenL X Y W Z).inv ▷ ((𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) ≫ (𝟙 X ⊗ₘ (braid Z Y ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ⊗≫
          (braidNat (braid W Z ⊗ₘ 𝟙 Y) (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) ≫ (𝟙 X ⊗ₘ (braid Z Y ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ⊗≫
          (strandRBlockOpenL X Y Z W).hom ▷ ((𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) ≫ (𝟙 X ⊗ₘ (braid Z Y ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ⊗≫
          𝟙 (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ (assoc W Z X ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid Z X) ⊗ₘ 𝟙 Y) ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) ≫ (𝟙 X ⊗ₘ (braid Z Y ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y Z W)) := ((triangleSlideRRouteFirstFlat_moves₁ X Y Z W).trans ((triangleSlideRRouteFirstFlat_moves₂ X Y Z W))).symm
    _ = _ := by bicategory

end BraidedMonoidalBicategory
end Cattrace

