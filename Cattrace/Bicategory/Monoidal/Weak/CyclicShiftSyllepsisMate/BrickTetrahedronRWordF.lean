import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTetrahedronRWordFRM2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTetrahedronRWordEnds
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickBraidNatRSix
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandRSlideL
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandRSlideR
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandRSlideAi
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandRSlideA

/-!
# BRK-Tᵐ on words, right strand — the f-side: `triangleSlideRSideLast` is the route "X passes f, then θ"

Brick for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02; CS's fit of 2026-12-02 for the
right-strand twins: at the lower argument lists, beside the lower brick). The right-strand twin of LA's `BrickTetrahedronWordF` (md5 b1b1fe09): `triangleSlideRRouteLast X Y Z W` (the six slide cells of the right strand, then the Yang–Baxter cell of the triangle) and
`triangleSlideRSideLast_eq_route`.
Every declaration is the letterwise mirror (hand BB's generic mirror `gm.py`, run from `BB3/s3/`: objects reversed, `assoc ↔ assocInv`, `assocNat ↔ assocInvNat`, `hexR ↔ hexS` with their variations, `pentagonator ↔ pentRev`, `pentVar₁/₂ X Y Z W ↦ pentVar₁/₂Mirror W Z Y X`, `tensorIdLeft ↔ tensorIdRight`, `tensorLeftIso… X e ↔ tensorRightIso… eᵐ X`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `braidNat f g ↦ braidNat gᵐ fᵐ`, `braidInterchange X Y Z W ↦ (braidInterchange W Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`)
of the lower declaration of the same place, statement and proof, at the same argument list (`triangleSlide… ↦ triangleSlideR…`, `braidNat_triangle… ↦ braidNatR_triangle…`; the slide cells and openings are those of BrickStrandRSlideCells).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letterwise mirror of `triangleSlideRouteLast` (BrickTetrahedronWordF), at the same arguments. -/
def triangleSlideRRouteLast (X Y Z W : B) :
    triangleSlideRWordSrc X Y Z W ≅ triangleSlideRWordTgt X Y Z W :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc Y W Z ⊗ₘ 𝟙 X)) (strandRSlideWhiskerLeft X Z W Y) ≪⊗≫
    whiskerLeftIso ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) (whiskerRightIso (strandRSlideAssoc X Z W Y) ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z)))) ≪⊗≫
    whiskerLeftIso ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X)) (whiskerRightIso (strandRSlideWhiskerRight X Z Y W) ((𝟙 X ⊗ₘ assoc Y W Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z)))) ≪⊗≫
    whiskerLeftIso ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X)) (whiskerRightIso (strandRSlideAssocInv X Z Y W) ((𝟙 X ⊗ₘ (braid W Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z)))) ≪⊗≫
    whiskerLeftIso ((assoc W Z Y ⊗ₘ 𝟙 X)) (whiskerRightIso (strandRSlideWhiskerLeft X Y Z W) ((𝟙 X ⊗ₘ assocInv W Y Z) ≫ (𝟙 X ⊗ₘ (braid W Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z)))) ≪⊗≫
    whiskerRightIso (strandRSlideAssoc X Y Z W) ((𝟙 X ⊗ₘ (𝟙 W ⊗ₘ braid Z Y)) ≫ (𝟙 X ⊗ₘ assocInv W Y Z) ≫ (𝟙 X ⊗ₘ (braid W Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z))) ≪⊗≫
    whiskerLeftIso (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ (assoc W Z X ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid Z X) ⊗ₘ 𝟙 Y) ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y) (tensorLeftIso₆₆ X (breenFramedIsoMirrorR W Z Y)) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `triangleSlideSideLast_eq_route` (BrickTetrahedronWordF), at the same arguments. -/
theorem triangleSlideRSideLast_eq_route (X Y Z W : B) :
    triangleSlideRSideLast X Y Z W = triangleSlideRRouteLast X Y Z W := by
  have hflip : tensorLeftIso₆₆ X (breenFramedIsoMirrorR W Z Y) = tensorLeftComp₆ X (assoc W Z Y) (𝟙 W ⊗ₘ braid Z Y) (assocInv W Y Z) (braid W Y ⊗ₘ 𝟙 Z) (assoc Y W Z) (𝟙 Y ⊗ₘ braid W Z) ≪≫ tensorLeftIso₁₁ X (breenFramedIsoMirrorR W Z Y) ≪≫ (tensorLeftComp₆ X (braid W Z ⊗ₘ 𝟙 Y) (assoc Z W Y) (𝟙 Z ⊗ₘ braid W Y) (assocInv Z Y W) (braid Z Y ⊗ₘ 𝟙 W) (assoc Y Z W)).symm := rfl
  unfold triangleSlideRSideLast triangleSlideRRouteLast
  rw [triangleSlideROpenSrc_eq, triangleSlideROpenTgt_eq, ← braidNatR_triangle_eq_Open, braidNat_comp_id₆, hflip, strandRSlideWhiskerLeft_eq X Z W Y, strandRSlideAssoc_eq X Z W Y, strandRSlideWhiskerRight_eq X Z Y W, strandRSlideAssocInv_eq X Z Y W, strandRSlideWhiskerLeft_eq X Y Z W, strandRSlideAssoc_eq X Y Z W]
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  calc _ = 𝟙 ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ ((𝟙 Y ⊗ₘ braid W Z) ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid W X)) ≫ (𝟙 Y ⊗ₘ assocInv Z X W) ≫ (𝟙 Y ⊗ₘ (braid Z X ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc X Z W) ≫ assocInv Y X (Z ⊗ W) ≫ (braid Y X ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc X Y (Z ⊗ W)) ⊗≫
        ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ ((𝟙 Y ⊗ₘ braid W Z) ⊗ₘ 𝟙 X)) ◁ ((strandRBlockOpenR X W Z Y).inv) ⊗≫
        (tensorRightComp₆ (assoc W Z Y) (𝟙 W ⊗ₘ braid Z Y) (assocInv W Y Z) (braid W Y ⊗ₘ 𝟙 Z) (assoc Y W Z) (𝟙 Y ⊗ₘ braid W Z) X).hom ▷ (braid (Y ⊗ (Z ⊗ W)) X) ⊗≫
        (tensorRightComp₆ (assoc W Z Y) (𝟙 W ⊗ₘ braid Z Y) (assocInv W Y Z) (braid W Y ⊗ₘ 𝟙 Z) (assoc Y W Z) (𝟙 Y ⊗ₘ braid W Z) X).inv ▷ (braid (Y ⊗ (Z ⊗ W)) X) ⊗≫
        ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc Y W Z ⊗ₘ 𝟙 X)) ◁ ((braidNat (𝟙 Y ⊗ₘ braid W Z) (𝟙 X)).hom) ⊗≫
        ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) ◁ ((braidNat (assoc Y W Z) (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z)))) ⊗≫
        ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X)) ◁ ((braidNat (braid W Y ⊗ₘ 𝟙 Z) (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ assoc Y W Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z)))) ⊗≫
        ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X)) ◁ ((braidNat (assocInv W Y Z) (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ (braid W Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z)))) ⊗≫
        ((assoc W Z Y ⊗ₘ 𝟙 X)) ◁ ((braidNat (𝟙 W ⊗ₘ braid Z Y) (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ assocInv W Y Z) ≫ (𝟙 X ⊗ₘ (braid W Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z)))) ⊗≫
        (braidNat (assoc W Z Y) (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ (𝟙 W ⊗ₘ braid Z Y)) ≫ (𝟙 X ⊗ₘ assocInv W Y Z) ≫ (𝟙 X ⊗ₘ (braid W Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z))) ⊗≫
        (braid ((W ⊗ Z) ⊗ Y) X) ◁ ((tensorLeftComp₆ X (assoc W Z Y) (𝟙 W ⊗ₘ braid Z Y) (assocInv W Y Z) (braid W Y ⊗ₘ 𝟙 Z) (assoc Y W Z) (𝟙 Y ⊗ₘ braid W Z)).hom) ⊗≫
        (braid ((W ⊗ Z) ⊗ Y) X) ◁ ((tensorLeftIso₁₁ X (breenFramedIsoMirrorR W Z Y)).hom) ⊗≫
        (strandRBlockOpenL X Y Z W).hom ▷ ((𝟙 X ⊗ₘ ((braid W Z ⊗ₘ 𝟙 Y) ≫ assoc Z W Y ≫ (𝟙 Z ⊗ₘ braid W Y) ≫ assocInv Z Y W ≫ (braid Z Y ⊗ₘ 𝟙 W) ≫ assoc Y Z W))) ⊗≫
        (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ (assoc W Z X ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid Z X) ⊗ₘ 𝟙 Y) ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y) ◁ ((tensorLeftComp₆ X (braid W Z ⊗ₘ 𝟙 Y) (assoc Z W Y) (𝟙 Z ⊗ₘ braid W Y) (assocInv Z Y W) (braid Z Y ⊗ₘ 𝟙 W) (assoc Y Z W)).inv) ⊗≫
        𝟙 (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ (assoc W Z X ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid Z X) ⊗ₘ 𝟙 Y) ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) ≫ (𝟙 X ⊗ₘ (braid Z Y ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y Z W)) := by bicategory
    _ = 𝟙 ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ ((𝟙 Y ⊗ₘ braid W Z) ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid W X)) ≫ (𝟙 Y ⊗ₘ assocInv Z X W) ≫ (𝟙 Y ⊗ₘ (braid Z X ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc X Z W) ≫ assocInv Y X (Z ⊗ W) ≫ (braid Y X ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc X Y (Z ⊗ W)) ⊗≫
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
          𝟙 (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ (assoc W Z X ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid Z X) ⊗ₘ 𝟙 Y) ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) ≫ (𝟙 X ⊗ₘ (braid Z Y ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y Z W)) := (triangleSlideRSideLastFlat_moves₁ X Y Z W)
    _ = 𝟙 ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ ((𝟙 Y ⊗ₘ braid W Z) ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid W X)) ≫ (𝟙 Y ⊗ₘ assocInv Z X W) ≫ (𝟙 Y ⊗ₘ (braid Z X ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc X Z W) ≫ assocInv Y X (Z ⊗ W) ≫ (braid Y X ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc X Y (Z ⊗ W)) ⊗≫
          ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ ((𝟙 Y ⊗ₘ braid W Z) ⊗ₘ 𝟙 X)) ◁ ((strandRBlockOpenR X W Z Y).inv) ⊗≫
          ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc Y W Z ⊗ₘ 𝟙 X)) ◁ ((braidNat (𝟙 Y ⊗ₘ braid W Z) (𝟙 X)).hom) ⊗≫
          ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc Y W Z ⊗ₘ 𝟙 X)) ◁ ((strandRBlockOpenR X Z W Y).hom ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z)))) ⊗≫
          ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc Y W Z ⊗ₘ 𝟙 X)) ◁ ((strandRBlockOpenR X Z W Y).inv ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z)))) ⊗≫
          ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) ◁ ((braidNat (assoc Y W Z) (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z)))) ⊗≫
          ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) ◁ ((strandRBlockOpenL X Z W Y).hom ▷ ((𝟙 X ⊗ₘ assoc Y W Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z)))) ⊗≫
          ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) ◁ ((strandRBlockOpenL X Z W Y).inv ▷ ((𝟙 X ⊗ₘ assoc Y W Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z)))) ⊗≫
          ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X)) ◁ ((braidNat (braid W Y ⊗ₘ 𝟙 Z) (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ assoc Y W Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z)))) ⊗≫
          ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X)) ◁ ((strandRBlockOpenL X Z Y W).hom ▷ ((𝟙 X ⊗ₘ (braid W Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z)))) ⊗≫
          ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X)) ◁ ((strandRBlockOpenL X Z Y W).inv ▷ ((𝟙 X ⊗ₘ (braid W Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid W Z)))) ⊗≫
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
          𝟙 (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ (assoc W Z X ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid Z X) ⊗ₘ 𝟙 Y) ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) ≫ (𝟙 X ⊗ₘ (braid Z Y ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y Z W)) := ((triangleSlideRRouteLastFlat_moves₁ X Y Z W).trans ((triangleSlideRRouteLastFlat_moves₂ X Y Z W))).symm
    _ = _ := by bicategory

end BraidedMonoidalBicategory
end Cattrace

