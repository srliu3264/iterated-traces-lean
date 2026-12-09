import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTetrahedronROpen
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickYangBaxterTransportR

/-!
# BRK-Tᵐ, right strand — (T-nat) between the fully opened words

Brick for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02; CS's fit of 2026-12-02: the twin at the
lower argument lists, beside the lower brick). The right-strand twin of `BrickTetrahedronWord` (md5 2fc4b82f): the pseudonaturality of the braiding in its FIRST
slot at the Yang–Baxter cell `θ = breenFramedIsoMirrorR W Z Y` (a right strand `X` passing the triangle of crossings). Every declaration is the letterwise mirror (BB's `cs/s3/gm.py`: objects reversed, `assoc ↔ assocInv`, `hexR ↔ hexS` and their variations `hexSVarFirst/Last ↔ hexRVarFirst/Last`, `hexRVar₁ ↔ hexSVar₁`, `braidNat f g ↦ braidNat gᵐ fᵐ`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`)
of the lower declaration of the same place, statement and proof, at the same argument list (`triangleSlide… ↦ triangleSlideR…`,
`braidNat_triangle… ↦ braidNatR_triangle…`, `braidNat_natural φ ψ ↦ braidNat_natural ψᵐ φᵐ`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letterwise mirror of `triangleSlideWordSrc` (BrickTetrahedronWord), at the same arguments. -/
abbrev triangleSlideRWordSrc (X Y Z W : B) :
    ((W ⊗ Z) ⊗ Y) ⊗ X ⟶ X ⊗ (Y ⊗ (Z ⊗ W)) :=
  (assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ ((𝟙 Y ⊗ₘ braid W Z) ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid W X)) ≫ (𝟙 Y ⊗ₘ assocInv Z X W) ≫ (𝟙 Y ⊗ₘ (braid Z X ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc X Z W) ≫ assocInv Y X (Z ⊗ W) ≫ (braid Y X ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc X Y (Z ⊗ W)

/-- The letterwise mirror of `triangleSlideWordTgt` (BrickTetrahedronWord), at the same arguments. -/
abbrev triangleSlideRWordTgt (X Y Z W : B) :
    ((W ⊗ Z) ⊗ Y) ⊗ X ⟶ X ⊗ (Y ⊗ (Z ⊗ W)) :=
  assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ (assoc W Z X ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid Z X) ⊗ₘ 𝟙 Y) ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) ≫ (𝟙 X ⊗ₘ (braid Z Y ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y Z W)

/-- The letterwise mirror of `triangleSlideOpenSrc` (BrickTetrahedronWord), at the same arguments. -/
def triangleSlideROpenSrc (X Y Z W : B) :
    ((assoc W Z Y ≫ (𝟙 W ⊗ₘ braid Z Y) ≫ assocInv W Y Z ≫ (braid W Y ⊗ₘ 𝟙 Z) ≫ assoc Y W Z ≫ (𝟙 Y ⊗ₘ braid W Z)) ⊗ₘ 𝟙 X) ≫ braid (Y ⊗ (Z ⊗ W)) X ≅
      triangleSlideRWordSrc X Y Z W :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (tensorRightComp₆ (assoc W Z Y) (𝟙 W ⊗ₘ braid Z Y) (assocInv W Y Z) (braid W Y ⊗ₘ 𝟙 Z) (assoc Y W Z) (𝟙 Y ⊗ₘ braid W Z) X).symm (braid (Y ⊗ (Z ⊗ W)) X) ≪⊗≫
    whiskerLeftIso ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ ((𝟙 Y ⊗ₘ braid W Z) ⊗ₘ 𝟙 X)) (hexSVar₁ Y (Z ⊗ W) X) ≪⊗≫
    whiskerLeftIso ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ ((𝟙 Y ⊗ₘ braid W Z) ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X) (whiskerRightIso (hexSVar₁TensorLeft X W Z Y) (assocInv Y X (Z ⊗ W) ≫ (braid Y X ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc X Y (Z ⊗ W))) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `triangleSlideOpenTgt` (BrickTetrahedronWord), at the same arguments. -/
def triangleSlideROpenTgt (X Y Z W : B) :
    braid ((W ⊗ Z) ⊗ Y) X ≫ (𝟙 X ⊗ₘ ((braid W Z ⊗ₘ 𝟙 Y) ≫ assoc Z W Y ≫ (𝟙 Z ⊗ₘ braid W Y) ≫ assocInv Z Y W ≫ (braid Z Y ⊗ₘ 𝟙 W) ≫ assoc Y Z W)) ≅
      triangleSlideRWordTgt X Y Z W :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (hexSVar₁ (W ⊗ Z) Y X) (𝟙 X ⊗ₘ ((braid W Z ⊗ₘ 𝟙 Y) ≫ assoc Z W Y ≫ (𝟙 Z ⊗ₘ braid W Y) ≫ assocInv Z Y W ≫ (braid Z Y ⊗ₘ 𝟙 W) ≫ assoc Y Z W)) ≪⊗≫
    whiskerLeftIso (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y) (whiskerRightIso (hexSVar₁TensorRight Y X Z W) (assoc X (W ⊗ Z) Y ≫ (𝟙 X ⊗ₘ ((braid W Z ⊗ₘ 𝟙 Y) ≫ assoc Z W Y ≫ (𝟙 Z ⊗ₘ braid W Y) ≫ assocInv Z Y W ≫ (braid Z Y ⊗ₘ 𝟙 W) ≫ assoc Y Z W)))) ≪⊗≫
    whiskerLeftIso (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ (assoc W Z X ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid Z X) ⊗ₘ 𝟙 Y) ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y) (tensorLeftComp₆ X (braid W Z ⊗ₘ 𝟙 Y) (assoc Z W Y) (𝟙 Z ⊗ₘ braid W Y) (assocInv Z Y W) (braid Z Y ⊗ₘ 𝟙 W) (assoc Y Z W)).symm ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `triangleSlideSideFirst` (BrickTetrahedronWord), at the same arguments. -/
def triangleSlideRSideFirst (X Y Z W : B) :
    triangleSlideRWordSrc X Y Z W ≅ triangleSlideRWordTgt X Y Z W :=
  (triangleSlideROpenSrc X Y Z W).symm ≪≫ whiskerRightIso (tensorRightIso₁₁ (breenFramedIsoMirrorR W Z Y) X) (braid (Y ⊗ (Z ⊗ W)) X) ≪≫ triangleSlideROpen' X Y Z W ≪≫ triangleSlideROpenTgt X Y Z W

/-- The letterwise mirror of `triangleSlideSideLast` (BrickTetrahedronWord), at the same arguments. -/
def triangleSlideRSideLast (X Y Z W : B) :
    triangleSlideRWordSrc X Y Z W ≅ triangleSlideRWordTgt X Y Z W :=
  (triangleSlideROpenSrc X Y Z W).symm ≪≫ triangleSlideROpen X Y Z W ≪≫ whiskerLeftIso (braid ((W ⊗ Z) ⊗ Y) X) (tensorLeftIso₁₁ X (breenFramedIsoMirrorR W Z Y)) ≪≫ triangleSlideROpenTgt X Y Z W

/-- The letterwise mirror of `braidNat_triangle_naturality_word` (BrickTetrahedronWord), at the same arguments. -/
theorem braidNatR_triangle_naturality_word (X Y Z W : B) :
    triangleSlideRSideFirst X Y Z W = triangleSlideRSideLast X Y Z W := by
  ext
  simp only [triangleSlideRSideFirst, triangleSlideRSideLast, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  rw [← Category.assoc ((tensorRightIso₁₁ (breenFramedIsoMirrorR W Z Y) X).hom ▷ braid (Y ⊗ (Z ⊗ W)) X), braidNatR_triangle_naturality_Open X Y Z W, Category.assoc]

end BraidedMonoidalBicategory
end Cattrace

