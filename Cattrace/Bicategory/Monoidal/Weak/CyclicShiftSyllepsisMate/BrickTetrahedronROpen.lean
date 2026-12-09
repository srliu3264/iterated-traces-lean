import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTetrahedronR
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideRAssocFree

/-!
# BRK-Tᵐ, right strand — (T-nat) between the opened slides

Brick for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02; CS's fit of 2026-12-02: the twin at the
lower argument lists, beside the lower brick). The right-strand twin of `BrickTetrahedronOpen` (md5 b096c75f): the pseudonaturality of the braiding in its FIRST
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

/-- The letterwise mirror of `triangleSlideOpen` (BrickTetrahedronOpen), at the same arguments. -/
def triangleSlideROpen (X Y Z W : B) :
    ((assoc W Z Y ≫ (𝟙 W ⊗ₘ braid Z Y) ≫ assocInv W Y Z ≫ (braid W Y ⊗ₘ 𝟙 Z) ≫ assoc Y W Z ≫ (𝟙 Y ⊗ₘ braid W Z)) ⊗ₘ 𝟙 X) ≫ braid (Y ⊗ (Z ⊗ W)) X ≅
      braid ((W ⊗ Z) ⊗ Y) X ≫ (𝟙 X ⊗ₘ (assoc W Z Y ≫ (𝟙 W ⊗ₘ braid Z Y) ≫ assocInv W Y Z ≫ (braid W Y ⊗ₘ 𝟙 Z) ≫ assoc Y W Z ≫ (𝟙 Y ⊗ₘ braid W Z))) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso ((tensorRightComp (assoc W Z Y) ((𝟙 W ⊗ₘ braid Z Y) ≫ (assocInv W Y Z) ≫ (braid W Y ⊗ₘ 𝟙 Z) ≫ (assoc Y W Z) ≫ (𝟙 Y ⊗ₘ braid W Z)) X).symm) (braid (Y ⊗ (Z ⊗ W)) X) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (((assoc W Z Y) ⊗ₘ 𝟙 X)) ((tensorRightComp (𝟙 W ⊗ₘ braid Z Y) ((assocInv W Y Z) ≫ (braid W Y ⊗ₘ 𝟙 Z) ≫ (assoc Y W Z) ≫ (𝟙 Y ⊗ₘ braid W Z)) X).symm)) (braid (Y ⊗ (Z ⊗ W)) X) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (((assoc W Z Y) ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X)) ((tensorRightComp (assocInv W Y Z) ((braid W Y ⊗ₘ 𝟙 Z) ≫ (assoc Y W Z) ≫ (𝟙 Y ⊗ₘ braid W Z)) X).symm)) (braid (Y ⊗ (Z ⊗ W)) X) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (((assoc W Z Y) ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ ((assocInv W Y Z) ⊗ₘ 𝟙 X)) ((tensorRightComp (braid W Y ⊗ₘ 𝟙 Z) ((assoc Y W Z) ≫ (𝟙 Y ⊗ₘ braid W Z)) X).symm)) (braid (Y ⊗ (Z ⊗ W)) X) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (((assoc W Z Y) ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ ((assocInv W Y Z) ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) ((tensorRightComp (assoc Y W Z) ((𝟙 Y ⊗ₘ braid W Z)) X).symm)) (braid (Y ⊗ (Z ⊗ W)) X) ≪⊗≫
    whiskerLeftIso (((assoc W Z Y) ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ ((assocInv W Y Z) ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ ((assoc Y W Z) ⊗ₘ 𝟙 X)) (slideRWhiskerLeftFreeBreen X Z W Y) ≪⊗≫
    whiskerLeftIso (((assoc W Z Y) ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ ((assocInv W Y Z) ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) (whiskerRightIso (slideRAssocFree X Z W Y) (𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ braid W Z)))) ≪⊗≫
    whiskerLeftIso (((assoc W Z Y) ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ ((assocInv W Y Z) ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ braid ((Y ⊗ W) ⊗ Z) X) (tensorLeftComp X (assoc Y W Z) ((𝟙 Y ⊗ₘ braid W Z))) ≪⊗≫
    whiskerLeftIso (((assoc W Z Y) ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ ((assocInv W Y Z) ⊗ₘ 𝟙 X)) (whiskerRightIso (slideRWhiskerRightFreeBreen X Z Y W) (𝟙 X ⊗ₘ ((assoc Y W Z) ≫ (𝟙 Y ⊗ₘ braid W Z)))) ≪⊗≫
    whiskerLeftIso (((assoc W Z Y) ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ ((assocInv W Y Z) ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Y) ⊗ Z) X) (tensorLeftComp X (braid W Y ⊗ₘ 𝟙 Z) ((assoc Y W Z) ≫ (𝟙 Y ⊗ₘ braid W Z))) ≪⊗≫
    whiskerLeftIso (((assoc W Z Y) ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X)) (whiskerRightIso ((slideRAssocInvFree X Z Y W).symm) (𝟙 X ⊗ₘ ((braid W Y ⊗ₘ 𝟙 Z) ≫ (assoc Y W Z) ≫ (𝟙 Y ⊗ₘ braid W Z)))) ≪⊗≫
    whiskerLeftIso (((assoc W Z Y) ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ braid (W ⊗ (Y ⊗ Z)) X) (tensorLeftComp X (assocInv W Y Z) ((braid W Y ⊗ₘ 𝟙 Z) ≫ (assoc Y W Z) ≫ (𝟙 Y ⊗ₘ braid W Z))) ≪⊗≫
    whiskerLeftIso (((assoc W Z Y) ⊗ₘ 𝟙 X)) (whiskerRightIso (slideRWhiskerLeftFreeBreen X Y Z W) (𝟙 X ⊗ₘ ((assocInv W Y Z) ≫ (braid W Y ⊗ₘ 𝟙 Z) ≫ (assoc Y W Z) ≫ (𝟙 Y ⊗ₘ braid W Z)))) ≪⊗≫
    whiskerLeftIso (((assoc W Z Y) ⊗ₘ 𝟙 X) ≫ braid (W ⊗ (Z ⊗ Y)) X) (tensorLeftComp X (𝟙 W ⊗ₘ braid Z Y) ((assocInv W Y Z) ≫ (braid W Y ⊗ₘ 𝟙 Z) ≫ (assoc Y W Z) ≫ (𝟙 Y ⊗ₘ braid W Z))) ≪⊗≫
    whiskerRightIso (slideRAssocFree X Y Z W) (𝟙 X ⊗ₘ ((𝟙 W ⊗ₘ braid Z Y) ≫ (assocInv W Y Z) ≫ (braid W Y ⊗ₘ 𝟙 Z) ≫ (assoc Y W Z) ≫ (𝟙 Y ⊗ₘ braid W Z))) ≪⊗≫
    whiskerLeftIso (braid ((W ⊗ Z) ⊗ Y) X) (tensorLeftComp X (assoc W Z Y) ((𝟙 W ⊗ₘ braid Z Y) ≫ (assocInv W Y Z) ≫ (braid W Y ⊗ₘ 𝟙 Z) ≫ (assoc Y W Z) ≫ (𝟙 Y ⊗ₘ braid W Z))) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `triangleSlideOpen'` (BrickTetrahedronOpen), at the same arguments. -/
def triangleSlideROpen' (X Y Z W : B) :
    (((braid W Z ⊗ₘ 𝟙 Y) ≫ assoc Z W Y ≫ (𝟙 Z ⊗ₘ braid W Y) ≫ assocInv Z Y W ≫ (braid Z Y ⊗ₘ 𝟙 W) ≫ assoc Y Z W) ⊗ₘ 𝟙 X) ≫ braid (Y ⊗ (Z ⊗ W)) X ≅
      braid ((W ⊗ Z) ⊗ Y) X ≫ (𝟙 X ⊗ₘ ((braid W Z ⊗ₘ 𝟙 Y) ≫ assoc Z W Y ≫ (𝟙 Z ⊗ₘ braid W Y) ≫ assocInv Z Y W ≫ (braid Z Y ⊗ₘ 𝟙 W) ≫ assoc Y Z W)) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso ((tensorRightComp (braid W Z ⊗ₘ 𝟙 Y) ((assoc Z W Y) ≫ (𝟙 Z ⊗ₘ braid W Y) ≫ (assocInv Z Y W) ≫ (braid Z Y ⊗ₘ 𝟙 W) ≫ (assoc Y Z W)) X).symm) (braid (Y ⊗ (Z ⊗ W)) X) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ((tensorRightComp (assoc Z W Y) ((𝟙 Z ⊗ₘ braid W Y) ≫ (assocInv Z Y W) ≫ (braid Z Y ⊗ₘ 𝟙 W) ≫ (assoc Y Z W)) X).symm)) (braid (Y ⊗ (Z ⊗ W)) X) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ ((assoc Z W Y) ⊗ₘ 𝟙 X)) ((tensorRightComp (𝟙 Z ⊗ₘ braid W Y) ((assocInv Z Y W) ≫ (braid Z Y ⊗ₘ 𝟙 W) ≫ (assoc Y Z W)) X).symm)) (braid (Y ⊗ (Z ⊗ W)) X) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ ((assoc Z W Y) ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid W Y) ⊗ₘ 𝟙 X)) ((tensorRightComp (assocInv Z Y W) ((braid Z Y ⊗ₘ 𝟙 W) ≫ (assoc Y Z W)) X).symm)) (braid (Y ⊗ (Z ⊗ W)) X) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ ((assoc Z W Y) ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid W Y) ⊗ₘ 𝟙 X) ≫ ((assocInv Z Y W) ⊗ₘ 𝟙 X)) ((tensorRightComp (braid Z Y ⊗ₘ 𝟙 W) ((assoc Y Z W)) X).symm)) (braid (Y ⊗ (Z ⊗ W)) X) ≪⊗≫
    whiskerLeftIso (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ ((assoc Z W Y) ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid W Y) ⊗ₘ 𝟙 X) ≫ ((assocInv Z Y W) ⊗ₘ 𝟙 X) ≫ ((braid Z Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 X)) (slideRAssocFree X W Z Y) ≪⊗≫
    whiskerLeftIso (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ ((assoc Z W Y) ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid W Y) ⊗ₘ 𝟙 X) ≫ ((assocInv Z Y W) ⊗ₘ 𝟙 X)) (whiskerRightIso (slideRWhiskerRightFreeBreen X W Y Z) (𝟙 X ⊗ₘ ((assoc Y Z W)))) ≪⊗≫
    whiskerLeftIso (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ ((assoc Z W Y) ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid W Y) ⊗ₘ 𝟙 X) ≫ ((assocInv Z Y W) ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ Y) ⊗ W) X) (tensorLeftComp X (braid Z Y ⊗ₘ 𝟙 W) ((assoc Y Z W))) ≪⊗≫
    whiskerLeftIso (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ ((assoc Z W Y) ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid W Y) ⊗ₘ 𝟙 X)) (whiskerRightIso ((slideRAssocInvFree X W Y Z).symm) (𝟙 X ⊗ₘ ((braid Z Y ⊗ₘ 𝟙 W) ≫ (assoc Y Z W)))) ≪⊗≫
    whiskerLeftIso (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ ((assoc Z W Y) ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid W Y) ⊗ₘ 𝟙 X) ≫ braid (Z ⊗ (Y ⊗ W)) X) (tensorLeftComp X (assocInv Z Y W) ((braid Z Y ⊗ₘ 𝟙 W) ≫ (assoc Y Z W))) ≪⊗≫
    whiskerLeftIso (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ ((assoc Z W Y) ⊗ₘ 𝟙 X)) (whiskerRightIso (slideRWhiskerLeftFreeBreen X Y W Z) (𝟙 X ⊗ₘ ((assocInv Z Y W) ≫ (braid Z Y ⊗ₘ 𝟙 W) ≫ (assoc Y Z W)))) ≪⊗≫
    whiskerLeftIso (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ ((assoc Z W Y) ⊗ₘ 𝟙 X) ≫ braid (Z ⊗ (W ⊗ Y)) X) (tensorLeftComp X (𝟙 Z ⊗ₘ braid W Y) ((assocInv Z Y W) ≫ (braid Z Y ⊗ₘ 𝟙 W) ≫ (assoc Y Z W))) ≪⊗≫
    whiskerLeftIso (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) (whiskerRightIso (slideRAssocFree X Y W Z) (𝟙 X ⊗ₘ ((𝟙 Z ⊗ₘ braid W Y) ≫ (assocInv Z Y W) ≫ (braid Z Y ⊗ₘ 𝟙 W) ≫ (assoc Y Z W)))) ≪⊗≫
    whiskerLeftIso (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X) (tensorLeftComp X (assoc Z W Y) ((𝟙 Z ⊗ₘ braid W Y) ≫ (assocInv Z Y W) ≫ (braid Z Y ⊗ₘ 𝟙 W) ≫ (assoc Y Z W))) ≪⊗≫
    whiskerRightIso (slideRWhiskerRightFreeBreen X Y Z W) (𝟙 X ⊗ₘ ((assoc Z W Y) ≫ (𝟙 Z ⊗ₘ braid W Y) ≫ (assocInv Z Y W) ≫ (braid Z Y ⊗ₘ 𝟙 W) ≫ (assoc Y Z W))) ≪⊗≫
    whiskerLeftIso (braid ((W ⊗ Z) ⊗ Y) X) (tensorLeftComp X (braid W Z ⊗ₘ 𝟙 Y) ((assoc Z W Y) ≫ (𝟙 Z ⊗ₘ braid W Y) ≫ (assocInv Z Y W) ≫ (braid Z Y ⊗ₘ 𝟙 W) ≫ (assoc Y Z W))) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `braidNat_triangle_eq_Open` (BrickTetrahedronOpen), at the same arguments. -/
theorem braidNatR_triangle_eq_Open (X Y Z W : B) :
    braidNat (assoc W Z Y ≫ (𝟙 W ⊗ₘ braid Z Y) ≫ assocInv W Y Z ≫ (braid W Y ⊗ₘ 𝟙 Z) ≫ assoc Y W Z ≫ (𝟙 Y ⊗ₘ braid W Z)) (𝟙 X) =
      triangleSlideROpen X Y Z W := by
  rw [braidNatR_triangle_eq_E]
  unfold triangleSlideRE triangleSlideROpen
  rw [braidNatR_assoc_eq_free X Y Z W, braidNatR_assoc_eq_free X Z W Y, ← Iso.symm_symm_eq (braidNat (assocInv W Y Z) (𝟙 X)), braidNatR_assocInv_symm_eq_free X Z Y W]

/-- The letterwise mirror of `braidNat_triangle_eq_Open'` (BrickTetrahedronOpen), at the same arguments. -/
theorem braidNatR_triangle_eq_Open' (X Y Z W : B) :
    braidNat ((braid W Z ⊗ₘ 𝟙 Y) ≫ assoc Z W Y ≫ (𝟙 Z ⊗ₘ braid W Y) ≫ assocInv Z Y W ≫ (braid Z Y ⊗ₘ 𝟙 W) ≫ assoc Y Z W) (𝟙 X) =
      triangleSlideROpen' X Y Z W := by
  rw [braidNatR_triangle_eq_E']
  unfold triangleSlideRE' triangleSlideROpen'
  rw [braidNatR_assoc_eq_free X Y W Z, braidNatR_assoc_eq_free X W Z Y, ← Iso.symm_symm_eq (braidNat (assocInv Z Y W) (𝟙 X)), braidNatR_assocInv_symm_eq_free X W Y Z]

/-- The letterwise mirror of `braidNat_triangle_naturality_Open` (BrickTetrahedronOpen), at the same arguments. -/
theorem braidNatR_triangle_naturality_Open (X Y Z W : B) :
    (tensorRightIso₁₁ (breenFramedIsoMirrorR W Z Y) X).hom ▷ braid (Y ⊗ (Z ⊗ W)) X ≫ (triangleSlideROpen' X Y Z W).hom =
      (triangleSlideROpen X Y Z W).hom ≫ braid ((W ⊗ Z) ⊗ Y) X ◁ (tensorLeftIso₁₁ X (breenFramedIsoMirrorR W Z Y)).hom := by
  rw [← braidNatR_triangle_eq_Open, ← braidNatR_triangle_eq_Open']
  exact braidNatR_triangle_naturality X Y Z W

end BraidedMonoidalBicategory
end Cattrace

