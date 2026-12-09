import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT20b

/-!
# BRK-Tᵐ, right strand — the two slides in E-form

Brick for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02; CS's fit of 2026-12-02: the twin at the
lower argument lists, beside the lower brick). The right-strand twin of `BrickTetrahedronE` (md5 f29e3712): the pseudonaturality of the braiding in its FIRST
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

/-- The letterwise mirror of `triangleSlideE` (BrickTetrahedronE), at the same arguments. -/
def triangleSlideRE (X Y Z W : B) :
    ((assoc W Z Y ≫ (𝟙 W ⊗ₘ braid Z Y) ≫ assocInv W Y Z ≫ (braid W Y ⊗ₘ 𝟙 Z) ≫ assoc Y W Z ≫ (𝟙 Y ⊗ₘ braid W Z)) ⊗ₘ 𝟙 X) ≫ braid (Y ⊗ (Z ⊗ W)) X ≅
      braid ((W ⊗ Z) ⊗ Y) X ≫ (𝟙 X ⊗ₘ (assoc W Z Y ≫ (𝟙 W ⊗ₘ braid Z Y) ≫ assocInv W Y Z ≫ (braid W Y ⊗ₘ 𝟙 Z) ≫ assoc Y W Z ≫ (𝟙 Y ⊗ₘ braid W Z))) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso ((tensorRightComp (assoc W Z Y) ((𝟙 W ⊗ₘ braid Z Y) ≫ (assocInv W Y Z) ≫ (braid W Y ⊗ₘ 𝟙 Z) ≫ (assoc Y W Z) ≫ (𝟙 Y ⊗ₘ braid W Z)) X).symm) (braid (Y ⊗ (Z ⊗ W)) X) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (((assoc W Z Y) ⊗ₘ 𝟙 X)) ((tensorRightComp (𝟙 W ⊗ₘ braid Z Y) ((assocInv W Y Z) ≫ (braid W Y ⊗ₘ 𝟙 Z) ≫ (assoc Y W Z) ≫ (𝟙 Y ⊗ₘ braid W Z)) X).symm)) (braid (Y ⊗ (Z ⊗ W)) X) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (((assoc W Z Y) ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X)) ((tensorRightComp (assocInv W Y Z) ((braid W Y ⊗ₘ 𝟙 Z) ≫ (assoc Y W Z) ≫ (𝟙 Y ⊗ₘ braid W Z)) X).symm)) (braid (Y ⊗ (Z ⊗ W)) X) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (((assoc W Z Y) ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ ((assocInv W Y Z) ⊗ₘ 𝟙 X)) ((tensorRightComp (braid W Y ⊗ₘ 𝟙 Z) ((assoc Y W Z) ≫ (𝟙 Y ⊗ₘ braid W Z)) X).symm)) (braid (Y ⊗ (Z ⊗ W)) X) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (((assoc W Z Y) ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ ((assocInv W Y Z) ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) ((tensorRightComp (assoc Y W Z) ((𝟙 Y ⊗ₘ braid W Z)) X).symm)) (braid (Y ⊗ (Z ⊗ W)) X) ≪⊗≫
    whiskerLeftIso (((assoc W Z Y) ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ ((assocInv W Y Z) ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ ((assoc Y W Z) ⊗ₘ 𝟙 X)) (slideRWhiskerLeftFreeBreen X Z W Y) ≪⊗≫
    whiskerLeftIso (((assoc W Z Y) ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ ((assocInv W Y Z) ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) (whiskerRightIso (braidNat (assoc Y W Z) (𝟙 X)) (𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ braid W Z)))) ≪⊗≫
    whiskerLeftIso (((assoc W Z Y) ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ ((assocInv W Y Z) ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ braid ((Y ⊗ W) ⊗ Z) X) (tensorLeftComp X (assoc Y W Z) ((𝟙 Y ⊗ₘ braid W Z))) ≪⊗≫
    whiskerLeftIso (((assoc W Z Y) ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ ((assocInv W Y Z) ⊗ₘ 𝟙 X)) (whiskerRightIso (slideRWhiskerRightFreeBreen X Z Y W) (𝟙 X ⊗ₘ ((assoc Y W Z) ≫ (𝟙 Y ⊗ₘ braid W Z)))) ≪⊗≫
    whiskerLeftIso (((assoc W Z Y) ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ ((assocInv W Y Z) ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Y) ⊗ Z) X) (tensorLeftComp X (braid W Y ⊗ₘ 𝟙 Z) ((assoc Y W Z) ≫ (𝟙 Y ⊗ₘ braid W Z))) ≪⊗≫
    whiskerLeftIso (((assoc W Z Y) ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X)) (whiskerRightIso (braidNat (assocInv W Y Z) (𝟙 X)) (𝟙 X ⊗ₘ ((braid W Y ⊗ₘ 𝟙 Z) ≫ (assoc Y W Z) ≫ (𝟙 Y ⊗ₘ braid W Z)))) ≪⊗≫
    whiskerLeftIso (((assoc W Z Y) ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ braid (W ⊗ (Y ⊗ Z)) X) (tensorLeftComp X (assocInv W Y Z) ((braid W Y ⊗ₘ 𝟙 Z) ≫ (assoc Y W Z) ≫ (𝟙 Y ⊗ₘ braid W Z))) ≪⊗≫
    whiskerLeftIso (((assoc W Z Y) ⊗ₘ 𝟙 X)) (whiskerRightIso (slideRWhiskerLeftFreeBreen X Y Z W) (𝟙 X ⊗ₘ ((assocInv W Y Z) ≫ (braid W Y ⊗ₘ 𝟙 Z) ≫ (assoc Y W Z) ≫ (𝟙 Y ⊗ₘ braid W Z)))) ≪⊗≫
    whiskerLeftIso (((assoc W Z Y) ⊗ₘ 𝟙 X) ≫ braid (W ⊗ (Z ⊗ Y)) X) (tensorLeftComp X (𝟙 W ⊗ₘ braid Z Y) ((assocInv W Y Z) ≫ (braid W Y ⊗ₘ 𝟙 Z) ≫ (assoc Y W Z) ≫ (𝟙 Y ⊗ₘ braid W Z))) ≪⊗≫
    whiskerRightIso (braidNat (assoc W Z Y) (𝟙 X)) (𝟙 X ⊗ₘ ((𝟙 W ⊗ₘ braid Z Y) ≫ (assocInv W Y Z) ≫ (braid W Y ⊗ₘ 𝟙 Z) ≫ (assoc Y W Z) ≫ (𝟙 Y ⊗ₘ braid W Z))) ≪⊗≫
    whiskerLeftIso (braid ((W ⊗ Z) ⊗ Y) X) (tensorLeftComp X (assoc W Z Y) ((𝟙 W ⊗ₘ braid Z Y) ≫ (assocInv W Y Z) ≫ (braid W Y ⊗ₘ 𝟙 Z) ≫ (assoc Y W Z) ≫ (𝟙 Y ⊗ₘ braid W Z))) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `triangleSlideE'` (BrickTetrahedronE), at the same arguments. -/
def triangleSlideRE' (X Y Z W : B) :
    (((braid W Z ⊗ₘ 𝟙 Y) ≫ assoc Z W Y ≫ (𝟙 Z ⊗ₘ braid W Y) ≫ assocInv Z Y W ≫ (braid Z Y ⊗ₘ 𝟙 W) ≫ assoc Y Z W) ⊗ₘ 𝟙 X) ≫ braid (Y ⊗ (Z ⊗ W)) X ≅
      braid ((W ⊗ Z) ⊗ Y) X ≫ (𝟙 X ⊗ₘ ((braid W Z ⊗ₘ 𝟙 Y) ≫ assoc Z W Y ≫ (𝟙 Z ⊗ₘ braid W Y) ≫ assocInv Z Y W ≫ (braid Z Y ⊗ₘ 𝟙 W) ≫ assoc Y Z W)) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso ((tensorRightComp (braid W Z ⊗ₘ 𝟙 Y) ((assoc Z W Y) ≫ (𝟙 Z ⊗ₘ braid W Y) ≫ (assocInv Z Y W) ≫ (braid Z Y ⊗ₘ 𝟙 W) ≫ (assoc Y Z W)) X).symm) (braid (Y ⊗ (Z ⊗ W)) X) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ((tensorRightComp (assoc Z W Y) ((𝟙 Z ⊗ₘ braid W Y) ≫ (assocInv Z Y W) ≫ (braid Z Y ⊗ₘ 𝟙 W) ≫ (assoc Y Z W)) X).symm)) (braid (Y ⊗ (Z ⊗ W)) X) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ ((assoc Z W Y) ⊗ₘ 𝟙 X)) ((tensorRightComp (𝟙 Z ⊗ₘ braid W Y) ((assocInv Z Y W) ≫ (braid Z Y ⊗ₘ 𝟙 W) ≫ (assoc Y Z W)) X).symm)) (braid (Y ⊗ (Z ⊗ W)) X) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ ((assoc Z W Y) ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid W Y) ⊗ₘ 𝟙 X)) ((tensorRightComp (assocInv Z Y W) ((braid Z Y ⊗ₘ 𝟙 W) ≫ (assoc Y Z W)) X).symm)) (braid (Y ⊗ (Z ⊗ W)) X) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ ((assoc Z W Y) ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid W Y) ⊗ₘ 𝟙 X) ≫ ((assocInv Z Y W) ⊗ₘ 𝟙 X)) ((tensorRightComp (braid Z Y ⊗ₘ 𝟙 W) ((assoc Y Z W)) X).symm)) (braid (Y ⊗ (Z ⊗ W)) X) ≪⊗≫
    whiskerLeftIso (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ ((assoc Z W Y) ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid W Y) ⊗ₘ 𝟙 X) ≫ ((assocInv Z Y W) ⊗ₘ 𝟙 X) ≫ ((braid Z Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 X)) (braidNat (assoc Y Z W) (𝟙 X)) ≪⊗≫
    whiskerLeftIso (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ ((assoc Z W Y) ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid W Y) ⊗ₘ 𝟙 X) ≫ ((assocInv Z Y W) ⊗ₘ 𝟙 X)) (whiskerRightIso (slideRWhiskerRightFreeBreen X W Y Z) (𝟙 X ⊗ₘ ((assoc Y Z W)))) ≪⊗≫
    whiskerLeftIso (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ ((assoc Z W Y) ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid W Y) ⊗ₘ 𝟙 X) ≫ ((assocInv Z Y W) ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ Y) ⊗ W) X) (tensorLeftComp X (braid Z Y ⊗ₘ 𝟙 W) ((assoc Y Z W))) ≪⊗≫
    whiskerLeftIso (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ ((assoc Z W Y) ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid W Y) ⊗ₘ 𝟙 X)) (whiskerRightIso (braidNat (assocInv Z Y W) (𝟙 X)) (𝟙 X ⊗ₘ ((braid Z Y ⊗ₘ 𝟙 W) ≫ (assoc Y Z W)))) ≪⊗≫
    whiskerLeftIso (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ ((assoc Z W Y) ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid W Y) ⊗ₘ 𝟙 X) ≫ braid (Z ⊗ (Y ⊗ W)) X) (tensorLeftComp X (assocInv Z Y W) ((braid Z Y ⊗ₘ 𝟙 W) ≫ (assoc Y Z W))) ≪⊗≫
    whiskerLeftIso (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ ((assoc Z W Y) ⊗ₘ 𝟙 X)) (whiskerRightIso (slideRWhiskerLeftFreeBreen X Y W Z) (𝟙 X ⊗ₘ ((assocInv Z Y W) ≫ (braid Z Y ⊗ₘ 𝟙 W) ≫ (assoc Y Z W)))) ≪⊗≫
    whiskerLeftIso (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ ((assoc Z W Y) ⊗ₘ 𝟙 X) ≫ braid (Z ⊗ (W ⊗ Y)) X) (tensorLeftComp X (𝟙 Z ⊗ₘ braid W Y) ((assocInv Z Y W) ≫ (braid Z Y ⊗ₘ 𝟙 W) ≫ (assoc Y Z W))) ≪⊗≫
    whiskerLeftIso (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) (whiskerRightIso (braidNat (assoc Z W Y) (𝟙 X)) (𝟙 X ⊗ₘ ((𝟙 Z ⊗ₘ braid W Y) ≫ (assocInv Z Y W) ≫ (braid Z Y ⊗ₘ 𝟙 W) ≫ (assoc Y Z W)))) ≪⊗≫
    whiskerLeftIso (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X) (tensorLeftComp X (assoc Z W Y) ((𝟙 Z ⊗ₘ braid W Y) ≫ (assocInv Z Y W) ≫ (braid Z Y ⊗ₘ 𝟙 W) ≫ (assoc Y Z W))) ≪⊗≫
    whiskerRightIso (slideRWhiskerRightFreeBreen X Y Z W) (𝟙 X ⊗ₘ ((assoc Z W Y) ≫ (𝟙 Z ⊗ₘ braid W Y) ≫ (assocInv Z Y W) ≫ (braid Z Y ⊗ₘ 𝟙 W) ≫ (assoc Y Z W))) ≪⊗≫
    whiskerLeftIso (braid ((W ⊗ Z) ⊗ Y) X) (tensorLeftComp X (braid W Z ⊗ₘ 𝟙 Y) ((assoc Z W Y) ≫ (𝟙 Z ⊗ₘ braid W Y) ≫ (assocInv Z Y W) ≫ (braid Z Y ⊗ₘ 𝟙 W) ≫ (assoc Y Z W))) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `braidNat_triangle_eq_E` (BrickTetrahedronE), at the same arguments. -/
theorem braidNatR_triangle_eq_E (X Y Z W : B) :
    braidNat (assoc W Z Y ≫ (𝟙 W ⊗ₘ braid Z Y) ≫ assocInv W Y Z ≫ (braid W Y ⊗ₘ 𝟙 Z) ≫ assoc Y W Z ≫ (𝟙 Y ⊗ₘ braid W Z)) (𝟙 X) =
      triangleSlideRE X Y Z W := by
  unfold triangleSlideRE
  rw [braidNat_comp_id_weak X (assoc W Z Y), braidNat_comp_id_weak X (𝟙 W ⊗ₘ braid Z Y), braidNat_comp_id_weak X (assocInv W Y Z), braidNat_comp_id_weak X (braid W Y ⊗ₘ 𝟙 Z), braidNat_comp_id_weak X (assoc Y W Z), braidNatR_whiskerLeft_eq_free X (braid Z Y) W, braidNatR_whiskerRight_eq_free X Z (braid W Y), braidNatR_whiskerLeft_eq_free X (braid W Z) Y, slideRWhiskerLeftFree_breen, slideRWhiskerRightFree_breen, slideRWhiskerLeftFree_breen]
  ext
  simp only [squarePaste, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeft_comp, Category.assoc]
  bicategory

/-- The letterwise mirror of `braidNat_triangle_eq_E'` (BrickTetrahedronE), at the same arguments. -/
theorem braidNatR_triangle_eq_E' (X Y Z W : B) :
    braidNat ((braid W Z ⊗ₘ 𝟙 Y) ≫ assoc Z W Y ≫ (𝟙 Z ⊗ₘ braid W Y) ≫ assocInv Z Y W ≫ (braid Z Y ⊗ₘ 𝟙 W) ≫ assoc Y Z W) (𝟙 X) =
      triangleSlideRE' X Y Z W := by
  unfold triangleSlideRE'
  rw [braidNat_comp_id_weak X (braid W Z ⊗ₘ 𝟙 Y), braidNat_comp_id_weak X (assoc Z W Y), braidNat_comp_id_weak X (𝟙 Z ⊗ₘ braid W Y), braidNat_comp_id_weak X (assocInv Z Y W), braidNat_comp_id_weak X (braid Z Y ⊗ₘ 𝟙 W), braidNatR_whiskerRight_eq_free X Y (braid W Z), braidNatR_whiskerLeft_eq_free X (braid W Y) Z, braidNatR_whiskerRight_eq_free X W (braid Z Y), slideRWhiskerRightFree_breen, slideRWhiskerLeftFree_breen, slideRWhiskerRightFree_breen]
  ext
  simp only [squarePaste, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeft_comp, Category.assoc]
  bicategory

end BraidedMonoidalBicategory
end Cattrace

