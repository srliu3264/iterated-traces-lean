import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20b

/-!
# BRK-T (passer form), part 2: the slide of a strand across the triangle word, elementarised

Brick for Stage 3 of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand LA, 2026-11-18; CS's `P0_M_B_REGIONS.md` "BRK-T … (T-E)"). The square of the
braiding at `(U_X, f)`, `f` the six-letter triangle word `a•_{Y,Z,W} ⊙ (b_{Y,Z} ⊗ W) ⊙ a_{Z,Y,W} ⊙ (Z ⊗ b_{Y,W}) ⊙ a•_{Z,W,Y} ⊙ (b_{Z,W} ⊗ Y)` (the source of
`breenFramedIsoMirror Y Z W`), written in CR's T20b style (`cyclicShiftSlideZMidE`, `cyclicShiftSlideVMidE`): the tensorators `tensorLeftComp X − −`⁻¹ split
`U_X ⊗ f` into its six letters, `X` slides across them from the right — the three crossing letters by the frame-free Yang–Baxter forms
`slideWhiskerRightFreeBreen` / `slideWhiskerLeftFreeBreen` (`Region6fT20a/b`: `braid_slide_whisker*_eq_hexR` with the frame removed and
`braidNat_snd_eq_viaBreen` inside), the three associator letters by their squares `braidNat (𝟙 X) (a / a•)` — and the tensorators `tensorRightComp − − X`
merge the slid letters into `f ⊗ U_X`, each merge right after the slide of its first letter (the order `braidNat_id_comp_weak` produces; the
merges are frames, invisible in the elementary model). `triangleSlideE'` is the same for the target word `g = (Y ⊗ b_{Z,W}) ⊙ a•_{Y,W,Z} ⊙ (b_{Y,W} ⊗ Z) ⊙ a_{W,Y,Z} ⊙
(W ⊗ b_{Y,Z}) ⊙ a•_{W,Z,Y}`. Elementary content: `[YBi(X;Z,W), YBi(X;Y,W), YBi(X;Y,Z)]` with far moves for `f`, the reverse order for `g`.

Proof route (words): `braidNat_id_comp_weak` (N2, Region6e5a) five times splits the square at the composite into the `squarePaste` of the letter squares
between the tensorators; `braidNat_whiskerRight_eq_free`/`braidNat_whiskerLeft_eq_free` and `slideWhisker*Free_breen` (T20a/b) replace the three crossing
squares; `ext` and `bicategory` (with `squarePaste` unfolded) flatten the pasting into the chain. Binder `[SymmetricMonoidalBicategoryWeak B]` (T20b's).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(T-E), source word.** The slide of `X` across the triangle word `f`, elementarised. -/
def triangleSlideE (X Y Z W : B) :
    (𝟙 X ⊗ₘ (assocInv Y Z W ≫ (braid Y Z ⊗ₘ 𝟙 W) ≫ assoc Z Y W ≫ (𝟙 Z ⊗ₘ braid Y W) ≫ assocInv Z W Y ≫ (braid Z W ⊗ₘ 𝟙 Y))) ≫ braid X ((W ⊗ Z) ⊗ Y) ≅
      braid X (Y ⊗ (Z ⊗ W)) ≫ ((assocInv Y Z W ≫ (braid Y Z ⊗ₘ 𝟙 W) ≫ assoc Z Y W ≫ (𝟙 Z ⊗ₘ braid Y W) ≫ assocInv Z W Y ≫ (braid Z W ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 X) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((tensorLeftComp X (assocInv Y Z W) ((braid Y Z ⊗ₘ 𝟙 W) ≫ (assoc Z Y W) ≫ (𝟙 Z ⊗ₘ braid Y W) ≫ (assocInv Z W Y) ≫ (braid Z W ⊗ₘ 𝟙 Y))).symm) (braid X ((W ⊗ Z) ⊗ Y)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso ((𝟙 X ⊗ₘ (assocInv Y Z W))) ((tensorLeftComp X (braid Y Z ⊗ₘ 𝟙 W) ((assoc Z Y W) ≫ (𝟙 Z ⊗ₘ braid Y W) ≫ (assocInv Z W Y) ≫ (braid Z W ⊗ₘ 𝟙 Y))).symm)) (braid X ((W ⊗ Z) ⊗ Y)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso ((𝟙 X ⊗ₘ (assocInv Y Z W)) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W))) ((tensorLeftComp X (assoc Z Y W) ((𝟙 Z ⊗ₘ braid Y W) ≫ (assocInv Z W Y) ≫ (braid Z W ⊗ₘ 𝟙 Y))).symm)) (braid X ((W ⊗ Z) ⊗ Y)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso ((𝟙 X ⊗ₘ (assocInv Y Z W)) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ (assoc Z Y W))) ((tensorLeftComp X (𝟙 Z ⊗ₘ braid Y W) ((assocInv Z W Y) ≫ (braid Z W ⊗ₘ 𝟙 Y))).symm)) (braid X ((W ⊗ Z) ⊗ Y)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso ((𝟙 X ⊗ₘ (assocInv Y Z W)) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ (assoc Z Y W)) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W))) ((tensorLeftComp X (assocInv Z W Y) ((braid Z W ⊗ₘ 𝟙 Y))).symm)) (braid X ((W ⊗ Z) ⊗ Y)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (assocInv Y Z W)) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ (assoc Z Y W)) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W)) ≫ (𝟙 X ⊗ₘ (assocInv Z W Y))) (slideWhiskerRightFreeBreen X Z W Y) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (assocInv Y Z W)) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ (assoc Z Y W)) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W))) (whiskerRightIso (braidNat (𝟙 X) (assocInv Z W Y)) (((braid Z W ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (assocInv Y Z W)) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ (assoc Z Y W)) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W)) ≫ braid X (Z ⊗ (W ⊗ Y))) (tensorRightComp (assocInv Z W Y) ((braid Z W ⊗ₘ 𝟙 Y)) X) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (assocInv Y Z W)) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ (assoc Z Y W))) (whiskerRightIso (slideWhiskerLeftFreeBreen X Z Y W) (((assocInv Z W Y) ≫ (braid Z W ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (assocInv Y Z W)) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ (assoc Z Y W)) ≫ braid X (Z ⊗ (Y ⊗ W))) (tensorRightComp (𝟙 Z ⊗ₘ braid Y W) ((assocInv Z W Y) ≫ (braid Z W ⊗ₘ 𝟙 Y)) X) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (assocInv Y Z W)) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W))) (whiskerRightIso (braidNat (𝟙 X) (assoc Z Y W)) (((𝟙 Z ⊗ₘ braid Y W) ≫ (assocInv Z W Y) ≫ (braid Z W ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (assocInv Y Z W)) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ braid X ((Z ⊗ Y) ⊗ W)) (tensorRightComp (assoc Z Y W) ((𝟙 Z ⊗ₘ braid Y W) ≫ (assocInv Z W Y) ≫ (braid Z W ⊗ₘ 𝟙 Y)) X) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (assocInv Y Z W))) (whiskerRightIso (slideWhiskerRightFreeBreen X Y Z W) (((assoc Z Y W) ≫ (𝟙 Z ⊗ₘ braid Y W) ≫ (assocInv Z W Y) ≫ (braid Z W ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (assocInv Y Z W)) ≫ braid X ((Y ⊗ Z) ⊗ W)) (tensorRightComp (braid Y Z ⊗ₘ 𝟙 W) ((assoc Z Y W) ≫ (𝟙 Z ⊗ₘ braid Y W) ≫ (assocInv Z W Y) ≫ (braid Z W ⊗ₘ 𝟙 Y)) X) ≪⊗≫
    whiskerRightIso (braidNat (𝟙 X) (assocInv Y Z W)) (((braid Y Z ⊗ₘ 𝟙 W) ≫ (assoc Z Y W) ≫ (𝟙 Z ⊗ₘ braid Y W) ≫ (assocInv Z W Y) ≫ (braid Z W ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 X) ≪⊗≫
    whiskerLeftIso (braid X (Y ⊗ (Z ⊗ W))) (tensorRightComp (assocInv Y Z W) ((braid Y Z ⊗ₘ 𝟙 W) ≫ (assoc Z Y W) ≫ (𝟙 Z ⊗ₘ braid Y W) ≫ (assocInv Z W Y) ≫ (braid Z W ⊗ₘ 𝟙 Y)) X) ≪⊗≫
    Iso.refl _

/-- **(T-E), target word.** The slide of `X` across the flipped triangle word `g`, elementarised. -/
def triangleSlideE' (X Y Z W : B) :
    (𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ braid Z W) ≫ assocInv Y W Z ≫ (braid Y W ⊗ₘ 𝟙 Z) ≫ assoc W Y Z ≫ (𝟙 W ⊗ₘ braid Y Z) ≫ assocInv W Z Y)) ≫ braid X ((W ⊗ Z) ⊗ Y) ≅
      braid X (Y ⊗ (Z ⊗ W)) ≫ (((𝟙 Y ⊗ₘ braid Z W) ≫ assocInv Y W Z ≫ (braid Y W ⊗ₘ 𝟙 Z) ≫ assoc W Y Z ≫ (𝟙 W ⊗ₘ braid Y Z) ≫ assocInv W Z Y) ⊗ₘ 𝟙 X) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((tensorLeftComp X (𝟙 Y ⊗ₘ braid Z W) ((assocInv Y W Z) ≫ (braid Y W ⊗ₘ 𝟙 Z) ≫ (assoc W Y Z) ≫ (𝟙 W ⊗ₘ braid Y Z) ≫ (assocInv W Z Y))).symm) (braid X ((W ⊗ Z) ⊗ Y)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W))) ((tensorLeftComp X (assocInv Y W Z) ((braid Y W ⊗ₘ 𝟙 Z) ≫ (assoc W Y Z) ≫ (𝟙 W ⊗ₘ braid Y Z) ≫ (assocInv W Z Y))).symm)) (braid X ((W ⊗ Z) ⊗ Y)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ (assocInv Y W Z))) ((tensorLeftComp X (braid Y W ⊗ₘ 𝟙 Z) ((assoc W Y Z) ≫ (𝟙 W ⊗ₘ braid Y Z) ≫ (assocInv W Z Y))).symm)) (braid X ((W ⊗ Z) ⊗ Y)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ (assocInv Y W Z)) ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z))) ((tensorLeftComp X (assoc W Y Z) ((𝟙 W ⊗ₘ braid Y Z) ≫ (assocInv W Z Y))).symm)) (braid X ((W ⊗ Z) ⊗ Y)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ (assocInv Y W Z)) ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ (assoc W Y Z))) ((tensorLeftComp X (𝟙 W ⊗ₘ braid Y Z) ((assocInv W Z Y))).symm)) (braid X ((W ⊗ Z) ⊗ Y)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ (assocInv Y W Z)) ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ (assoc W Y Z)) ≫ (𝟙 X ⊗ₘ (𝟙 W ⊗ₘ braid Y Z))) (braidNat (𝟙 X) (assocInv W Z Y)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ (assocInv Y W Z)) ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ (assoc W Y Z))) (whiskerRightIso (slideWhiskerLeftFreeBreen X W Y Z) (((assocInv W Z Y)) ⊗ₘ 𝟙 X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ (assocInv Y W Z)) ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ (assoc W Y Z)) ≫ braid X (W ⊗ (Y ⊗ Z))) (tensorRightComp (𝟙 W ⊗ₘ braid Y Z) ((assocInv W Z Y)) X) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ (assocInv Y W Z)) ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z))) (whiskerRightIso (braidNat (𝟙 X) (assoc W Y Z)) (((𝟙 W ⊗ₘ braid Y Z) ≫ (assocInv W Z Y)) ⊗ₘ 𝟙 X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ (assocInv Y W Z)) ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z)) ≫ braid X ((W ⊗ Y) ⊗ Z)) (tensorRightComp (assoc W Y Z) ((𝟙 W ⊗ₘ braid Y Z) ≫ (assocInv W Z Y)) X) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ (assocInv Y W Z))) (whiskerRightIso (slideWhiskerRightFreeBreen X Y W Z) (((assoc W Y Z) ≫ (𝟙 W ⊗ₘ braid Y Z) ≫ (assocInv W Z Y)) ⊗ₘ 𝟙 X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ (assocInv Y W Z)) ≫ braid X ((Y ⊗ W) ⊗ Z)) (tensorRightComp (braid Y W ⊗ₘ 𝟙 Z) ((assoc W Y Z) ≫ (𝟙 W ⊗ₘ braid Y Z) ≫ (assocInv W Z Y)) X) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W))) (whiskerRightIso (braidNat (𝟙 X) (assocInv Y W Z)) (((braid Y W ⊗ₘ 𝟙 Z) ≫ (assoc W Y Z) ≫ (𝟙 W ⊗ₘ braid Y Z) ≫ (assocInv W Z Y)) ⊗ₘ 𝟙 X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ braid X (Y ⊗ (W ⊗ Z))) (tensorRightComp (assocInv Y W Z) ((braid Y W ⊗ₘ 𝟙 Z) ≫ (assoc W Y Z) ≫ (𝟙 W ⊗ₘ braid Y Z) ≫ (assocInv W Z Y)) X) ≪⊗≫
    whiskerRightIso (slideWhiskerLeftFreeBreen X Y Z W) (((assocInv Y W Z) ≫ (braid Y W ⊗ₘ 𝟙 Z) ≫ (assoc W Y Z) ≫ (𝟙 W ⊗ₘ braid Y Z) ≫ (assocInv W Z Y)) ⊗ₘ 𝟙 X) ≪⊗≫
    whiskerLeftIso (braid X (Y ⊗ (Z ⊗ W))) (tensorRightComp (𝟙 Y ⊗ₘ braid Z W) ((assocInv Y W Z) ≫ (braid Y W ⊗ₘ 𝟙 Z) ≫ (assoc W Y Z) ≫ (𝟙 W ⊗ₘ braid Y Z) ≫ (assocInv W Z Y)) X) ≪⊗≫
    Iso.refl _

/-- **(T-E).** `braidNat (𝟙 X) f = triangleSlideE X Y Z W`. -/
theorem braidNat_triangle_eq_E (X Y Z W : B) :
    braidNat (𝟙 X) (assocInv Y Z W ≫ (braid Y Z ⊗ₘ 𝟙 W) ≫ assoc Z Y W ≫ (𝟙 Z ⊗ₘ braid Y W) ≫ assocInv Z W Y ≫ (braid Z W ⊗ₘ 𝟙 Y)) = triangleSlideE X Y Z W := by
  unfold triangleSlideE
  rw [braidNat_id_comp_weak X (assocInv Y Z W), braidNat_id_comp_weak X (braid Y Z ⊗ₘ 𝟙 W), braidNat_id_comp_weak X (assoc Z Y W),
    braidNat_id_comp_weak X (𝟙 Z ⊗ₘ braid Y W), braidNat_id_comp_weak X (assocInv Z W Y),
    braidNat_whiskerRight_eq_free X (braid Y Z) W, braidNat_whiskerLeft_eq_free X Z (braid Y W), braidNat_whiskerRight_eq_free X (braid Z W) Y,
    slideWhiskerRightFree_breen, slideWhiskerLeftFree_breen, slideWhiskerRightFree_breen]
  ext
  simp only [squarePaste, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeft_comp, Category.assoc]
  bicategory

/-- **(T-E′).** `braidNat (𝟙 X) g = triangleSlideE' X Y Z W`. -/
theorem braidNat_triangle_eq_E' (X Y Z W : B) :
    braidNat (𝟙 X) ((𝟙 Y ⊗ₘ braid Z W) ≫ assocInv Y W Z ≫ (braid Y W ⊗ₘ 𝟙 Z) ≫ assoc W Y Z ≫ (𝟙 W ⊗ₘ braid Y Z) ≫ assocInv W Z Y) = triangleSlideE' X Y Z W := by
  unfold triangleSlideE'
  rw [braidNat_id_comp_weak X (𝟙 Y ⊗ₘ braid Z W), braidNat_id_comp_weak X (assocInv Y W Z), braidNat_id_comp_weak X (braid Y W ⊗ₘ 𝟙 Z),
    braidNat_id_comp_weak X (assoc W Y Z), braidNat_id_comp_weak X (𝟙 W ⊗ₘ braid Y Z),
    braidNat_whiskerLeft_eq_free X Y (braid Z W), braidNat_whiskerRight_eq_free X (braid Y W) Z, braidNat_whiskerLeft_eq_free X W (braid Y Z),
    slideWhiskerLeftFree_breen, slideWhiskerRightFree_breen, slideWhiskerLeftFree_breen]
  ext
  simp only [squarePaste, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeft_comp, Category.assoc]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
