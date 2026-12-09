import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4b6h

/-!
# Region 6f₄b₇g: the boundary c5 | c6 of the slide block — its cells in the block's word

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand SU2, 2026-12-02; Stage 3 M-half (A), Region6f4b, normal form of `Λ_R`).
The second Breen slide (of `Y ⊗ b_{Z,W}`) splits around its Yang–Baxter, opened by YB-L: `slideFlatC6 = C6head ≪⊗≫ C6yb ≪⊗≫ C6tail`;
`slideBnd56 = C5tail ≪⊗≫ C6head` is the boundary c5 | c6 in the block's word and `slideBnd56NF` its normal form (eleven cells: BRK-A's faces
6, 9a, 9b of the slide across `a•`, the last variations of `π_{Y,X,W,Z}` and `π⁻¹_{X,Y,W,Z}`, the unit removals `u2⁻¹ u1⁻¹`, `m3`, the re-mated
`a•`-square `assocInvNat (𝟙 X) (𝟙 Y) (braid Z W)`, the far move and the `a`-square `j3 j4` of the Breen slide). The equation
`slideBnd56_eq_NF` is in Region6f4b₇h.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `C6head`: the second Breen slide up to the opening of its Yang–Baxter (`l1 l2`, the `a`-square, `(hexR X Y (W ⊗ Z))⁻¹`, the far
move, the `a`-square, `hexRVar₁TensorLeft Y X W Z`). -/
def slideC6Head (X Y Z W : B) : (𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ braid X (Y ⊗ (W ⊗ Z)) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X) ≅ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W)) ≫ (𝟙 Y ⊗ₘ assocInv X W Z) ≫ (𝟙 Y ⊗ₘ (braid X W ⊗ₘ 𝟙 Z)) ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W)) (whiskerRightIso ((assocCounit X Y (Z ⊗ W)).symm) ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ braid X (Y ⊗ (W ⊗ Z)) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ braid X (Y ⊗ (W ⊗ Z))) (whiskerRightIso (assocUnit Y (W ⊗ Z) X) ((assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) (whiskerRightIso ((assocNat (𝟙 X) (𝟙 Y) (braid Z W)).symm) (braid X (Y ⊗ (W ⊗ Z)) ≫ assoc Y (W ⊗ Z) X ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ braid Z W)) (whiskerRightIso (((hexR X Y (W ⊗ Z)).symm).symm) (assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) (whiskerRightIso (whiskerNatRight (braidNat (𝟙 X) (𝟙 Y)) (braid Z W)) (assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W))) (whiskerRightIso (assocNat (𝟙 Y) (𝟙 X) (braid Z W)) ((𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W)) ≫ (𝟙 Y ⊗ₘ braid X (W ⊗ Z))) (whiskerRightIso (whiskerLeftEquivUnit Y (assocUnit W Z X)) (assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W))) (whiskerRightIso ((whiskerLeftEquivCounit Y (assocCounit X W Z)).symm) ((𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W)) ≫ (𝟙 Y ⊗ₘ assocInv X W Z)) (whiskerRightIso (((tensorLeftIso₃₃ Y (hexR X W Z)).symm).symm) ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    Iso.refl _

/-- The Yang–Baxter of the second Breen slide, under `Y ⊗ −`. -/
def slideC6Yb (X Y Z W : B) : (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W)) ≫ (𝟙 Y ⊗ₘ assocInv X W Z) ≫ (𝟙 Y ⊗ₘ (braid X W ⊗ₘ 𝟙 Z)) ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X) ≅ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ (𝟙 Y ⊗ₘ (braid Z W ⊗ₘ 𝟙 X)) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W)) (whiskerRightIso (tensorLeftIso₆₆ Y (breenFramedIsoMirror X Z W).symm) (assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    Iso.refl _

/-- `C6tail`: the closing of the Yang–Baxter, the closing hexagon, the last `a`-square and the unit removals of the second Breen slide. -/
def slideC6Tail (X Y Z W : B) : (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ (𝟙 Y ⊗ₘ (braid Z W ⊗ₘ 𝟙 X)) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X) ≅ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W)) (whiskerRightIso ((tensorLeftIso₃₃ Y (hexR X Z W)).symm) ((𝟙 Y ⊗ₘ assocInv Z W X) ≫ (𝟙 Y ⊗ₘ (braid Z W ⊗ₘ 𝟙 X)) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W)) (whiskerRightIso (whiskerLeftEquivCounit Y (assocCounit X Z W)) ((𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ (𝟙 Y ⊗ₘ (braid Z W ⊗ₘ 𝟙 X)) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ braid X (Z ⊗ W))) (whiskerRightIso ((whiskerLeftEquivUnit Y (assocUnit Z W X)).symm) ((𝟙 Y ⊗ₘ (braid Z W ⊗ₘ 𝟙 X)) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) (whiskerRightIso ((hexR X Y (Z ⊗ W)).symm) ((𝟙 Y ⊗ₘ (braid Z W ⊗ₘ 𝟙 X)) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ assoc X Y (Z ⊗ W) ≫ braid X (Y ⊗ (Z ⊗ W))) (whiskerRightIso ((assocNat (𝟙 Y) (braid Z W) (𝟙 X)).symm) (assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ assoc X Y (Z ⊗ W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X)) (whiskerRightIso ((assocUnit Y (W ⊗ Z) X).symm) ((assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W)) (whiskerRightIso (((assocCounit X Y (Z ⊗ W)).symm).symm) (braid X (Y ⊗ (Z ⊗ W)) ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- The second Breen slide splits around its Yang–Baxter, opened by YB-L. -/
theorem slideFlatC6_split (X Y Z W : B) : slideFlatC6 X Y Z W =
    (Iso.refl _ ≪⊗≫ slideC6Head X Y Z W ≪⊗≫ slideC6Yb X Y Z W ≪⊗≫ slideC6Tail X Y Z W ≪⊗≫ Iso.refl _ :
      ((𝟙 X ⊗ₘ assoc Y Z W)) ≫ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ braid X (Y ⊗ (W ⊗ Z))) ≫ ((assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≅
      ((𝟙 X ⊗ₘ assoc Y Z W)) ≫ ((braid X (Y ⊗ (Z ⊗ W)) ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X)) ≫ ((assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X)))) := by
  simp only [slideFlatC6]
  rw [whiskerNatLeft_braidNatSndViaBreen_eq]
  unfold slideC6Head slideC6Yb slideC6Tail hexRVar₁TensorLeft varSrcLast varSrcFirst
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso,
    Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  bicategory

/-- The boundary c5 | c6 in the block's word: `C5tail`, `C6head`. -/
def slideBnd56 (X Y Z W : B) : (𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X) ≅ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W)) ≫ (𝟙 Y ⊗ₘ assocInv X W Z) ≫ (𝟙 Y ⊗ₘ (braid X W ⊗ₘ 𝟙 Z)) ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X) :=
  Iso.refl _ ≪⊗≫ slideC5Tail X Y Z W ≪⊗≫ slideC6Head X Y Z W ≪⊗≫ Iso.refl _

/-- The normal form of the boundary c5 | c6 in the block's word: eleven cells, the two hexagon pairs and the two unit pairs cancelled. -/
def slideBnd56NF (X Y Z W : B) : (𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X) ≅ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W)) ≫ (𝟙 Y ⊗ₘ assocInv X W Z) ≫ (𝟙 Y ⊗ₘ (braid X W ⊗ₘ 𝟙 Z)) ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z)) (whiskerRightIso (assocNat (𝟙 Y) (braid X W) (𝟙 Z)) ((𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z)) (whiskerRightIso (varSrcLast (whiskerLeftEquivUnit Y (assocUnit X W Z)) ((α_ (assoc Y X W ⊗ₘ 𝟙 Z) (assoc Y (X ⊗ W) Z) (𝟙 Y ⊗ₘ assoc X W Z)) ≪≫ pentagonator Y X W Z)) ((𝟙 Y ⊗ₘ (braid X W ⊗ₘ 𝟙 Z)) ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) (whiskerRightIso (assocNat (braid X Y) (𝟙 W) (𝟙 Z)) (assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ assocInv X W Z) ≫ (𝟙 Y ⊗ₘ (braid X W ⊗ₘ 𝟙 Z)) ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ assoc (X ⊗ Y) W Z) (whiskerRightIso (tensorIdRight (braid X Y) W Z) (assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ assocInv X W Z) ≫ (𝟙 Y ⊗ₘ (braid X W ⊗ₘ 𝟙 Z)) ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) (whiskerRightIso (varSrcLast (assocUnit X Y (W ⊗ Z)) ((pentagonator X Y W Z).symm)) ((braid X Y ⊗ₘ 𝟙 (W ⊗ Z)) ≫ assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ assocInv X W Z) ≫ (𝟙 Y ⊗ₘ (braid X W ⊗ₘ 𝟙 Z)) ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z) (whiskerRightIso (((whiskerRightEquivCounit (assocCounit X Y W) Z).symm).symm) (assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ assocInv X Y (W ⊗ Z) ≫ (braid X Y ⊗ₘ 𝟙 (W ⊗ Z)) ≫ assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ assocInv X W Z) ≫ (𝟙 Y ⊗ₘ (braid X W ⊗ₘ 𝟙 Z)) ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z)) (whiskerRightIso (((assocCounit X (Y ⊗ W) Z).symm).symm) ((𝟙 X ⊗ₘ assoc Y W Z) ≫ assocInv X Y (W ⊗ Z) ≫ (braid X Y ⊗ₘ 𝟙 (W ⊗ Z)) ≫ assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ assocInv X W Z) ≫ (𝟙 Y ⊗ₘ (braid X W ⊗ₘ 𝟙 Z)) ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W))) (whiskerRightIso (whiskerLeftEquivCounit X (assocCounit Y W Z)) (assocInv X Y (W ⊗ Z) ≫ (braid X Y ⊗ₘ 𝟙 (W ⊗ Z)) ≫ assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ assocInv X W Z) ≫ (𝟙 Y ⊗ₘ (braid X W ⊗ₘ 𝟙 Z)) ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W)) (whiskerRightIso (assocInvNat (𝟙 X) (𝟙 Y) (braid Z W)) ((braid X Y ⊗ₘ 𝟙 (W ⊗ Z)) ≫ assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ assocInv X W Z) ≫ (𝟙 Y ⊗ₘ (braid X W ⊗ₘ 𝟙 Z)) ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) (whiskerRightIso (whiskerNatRight (braidNat (𝟙 X) (𝟙 Y)) (braid Z W)) (assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ assocInv X W Z) ≫ (𝟙 Y ⊗ₘ (braid X W ⊗ₘ 𝟙 Z)) ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W))) (whiskerRightIso (assocNat (𝟙 Y) (𝟙 X) (braid Z W)) ((𝟙 Y ⊗ₘ assocInv X W Z) ≫ (𝟙 Y ⊗ₘ (braid X W ⊗ₘ 𝟙 Z)) ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
