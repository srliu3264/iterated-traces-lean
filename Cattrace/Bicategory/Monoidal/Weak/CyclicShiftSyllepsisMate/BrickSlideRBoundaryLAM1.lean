import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4b2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT20b
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideRBoundaryLAK

/-!
# BRK-Bᵐ(LA), right strand — moves (part 1)

Brick for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02; CS's fit of 2026-12-02: the twin at the
lower argument lists, beside the lower brick). The right-strand twin of SU2's `BrickSlideBoundaryRAiM1` (md5 23faa3fc), generic in the letters: the boundary of
a right strand passing `Z ⊗ b` (the left-whiskered Breen slide) and then the slide across `a`. Every declaration is the letterwise mirror (BB's `cs/s3/gm.py`: objects reversed, `assoc ↔ assocInv`, `hexR ↔ hexS` and their variations `hexSVarFirst/Last ↔ hexRVarFirst/Last`, `hexRVar₁ ↔ hexSVar₁`, `braidNat f g ↦ braidNat gᵐ fᵐ`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`)
of SU2's declaration of the same place, statement and proof, at the same argument list (`slideBoundaryRAi… ↦ slideRBoundaryLA…`; the slides are the twins `slideRAssocInvNF`/`slideRAssocNF` of Region6f4b1ᵐ/b2ᵐ and
`slideRWhisker…FreeBreen` of Region6fT20bᵐ).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `slideBoundaryRAi_window₁` (BrickSlideBoundaryRAiM1), at the same arguments. -/
theorem slideRBoundaryLA_window₁ (X Y Z W : B) :
    𝟙 (assocInv X Z (W ⊗ Y) ≫ ((𝟙 X ⊗ₘ 𝟙 Z) ⊗ₘ braid W Y) ≫ assoc X Z (Y ⊗ W)) ⊗≫
      (assocInvNat (𝟙 X) (𝟙 Z) (braid W Y)).inv ▷ (assoc X Z (Y ⊗ W)) ⊗≫
      ((𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y))) ◁ ((assocCounit X Z (Y ⊗ W)).hom) ⊗≫
      𝟙 ((𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y))) = 𝟙 (assocInv X Z (W ⊗ Y) ≫ ((𝟙 X ⊗ₘ 𝟙 Z) ⊗ₘ braid W Y) ≫ assoc X Z (Y ⊗ W)) ⊗≫
      (assocInv X Z (W ⊗ Y)) ◁ ((assocNat (𝟙 X) (𝟙 Z) (braid W Y)).hom) ⊗≫
      (assocCounit X Z (W ⊗ Y)).hom ▷ ((𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y))) ⊗≫
      𝟙 ((𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y))) := by
  exact Cattrace.MonoidalBicategory.assocInvNat_inv_counit_eq_assocNat (braid W Y) (𝟙 Z) (𝟙 X)

/-- The letterwise mirror of `slideBoundaryRAi_moves₁` (BrickSlideBoundaryRAiM1), at the same arguments. -/
theorem slideRBoundaryLA_moves₁ (X Y Z W : B) :
    𝟙 (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ (𝟙 Z ⊗ₘ (braid W X ⊗ₘ 𝟙 Y)) ≫ (𝟙 Z ⊗ₘ assoc X W Y) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W)) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) ◁ ((tensorLeftIso₃₃ Z (hexS W Y X)).inv ▷ ((𝟙 Z ⊗ₘ assoc X W Y) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W))) ⊗≫
      (assoc Z (W ⊗ Y) X) ◁ ((whiskerLeftEquivCounit Z ((assocUnit W Y X).symm)).hom ▷ ((𝟙 Z ⊗ₘ braid (W ⊗ Y) X) ≫ (𝟙 Z ⊗ₘ assocInv X W Y) ≫ (𝟙 Z ⊗ₘ assoc X W Y) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X)) ◁ ((whiskerLeftEquivUnit Z ((assocCounit X W Y).symm)).inv ▷ ((𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X)) ◁ ((assocInvNat (𝟙 Z) (𝟙 X) (braid W Y)).hom ▷ ((braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X) ≫ assocInv Z X (W ⊗ Y)) ◁ ((whiskerNatRight (braidNat (𝟙 Z) (𝟙 X)) (braid W Y)).hom ▷ (assoc X Z (Y ⊗ W))) ⊗≫
      (assoc Z (W ⊗ Y) X) ◁ ((hexS Z (W ⊗ Y) X).inv ▷ (((𝟙 X ⊗ₘ 𝟙 Z) ⊗ₘ braid W Y) ≫ assoc X Z (Y ⊗ W))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X) ◁ ((assocInvNat (𝟙 X) (𝟙 Z) (braid W Y)).inv ▷ (assoc X Z (Y ⊗ W))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y))) ◁ ((assocCounit X Z (Y ⊗ W)).hom) ⊗≫
      (assocUnit Z (W ⊗ Y) X).inv ▷ (braid (Z ⊗ (W ⊗ Y)) X ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y))) ⊗≫
      (braid (Z ⊗ (W ⊗ Y)) X) ◁ ((whiskerLeftEquivUnit X ((assocCounit Z W Y).symm)).hom ▷ ((𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
      (assocUnit Z (W ⊗ Y) X).hom ▷ (braid (Z ⊗ (W ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv Z W Y) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y))) ⊗≫
      (assoc Z (W ⊗ Y) X) ◁ ((whiskerLeftEquivCounit Z ((assocUnit W Y X).symm)).inv ▷ (assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv Z W Y) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv Z W Y)) ◁ ((assocCounit X (Z ⊗ W) Y).inv ▷ ((𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv Z W Y) ≫ assocInv X (Z ⊗ W) Y) ◁ ((whiskerRightEquivUnit ((assocCounit X Z W).symm) Y).hom ▷ (assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X) ◁ ((pentRev X Z W Y).hom ▷ ((assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X)) ◁ ((hexS Z (W ⊗ Y) X).hom ▷ (assocInv (X ⊗ Z) W Y ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X) ≫ assocInv Z X (W ⊗ Y)) ◁ ((tensorIdRight (braid Z X) W Y).inv ▷ (assocInv (X ⊗ Z) W Y ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X) ≫ assocInv Z X (W ⊗ Y)) ◁ ((assocInvNat (braid Z X) (𝟙 W) (𝟙 Y)).hom ▷ ((assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X)) ◁ ((pentRev Z X W Y).inv ▷ (((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) ◁ ((tensorLeftIso₃₃ Z (hexS W Y X)).hom ▷ (assocInv Z (X ⊗ W) Y ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
      𝟙 (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ (𝟙 Z ⊗ₘ (braid W X ⊗ₘ 𝟙 Y)) ≫ assocInv Z (X ⊗ W) Y ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y))) =
      𝟙 (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ (𝟙 Z ⊗ₘ (braid W X ⊗ₘ 𝟙 Y)) ≫ (𝟙 Z ⊗ₘ assoc X W Y) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W)) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) ◁ ((tensorLeftIso₃₃ Z (hexS W Y X)).inv ▷ ((𝟙 Z ⊗ₘ assoc X W Y) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W))) ⊗≫
      (assoc Z (W ⊗ Y) X) ◁ ((whiskerLeftEquivCounit Z ((assocUnit W Y X).symm)).hom ▷ ((𝟙 Z ⊗ₘ braid (W ⊗ Y) X) ≫ (𝟙 Z ⊗ₘ assocInv X W Y) ≫ (𝟙 Z ⊗ₘ assoc X W Y) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X)) ◁ ((whiskerLeftEquivUnit Z ((assocCounit X W Y).symm)).inv ▷ ((𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X)) ◁ ((assocInvNat (𝟙 Z) (𝟙 X) (braid W Y)).hom ▷ ((braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X) ≫ assocInv Z X (W ⊗ Y)) ◁ ((whiskerNatRight (braidNat (𝟙 Z) (𝟙 X)) (braid W Y)).hom ▷ (assoc X Z (Y ⊗ W))) ⊗≫
      (assoc Z (W ⊗ Y) X) ◁ ((hexS Z (W ⊗ Y) X).inv ▷ (((𝟙 X ⊗ₘ 𝟙 Z) ⊗ₘ braid W Y) ≫ assoc X Z (Y ⊗ W))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ assocInv X Z (W ⊗ Y)) ◁ ((assocNat (𝟙 X) (𝟙 Z) (braid W Y)).hom) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X) ◁ ((assocCounit X Z (W ⊗ Y)).hom ▷ ((𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X) ◁ ((whiskerLeftEquivUnit X ((assocCounit Z W Y).symm)).hom ▷ ((𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
      (assoc Z (W ⊗ Y) X) ◁ ((whiskerLeftEquivCounit Z ((assocUnit W Y X).symm)).inv ▷ (assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv Z W Y) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv Z W Y)) ◁ ((assocCounit X (Z ⊗ W) Y).inv ▷ ((𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv Z W Y) ≫ assocInv X (Z ⊗ W) Y) ◁ ((whiskerRightEquivUnit ((assocCounit X Z W).symm) Y).hom ▷ (assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X) ◁ ((pentRev X Z W Y).hom ▷ ((assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X)) ◁ ((hexS Z (W ⊗ Y) X).hom ▷ (assocInv (X ⊗ Z) W Y ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X) ≫ assocInv Z X (W ⊗ Y)) ◁ ((tensorIdRight (braid Z X) W Y).inv ▷ (assocInv (X ⊗ Z) W Y ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X) ≫ assocInv Z X (W ⊗ Y)) ◁ ((assocInvNat (braid Z X) (𝟙 W) (𝟙 Y)).hom ▷ ((assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X)) ◁ ((pentRev Z X W Y).inv ▷ (((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) ◁ ((tensorLeftIso₃₃ Z (hexS W Y X)).hom ▷ (assocInv Z (X ⊗ W) Y ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
      𝟙 (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ (𝟙 Z ⊗ₘ (braid W X ⊗ₘ 𝟙 Y)) ≫ assocInv Z (X ⊗ W) Y ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y))) := by
  calc _ = 𝟙 (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ (𝟙 Z ⊗ₘ (braid W X ⊗ₘ 𝟙 Y)) ≫ (𝟙 Z ⊗ₘ assoc X W Y) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W)) ⊗≫
        (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) ◁ ((tensorLeftIso₃₃ Z (hexS W Y X)).inv ▷ ((𝟙 Z ⊗ₘ assoc X W Y) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W))) ⊗≫
        (assoc Z (W ⊗ Y) X) ◁ ((whiskerLeftEquivCounit Z ((assocUnit W Y X).symm)).hom ▷ ((𝟙 Z ⊗ₘ braid (W ⊗ Y) X) ≫ (𝟙 Z ⊗ₘ assocInv X W Y) ≫ (𝟙 Z ⊗ₘ assoc X W Y) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W))) ⊗≫
        (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X)) ◁ ((whiskerLeftEquivUnit Z ((assocCounit X W Y).symm)).inv ▷ ((𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W))) ⊗≫
        (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X)) ◁ ((assocInvNat (𝟙 Z) (𝟙 X) (braid W Y)).hom ▷ ((braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W))) ⊗≫
        (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X) ≫ assocInv Z X (W ⊗ Y)) ◁ ((whiskerNatRight (braidNat (𝟙 Z) (𝟙 X)) (braid W Y)).hom ▷ (assoc X Z (Y ⊗ W))) ⊗≫
        (assoc Z (W ⊗ Y) X) ◁ ((hexS Z (W ⊗ Y) X).inv ▷ (((𝟙 X ⊗ₘ 𝟙 Z) ⊗ₘ braid W Y) ≫ assoc X Z (Y ⊗ W))) ⊗≫
        (assoc Z (W ⊗ Y) X ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X) ◁ ((assocInvNat (𝟙 X) (𝟙 Z) (braid W Y)).inv ▷ (assoc X Z (Y ⊗ W))) ⊗≫
        (assoc Z (W ⊗ Y) X ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y))) ◁ ((assocCounit X Z (Y ⊗ W)).hom) ⊗≫
        ((assocUnit Z (W ⊗ Y) X).inv ▷ (braid (Z ⊗ (W ⊗ Y)) X) ▷ _ ≫ _ ◁ (whiskerLeftEquivUnit X ((assocCounit Z W Y).symm)).hom) ▷ ((𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y))) ⊗≫
        (assocUnit Z (W ⊗ Y) X).hom ▷ (braid (Z ⊗ (W ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv Z W Y) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y))) ⊗≫
        (assoc Z (W ⊗ Y) X) ◁ ((whiskerLeftEquivCounit Z ((assocUnit W Y X).symm)).inv ▷ (assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv Z W Y) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
        (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv Z W Y)) ◁ ((assocCounit X (Z ⊗ W) Y).inv ▷ ((𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
        (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv Z W Y) ≫ assocInv X (Z ⊗ W) Y) ◁ ((whiskerRightEquivUnit ((assocCounit X Z W).symm) Y).hom ▷ (assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
        (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X) ◁ ((pentRev X Z W Y).hom ▷ ((assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
        (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X)) ◁ ((hexS Z (W ⊗ Y) X).hom ▷ (assocInv (X ⊗ Z) W Y ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
        (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X) ≫ assocInv Z X (W ⊗ Y)) ◁ ((tensorIdRight (braid Z X) W Y).inv ▷ (assocInv (X ⊗ Z) W Y ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
        (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X) ≫ assocInv Z X (W ⊗ Y)) ◁ ((assocInvNat (braid Z X) (𝟙 W) (𝟙 Y)).hom ▷ ((assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
        (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X)) ◁ ((pentRev Z X W Y).inv ▷ (((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
        (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) ◁ ((tensorLeftIso₃₃ Z (hexS W Y X)).hom ▷ (assocInv Z (X ⊗ W) Y ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
        𝟙 (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ (𝟙 Z ⊗ₘ (braid W X ⊗ₘ 𝟙 Y)) ≫ assocInv Z (X ⊗ W) Y ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y))) := by bicategory
    _ = 𝟙 (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ (𝟙 Z ⊗ₘ (braid W X ⊗ₘ 𝟙 Y)) ≫ (𝟙 Z ⊗ₘ assoc X W Y) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W)) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) ◁ ((tensorLeftIso₃₃ Z (hexS W Y X)).inv ▷ ((𝟙 Z ⊗ₘ assoc X W Y) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W))) ⊗≫
          (assoc Z (W ⊗ Y) X) ◁ ((whiskerLeftEquivCounit Z ((assocUnit W Y X).symm)).hom ▷ ((𝟙 Z ⊗ₘ braid (W ⊗ Y) X) ≫ (𝟙 Z ⊗ₘ assocInv X W Y) ≫ (𝟙 Z ⊗ₘ assoc X W Y) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X)) ◁ ((whiskerLeftEquivUnit Z ((assocCounit X W Y).symm)).inv ▷ ((𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X)) ◁ ((assocInvNat (𝟙 Z) (𝟙 X) (braid W Y)).hom ▷ ((braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X) ≫ assocInv Z X (W ⊗ Y)) ◁ ((whiskerNatRight (braidNat (𝟙 Z) (𝟙 X)) (braid W Y)).hom ▷ (assoc X Z (Y ⊗ W))) ⊗≫
          (assoc Z (W ⊗ Y) X) ◁ ((hexS Z (W ⊗ Y) X).inv ▷ (((𝟙 X ⊗ₘ 𝟙 Z) ⊗ₘ braid W Y) ≫ assoc X Z (Y ⊗ W))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X) ◁ ((assocInvNat (𝟙 X) (𝟙 Z) (braid W Y)).inv ▷ (assoc X Z (Y ⊗ W))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y))) ◁ ((assocCounit X Z (Y ⊗ W)).hom) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X) ◁ ((whiskerLeftEquivUnit X ((assocCounit Z W Y).symm)).hom ▷ ((𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
          ((assocUnit Z (W ⊗ Y) X).inv ≫ (assocUnit Z (W ⊗ Y) X).hom) ▷ (braid (Z ⊗ (W ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv Z W Y) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y))) ⊗≫
          (assoc Z (W ⊗ Y) X) ◁ ((whiskerLeftEquivCounit Z ((assocUnit W Y X).symm)).inv ▷ (assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv Z W Y) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv Z W Y)) ◁ ((assocCounit X (Z ⊗ W) Y).inv ▷ ((𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv Z W Y) ≫ assocInv X (Z ⊗ W) Y) ◁ ((whiskerRightEquivUnit ((assocCounit X Z W).symm) Y).hom ▷ (assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X) ◁ ((pentRev X Z W Y).hom ▷ ((assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X)) ◁ ((hexS Z (W ⊗ Y) X).hom ▷ (assocInv (X ⊗ Z) W Y ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X) ≫ assocInv Z X (W ⊗ Y)) ◁ ((tensorIdRight (braid Z X) W Y).inv ▷ (assocInv (X ⊗ Z) W Y ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X) ≫ assocInv Z X (W ⊗ Y)) ◁ ((assocInvNat (braid Z X) (𝟙 W) (𝟙 Y)).hom ▷ ((assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X)) ◁ ((pentRev Z X W Y).inv ▷ (((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) ◁ ((tensorLeftIso₃₃ Z (hexS W Y X)).hom ▷ (assocInv Z (X ⊗ W) Y ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
          𝟙 (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ (𝟙 Z ⊗ₘ (braid W X ⊗ₘ 𝟙 Y)) ≫ assocInv Z (X ⊗ W) Y ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y))) := by
      conv_lhs => rw [← whisker_exchange]
      bicategory
    _ = 𝟙 (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ (𝟙 Z ⊗ₘ (braid W X ⊗ₘ 𝟙 Y)) ≫ (𝟙 Z ⊗ₘ assoc X W Y) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W)) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) ◁ ((tensorLeftIso₃₃ Z (hexS W Y X)).inv ▷ ((𝟙 Z ⊗ₘ assoc X W Y) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W))) ⊗≫
          (assoc Z (W ⊗ Y) X) ◁ ((whiskerLeftEquivCounit Z ((assocUnit W Y X).symm)).hom ▷ ((𝟙 Z ⊗ₘ braid (W ⊗ Y) X) ≫ (𝟙 Z ⊗ₘ assocInv X W Y) ≫ (𝟙 Z ⊗ₘ assoc X W Y) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X)) ◁ ((whiskerLeftEquivUnit Z ((assocCounit X W Y).symm)).inv ▷ ((𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X)) ◁ ((assocInvNat (𝟙 Z) (𝟙 X) (braid W Y)).hom ▷ ((braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X) ≫ assocInv Z X (W ⊗ Y)) ◁ ((whiskerNatRight (braidNat (𝟙 Z) (𝟙 X)) (braid W Y)).hom ▷ (assoc X Z (Y ⊗ W))) ⊗≫
          (assoc Z (W ⊗ Y) X) ◁ ((hexS Z (W ⊗ Y) X).inv ▷ (((𝟙 X ⊗ₘ 𝟙 Z) ⊗ₘ braid W Y) ≫ assoc X Z (Y ⊗ W))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X) ◁ ((𝟙 (assocInv X Z (W ⊗ Y) ≫ ((𝟙 X ⊗ₘ 𝟙 Z) ⊗ₘ braid W Y) ≫ assoc X Z (Y ⊗ W)) ⊗≫ (assocInvNat (𝟙 X) (𝟙 Z) (braid W Y)).inv ▷ (assoc X Z (Y ⊗ W)) ⊗≫ ((𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y))) ◁ ((assocCounit X Z (Y ⊗ W)).hom) ⊗≫ 𝟙 ((𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y))))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X) ◁ ((whiskerLeftEquivUnit X ((assocCounit Z W Y).symm)).hom ▷ ((𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
          (assoc Z (W ⊗ Y) X) ◁ ((whiskerLeftEquivCounit Z ((assocUnit W Y X).symm)).inv ▷ (assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv Z W Y) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv Z W Y)) ◁ ((assocCounit X (Z ⊗ W) Y).inv ▷ ((𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv Z W Y) ≫ assocInv X (Z ⊗ W) Y) ◁ ((whiskerRightEquivUnit ((assocCounit X Z W).symm) Y).hom ▷ (assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X) ◁ ((pentRev X Z W Y).hom ▷ ((assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X)) ◁ ((hexS Z (W ⊗ Y) X).hom ▷ (assocInv (X ⊗ Z) W Y ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X) ≫ assocInv Z X (W ⊗ Y)) ◁ ((tensorIdRight (braid Z X) W Y).inv ▷ (assocInv (X ⊗ Z) W Y ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X) ≫ assocInv Z X (W ⊗ Y)) ◁ ((assocInvNat (braid Z X) (𝟙 W) (𝟙 Y)).hom ▷ ((assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X)) ◁ ((pentRev Z X W Y).inv ▷ (((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) ◁ ((tensorLeftIso₃₃ Z (hexS W Y X)).hom ▷ (assocInv Z (X ⊗ W) Y ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
          𝟙 (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ (𝟙 Z ⊗ₘ (braid W X ⊗ₘ 𝟙 Y)) ≫ assocInv Z (X ⊗ W) Y ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y))) := by
      conv_lhs => rw [Iso.inv_hom_id]
      bicategory
    _ = _ := by
      conv_lhs => rw [slideRBoundaryLA_window₁ X Y Z W]
      bicategory

/-- The letterwise mirror of `slideBoundaryRAi_moves₂` (BrickSlideBoundaryRAiM1), at the same arguments. -/
theorem slideRBoundaryLA_moves₂ (X Y Z W : B) :
    𝟙 (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ (𝟙 Z ⊗ₘ (braid W X ⊗ₘ 𝟙 Y)) ≫ (𝟙 Z ⊗ₘ assoc X W Y) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W)) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) ◁ ((tensorLeftIso₃₃ Z (hexS W Y X)).inv ▷ ((𝟙 Z ⊗ₘ assoc X W Y) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W))) ⊗≫
      (assoc Z (W ⊗ Y) X) ◁ ((whiskerLeftEquivCounit Z ((assocUnit W Y X).symm)).hom ▷ ((𝟙 Z ⊗ₘ braid (W ⊗ Y) X) ≫ (𝟙 Z ⊗ₘ assocInv X W Y) ≫ (𝟙 Z ⊗ₘ assoc X W Y) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X)) ◁ ((whiskerLeftEquivUnit Z ((assocCounit X W Y).symm)).inv ▷ ((𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X)) ◁ ((assocInvNat (𝟙 Z) (𝟙 X) (braid W Y)).hom ▷ ((braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X) ≫ assocInv Z X (W ⊗ Y)) ◁ ((whiskerNatRight (braidNat (𝟙 Z) (𝟙 X)) (braid W Y)).hom ▷ (assoc X Z (Y ⊗ W))) ⊗≫
      (assoc Z (W ⊗ Y) X) ◁ ((hexS Z (W ⊗ Y) X).inv ▷ (((𝟙 X ⊗ₘ 𝟙 Z) ⊗ₘ braid W Y) ≫ assoc X Z (Y ⊗ W))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ assocInv X Z (W ⊗ Y)) ◁ ((assocNat (𝟙 X) (𝟙 Z) (braid W Y)).hom) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X) ◁ ((assocCounit X Z (W ⊗ Y)).hom ▷ ((𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X) ◁ ((whiskerLeftEquivUnit X ((assocCounit Z W Y).symm)).hom ▷ ((𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
      (assoc Z (W ⊗ Y) X) ◁ ((whiskerLeftEquivCounit Z ((assocUnit W Y X).symm)).inv ▷ (assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv Z W Y) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv Z W Y)) ◁ ((assocCounit X (Z ⊗ W) Y).inv ▷ ((𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv Z W Y) ≫ assocInv X (Z ⊗ W) Y) ◁ ((whiskerRightEquivUnit ((assocCounit X Z W).symm) Y).hom ▷ (assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X) ◁ ((pentRev X Z W Y).hom ▷ ((assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X)) ◁ ((hexS Z (W ⊗ Y) X).hom ▷ (assocInv (X ⊗ Z) W Y ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X) ≫ assocInv Z X (W ⊗ Y)) ◁ ((tensorIdRight (braid Z X) W Y).inv ▷ (assocInv (X ⊗ Z) W Y ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X) ≫ assocInv Z X (W ⊗ Y)) ◁ ((assocInvNat (braid Z X) (𝟙 W) (𝟙 Y)).hom ▷ ((assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X)) ◁ ((pentRev Z X W Y).inv ▷ (((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) ◁ ((tensorLeftIso₃₃ Z (hexS W Y X)).hom ▷ (assocInv Z (X ⊗ W) Y ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
      𝟙 (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ (𝟙 Z ⊗ₘ (braid W X ⊗ₘ 𝟙 Y)) ≫ assocInv Z (X ⊗ W) Y ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y))) =
      𝟙 (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ (𝟙 Z ⊗ₘ (braid W X ⊗ₘ 𝟙 Y)) ≫ (𝟙 Z ⊗ₘ assoc X W Y) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W)) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) ◁ ((tensorLeftIso₃₃ Z (hexS W Y X)).inv ▷ ((𝟙 Z ⊗ₘ assoc X W Y) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W))) ⊗≫
      (assoc Z (W ⊗ Y) X) ◁ ((whiskerLeftEquivCounit Z ((assocUnit W Y X).symm)).hom ▷ ((𝟙 Z ⊗ₘ braid (W ⊗ Y) X) ≫ (𝟙 Z ⊗ₘ assocInv X W Y) ≫ (𝟙 Z ⊗ₘ assoc X W Y) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X)) ◁ ((whiskerLeftEquivUnit Z ((assocCounit X W Y).symm)).inv ▷ ((𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X)) ◁ ((assocInvNat (𝟙 Z) (𝟙 X) (braid W Y)).hom ▷ ((braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X) ≫ assocInv Z X (W ⊗ Y)) ◁ ((whiskerNatRight (braidNat (𝟙 Z) (𝟙 X)) (braid W Y)).hom ▷ (assoc X Z (Y ⊗ W))) ⊗≫
      (assoc Z (W ⊗ Y) X) ◁ ((hexS Z (W ⊗ Y) X).inv ▷ (((𝟙 X ⊗ₘ 𝟙 Z) ⊗ₘ braid W Y) ≫ assoc X Z (Y ⊗ W))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ assocInv X Z (W ⊗ Y)) ◁ ((assocNat (𝟙 X) (𝟙 Z) (braid W Y)).hom) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ assocInv X Z (W ⊗ Y) ≫ assoc X Z (W ⊗ Y)) ◁ ((whiskerLeftEquivUnit X ((assocCounit Z W Y).symm)).hom ▷ ((𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
      (assoc Z (W ⊗ Y) X) ◁ ((whiskerLeftEquivCounit Z ((assocUnit W Y X).symm)).inv ▷ (assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ assocInv X Z (W ⊗ Y) ≫ assoc X Z (W ⊗ Y) ≫ (𝟙 X ⊗ₘ assocInv Z W Y) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ assocInv X Z (W ⊗ Y) ≫ assoc X Z (W ⊗ Y) ≫ (𝟙 X ⊗ₘ assocInv Z W Y)) ◁ ((assocCounit X (Z ⊗ W) Y).inv ▷ ((𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ assocInv X Z (W ⊗ Y) ≫ assoc X Z (W ⊗ Y) ≫ (𝟙 X ⊗ₘ assocInv Z W Y) ≫ assocInv X (Z ⊗ W) Y) ◁ ((whiskerRightEquivUnit ((assocCounit X Z W).symm) Y).hom ▷ (assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ assocInv X Z (W ⊗ Y) ≫ assoc X Z (W ⊗ Y)) ◁ ((pentRev X Z W Y).hom ▷ ((assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X) ◁ ((assocCounit X Z (W ⊗ Y)).hom ▷ (assocInv X Z (W ⊗ Y) ≫ assocInv (X ⊗ Z) W Y ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X)) ◁ ((hexS Z (W ⊗ Y) X).hom ▷ (assocInv (X ⊗ Z) W Y ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X) ≫ assocInv Z X (W ⊗ Y)) ◁ ((tensorIdRight (braid Z X) W Y).inv ▷ (assocInv (X ⊗ Z) W Y ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X) ≫ assocInv Z X (W ⊗ Y)) ◁ ((assocInvNat (braid Z X) (𝟙 W) (𝟙 Y)).hom ▷ ((assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X)) ◁ ((pentRev Z X W Y).inv ▷ (((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
      (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) ◁ ((tensorLeftIso₃₃ Z (hexS W Y X)).hom ▷ (assocInv Z (X ⊗ W) Y ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
      𝟙 (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ (𝟙 Z ⊗ₘ (braid W X ⊗ₘ 𝟙 Y)) ≫ assocInv Z (X ⊗ W) Y ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y))) := by
  calc _ = 𝟙 (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ (𝟙 Z ⊗ₘ (braid W X ⊗ₘ 𝟙 Y)) ≫ (𝟙 Z ⊗ₘ assoc X W Y) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W)) ⊗≫
        (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) ◁ ((tensorLeftIso₃₃ Z (hexS W Y X)).inv ▷ ((𝟙 Z ⊗ₘ assoc X W Y) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W))) ⊗≫
        (assoc Z (W ⊗ Y) X) ◁ ((whiskerLeftEquivCounit Z ((assocUnit W Y X).symm)).hom ▷ ((𝟙 Z ⊗ₘ braid (W ⊗ Y) X) ≫ (𝟙 Z ⊗ₘ assocInv X W Y) ≫ (𝟙 Z ⊗ₘ assoc X W Y) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W))) ⊗≫
        (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X)) ◁ ((whiskerLeftEquivUnit Z ((assocCounit X W Y).symm)).inv ▷ ((𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W))) ⊗≫
        (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X)) ◁ ((assocInvNat (𝟙 Z) (𝟙 X) (braid W Y)).hom ▷ ((braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W))) ⊗≫
        (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X) ≫ assocInv Z X (W ⊗ Y)) ◁ ((whiskerNatRight (braidNat (𝟙 Z) (𝟙 X)) (braid W Y)).hom ▷ (assoc X Z (Y ⊗ W))) ⊗≫
        (assoc Z (W ⊗ Y) X) ◁ ((hexS Z (W ⊗ Y) X).inv ▷ (((𝟙 X ⊗ₘ 𝟙 Z) ⊗ₘ braid W Y) ≫ assoc X Z (Y ⊗ W))) ⊗≫
        (assoc Z (W ⊗ Y) X ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ assocInv X Z (W ⊗ Y)) ◁ ((assocNat (𝟙 X) (𝟙 Z) (braid W Y)).hom) ⊗≫
        (assoc Z (W ⊗ Y) X ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X) ◁ (((assocCounit X Z (W ⊗ Y)).hom ▷ _ ≫ _ ◁ (whiskerLeftEquivUnit X ((assocCounit Z W Y).symm)).hom) ▷ ((𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
        (assoc Z (W ⊗ Y) X) ◁ ((whiskerLeftEquivCounit Z ((assocUnit W Y X).symm)).inv ▷ (assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv Z W Y) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
        (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv Z W Y)) ◁ ((assocCounit X (Z ⊗ W) Y).inv ▷ ((𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
        (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv Z W Y) ≫ assocInv X (Z ⊗ W) Y) ◁ ((whiskerRightEquivUnit ((assocCounit X Z W).symm) Y).hom ▷ (assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
        (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X) ◁ ((pentRev X Z W Y).hom ▷ ((assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
        (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X)) ◁ ((hexS Z (W ⊗ Y) X).hom ▷ (assocInv (X ⊗ Z) W Y ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
        (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X) ≫ assocInv Z X (W ⊗ Y)) ◁ ((tensorIdRight (braid Z X) W Y).inv ▷ (assocInv (X ⊗ Z) W Y ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
        (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X) ≫ assocInv Z X (W ⊗ Y)) ◁ ((assocInvNat (braid Z X) (𝟙 W) (𝟙 Y)).hom ▷ ((assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
        (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X)) ◁ ((pentRev Z X W Y).inv ▷ (((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
        (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) ◁ ((tensorLeftIso₃₃ Z (hexS W Y X)).hom ▷ (assocInv Z (X ⊗ W) Y ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
        𝟙 (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ (𝟙 Z ⊗ₘ (braid W X ⊗ₘ 𝟙 Y)) ≫ assocInv Z (X ⊗ W) Y ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y))) := by bicategory
    _ = 𝟙 (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ (𝟙 Z ⊗ₘ (braid W X ⊗ₘ 𝟙 Y)) ≫ (𝟙 Z ⊗ₘ assoc X W Y) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W)) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) ◁ ((tensorLeftIso₃₃ Z (hexS W Y X)).inv ▷ ((𝟙 Z ⊗ₘ assoc X W Y) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W))) ⊗≫
          (assoc Z (W ⊗ Y) X) ◁ ((whiskerLeftEquivCounit Z ((assocUnit W Y X).symm)).hom ▷ ((𝟙 Z ⊗ₘ braid (W ⊗ Y) X) ≫ (𝟙 Z ⊗ₘ assocInv X W Y) ≫ (𝟙 Z ⊗ₘ assoc X W Y) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X)) ◁ ((whiskerLeftEquivUnit Z ((assocCounit X W Y).symm)).inv ▷ ((𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X)) ◁ ((assocInvNat (𝟙 Z) (𝟙 X) (braid W Y)).hom ▷ ((braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X) ≫ assocInv Z X (W ⊗ Y)) ◁ ((whiskerNatRight (braidNat (𝟙 Z) (𝟙 X)) (braid W Y)).hom ▷ (assoc X Z (Y ⊗ W))) ⊗≫
          (assoc Z (W ⊗ Y) X) ◁ ((hexS Z (W ⊗ Y) X).inv ▷ (((𝟙 X ⊗ₘ 𝟙 Z) ⊗ₘ braid W Y) ≫ assoc X Z (Y ⊗ W))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ assocInv X Z (W ⊗ Y)) ◁ ((assocNat (𝟙 X) (𝟙 Z) (braid W Y)).hom) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ assocInv X Z (W ⊗ Y) ≫ assoc X Z (W ⊗ Y)) ◁ ((whiskerLeftEquivUnit X ((assocCounit Z W Y).symm)).hom ▷ ((𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
          (assoc Z (W ⊗ Y) X) ◁ ((_ ◁ (assocCounit X Z (W ⊗ Y)).hom ≫ (whiskerLeftEquivCounit Z ((assocUnit W Y X).symm)).inv ▷ (assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X) ▷ _) ▷ ((𝟙 X ⊗ₘ assocInv Z W Y) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv Z W Y)) ◁ ((assocCounit X (Z ⊗ W) Y).inv ▷ ((𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv Z W Y) ≫ assocInv X (Z ⊗ W) Y) ◁ ((whiskerRightEquivUnit ((assocCounit X Z W).symm) Y).hom ▷ (assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X) ◁ ((pentRev X Z W Y).hom ▷ ((assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X)) ◁ ((hexS Z (W ⊗ Y) X).hom ▷ (assocInv (X ⊗ Z) W Y ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X) ≫ assocInv Z X (W ⊗ Y)) ◁ ((tensorIdRight (braid Z X) W Y).inv ▷ (assocInv (X ⊗ Z) W Y ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X) ≫ assocInv Z X (W ⊗ Y)) ◁ ((assocInvNat (braid Z X) (𝟙 W) (𝟙 Y)).hom ▷ ((assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X)) ◁ ((pentRev Z X W Y).inv ▷ (((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) ◁ ((tensorLeftIso₃₃ Z (hexS W Y X)).hom ▷ (assocInv Z (X ⊗ W) Y ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
          𝟙 (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ (𝟙 Z ⊗ₘ (braid W X ⊗ₘ 𝟙 Y)) ≫ assocInv Z (X ⊗ W) Y ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y))) := by
      conv_lhs => rw [← whisker_exchange]
      bicategory
    _ = 𝟙 (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ (𝟙 Z ⊗ₘ (braid W X ⊗ₘ 𝟙 Y)) ≫ (𝟙 Z ⊗ₘ assoc X W Y) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W)) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) ◁ ((tensorLeftIso₃₃ Z (hexS W Y X)).inv ▷ ((𝟙 Z ⊗ₘ assoc X W Y) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W))) ⊗≫
          (assoc Z (W ⊗ Y) X) ◁ ((whiskerLeftEquivCounit Z ((assocUnit W Y X).symm)).hom ▷ ((𝟙 Z ⊗ₘ braid (W ⊗ Y) X) ≫ (𝟙 Z ⊗ₘ assocInv X W Y) ≫ (𝟙 Z ⊗ₘ assoc X W Y) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X)) ◁ ((whiskerLeftEquivUnit Z ((assocCounit X W Y).symm)).inv ▷ ((𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X)) ◁ ((assocInvNat (𝟙 Z) (𝟙 X) (braid W Y)).hom ▷ ((braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X) ≫ assocInv Z X (W ⊗ Y)) ◁ ((whiskerNatRight (braidNat (𝟙 Z) (𝟙 X)) (braid W Y)).hom ▷ (assoc X Z (Y ⊗ W))) ⊗≫
          (assoc Z (W ⊗ Y) X) ◁ ((hexS Z (W ⊗ Y) X).inv ▷ (((𝟙 X ⊗ₘ 𝟙 Z) ⊗ₘ braid W Y) ≫ assoc X Z (Y ⊗ W))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ assocInv X Z (W ⊗ Y)) ◁ ((assocNat (𝟙 X) (𝟙 Z) (braid W Y)).hom) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ assocInv X Z (W ⊗ Y) ≫ assoc X Z (W ⊗ Y)) ◁ ((whiskerLeftEquivUnit X ((assocCounit Z W Y).symm)).hom ▷ ((𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
          (assoc Z (W ⊗ Y) X) ◁ ((whiskerLeftEquivCounit Z ((assocUnit W Y X).symm)).inv ▷ (assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ assocInv X Z (W ⊗ Y) ≫ assoc X Z (W ⊗ Y) ≫ (𝟙 X ⊗ₘ assocInv Z W Y) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X) ◁ (((assocCounit X Z (W ⊗ Y)).hom ▷ _ ≫ _ ◁ (𝟙 ((𝟙 X ⊗ₘ assocInv Z W Y)) ⊗≫ ((𝟙 X ⊗ₘ assocInv Z W Y)) ◁ ((assocCounit X (Z ⊗ W) Y).inv) ⊗≫ ((𝟙 X ⊗ₘ assocInv Z W Y) ≫ assocInv X (Z ⊗ W) Y) ◁ ((whiskerRightEquivUnit ((assocCounit X Z W).symm) Y).hom ▷ (assoc X (Z ⊗ W) Y)) ⊗≫ (pentRev X Z W Y).hom ▷ ((assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y) ⊗≫ 𝟙 (assocInv X Z (W ⊗ Y) ≫ assocInv (X ⊗ Z) W Y ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y))) ▷ ((𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X)) ◁ ((hexS Z (W ⊗ Y) X).hom ▷ (assocInv (X ⊗ Z) W Y ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X) ≫ assocInv Z X (W ⊗ Y)) ◁ ((tensorIdRight (braid Z X) W Y).inv ▷ (assocInv (X ⊗ Z) W Y ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X) ≫ assocInv Z X (W ⊗ Y)) ◁ ((assocInvNat (braid Z X) (𝟙 W) (𝟙 Y)).hom ▷ ((assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X)) ◁ ((pentRev Z X W Y).inv ▷ (((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
          (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) ◁ ((tensorLeftIso₃₃ Z (hexS W Y X)).hom ▷ (assocInv Z (X ⊗ W) Y ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)))) ⊗≫
          𝟙 (assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ (𝟙 Z ⊗ₘ (braid W X ⊗ₘ 𝟙 Y)) ≫ assocInv Z (X ⊗ W) Y ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y))) := by
      conv_lhs => rw [whisker_exchange]
      bicategory
    _ = _ := by
      conv_lhs => rw [← whisker_exchange]
      bicategory

end BraidedMonoidalBicategory
end Cattrace

