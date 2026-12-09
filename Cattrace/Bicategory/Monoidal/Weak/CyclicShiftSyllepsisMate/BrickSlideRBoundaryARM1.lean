import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4b2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT20b
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4b5k
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideRBoundaryARK

/-!
# BRK-Bᵐ(AR), right strand — moves (part 1)

Brick for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02; CS's fit of 2026-12-02: the twin at the
lower argument lists, beside the lower brick). The right-strand twin of SU2's `BrickSlideBoundaryAiLM1` (md5 a30293a3), generic in the letters: the boundary of
a right strand passing the slide across `a` and then `b ⊗ Z` (the right-whiskered Breen slide). Every declaration is the letterwise mirror (BB's `cs/s3/gm.py`: objects reversed, `assoc ↔ assocInv`, `hexR ↔ hexS` and their variations `hexSVarFirst/Last ↔ hexRVarFirst/Last`, `hexRVar₁ ↔ hexSVar₁`, `braidNat f g ↦ braidNat gᵐ fᵐ`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`)
of SU2's declaration of the same place, statement and proof, at the same argument list (`slideBoundaryAiL… ↦ slideRBoundaryAR…`; the slides are the twins `slideRAssocInvNF`/`slideRAssocNF` of Region6f4b1ᵐ/b2ᵐ and
`slideRWhisker…FreeBreen` of Region6fT20bᵐ).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `slideBoundaryAiL_window₁` (BrickSlideBoundaryAiLM1), at the same arguments. -/
theorem slideRBoundaryAR_window₁ (X Y Z W : B) :
    𝟙 (assocInv Z W (Y ⊗ X) ≫ assocInv (Z ⊗ W) Y X) ⊗≫
      (pentRev Z W Y X).inv ⊗≫ 𝟙 ((𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X)) =
      𝟙 (assocInv Z W (Y ⊗ X) ≫ assocInv (Z ⊗ W) Y X) ⊗≫
      (varSrcLast ((assocCounit (Z ⊗ W) Y X).symm) ((pentRev Z W Y X).symm)).hom ▷ (assocInv (Z ⊗ W) Y X) ⊗≫
      ((𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X)) ◁ ((assocUnit (Z ⊗ W) Y X).inv) ⊗≫
      𝟙 ((𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X)) := by
  calc _ = 𝟙 (assocInv Z W (Y ⊗ X) ≫ assocInv (Z ⊗ W) Y X) ⊗≫
        ((pentRev Z W Y X).inv) ⊗≫ 𝟙 ((𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X)) := by bicategory
    _ = 𝟙 (assocInv Z W (Y ⊗ X) ≫ assocInv (Z ⊗ W) Y X) ⊗≫
          ((varSrcLast ((assocCounit (Z ⊗ W) Y X).symm) (pentRev Z W Y X).symm).hom ▷ assocInv (Z ⊗ W) Y X ≫ (α_ (((𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X))) (assoc (Z ⊗ W) Y X) (assocInv (Z ⊗ W) Y X)).hom ≫ ((𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X)) ◁ (assocUnit (Z ⊗ W) Y X).inv ≫ (ρ_ (((𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X)))).hom) ⊗≫
          𝟙 ((𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X)) := by rw [Cattrace.MonoidalBicategory.pentRev_inv_eq_varSrcLast_unitInv X Y W Z]
    _ = _ := by bicategory

/-- The letterwise mirror of `slideBoundaryAiL_moves₁` (BrickSlideBoundaryAiLM1), at the same arguments. -/
theorem slideRBoundaryAR_moves₁ (X Y Z W : B) :
    𝟙 (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ (𝟙 Z ⊗ₘ (braid W X ⊗ₘ 𝟙 Y)) ≫ assocInv Z (X ⊗ W) Y ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y)) ◁ ((assocInvNat (𝟙 Z) (braid W X) (𝟙 Y)).hom ▷ ((assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ assocInv Z (W ⊗ X) Y) ◁ ((tensorRightIso₃₃ (hexS Z W X) Y).inv ▷ ((assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X))) ◁ ((pentRev Z W X Y).hom ▷ ((braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) ◁ ((assocInvNat (𝟙 Z) (𝟙 W) (braid Y X)).hom ▷ (assocInv (Z ⊗ W) X Y ≫ (braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ assocInv Z W (Y ⊗ X)) ◁ ((tensorIdLeft Z W (braid Y X)).hom ▷ (assocInv (Z ⊗ W) X Y ≫ (braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ assocInv Z W (Y ⊗ X)) ◁ ((hexS (Z ⊗ W) Y X).inv ▷ ((assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) ◁ ((pentRev Z W Y X).inv ▷ (braid ((Z ⊗ W) ⊗ Y) X ≫ assocInv X (Z ⊗ W) Y ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X ≫ assocInv X (Z ⊗ W) Y) ◁ ((whiskerRightEquivUnit ((assocCounit X Z W).symm) Y).inv ▷ (assoc X (Z ⊗ W) Y)) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X) ◁ ((assocCounit X (Z ⊗ W) Y).hom) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X) ◁ ((whiskerLeftEquivCounit Z ((assocUnit W Y X).symm)).hom ▷ (assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X)) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X)) ◁ ((assocUnit Z (W ⊗ Y) X).inv ▷ ((assocInv Z W Y ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X)) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ◁ ((whiskerRightEquivCounit ((assocUnit Z W Y).symm) X).hom ▷ (braid ((Z ⊗ W) ⊗ Y) X)) ⊗≫
      (assocUnit (W ⊗ Z) Y X).hom ▷ (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X) ⊗≫
      (assoc (W ⊗ Z) Y X ≫ assocInv (W ⊗ Z) Y X ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X) ◁ ((assocCounit X (Z ⊗ W) Y).inv) ⊗≫
      (assoc (W ⊗ Z) Y X) ◁ ((assocInvNat (braid W Z) (𝟙 Y) (𝟙 X)).inv ▷ (braid ((Z ⊗ W) ⊗ Y) X ≫ assocInv X (Z ⊗ W) Y ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (assoc (W ⊗ Z) Y X ≫ (braid W Z ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X))) ◁ ((hexS (Z ⊗ W) Y X).hom ▷ (assoc X (Z ⊗ W) Y)) ⊗≫
      (assoc (W ⊗ Z) Y X) ◁ ((whiskerNatLeft (braid W Z) (braidNat (𝟙 Y) (𝟙 X))).hom ▷ (assocInv (Z ⊗ W) X Y ≫ (braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X)) ◁ ((assocInvNat (braid W Z) (𝟙 X) (𝟙 Y)).hom ▷ ((braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y) ≫ (braid (Z ⊗ W) X ⊗ₘ 𝟙 Y)) ◁ ((whiskerRightEquivUnit ((assocCounit X Z W).symm) Y).hom ▷ (assoc X (Z ⊗ W) Y)) ⊗≫
      (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y)) ◁ ((whiskerRightEquivCounit ((assocUnit Z W X).symm) Y).inv ▷ ((braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y) ≫ (assoc Z W X ⊗ₘ 𝟙 Y)) ◁ ((tensorRightIso₃₃ (hexS Z W X) Y).hom ▷ ((assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      𝟙 (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y) ≫ (assoc Z W X ⊗ₘ 𝟙 Y) ≫ ((𝟙 Z ⊗ₘ braid W X) ⊗ₘ 𝟙 Y) ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y) =
      𝟙 (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ (𝟙 Z ⊗ₘ (braid W X ⊗ₘ 𝟙 Y)) ≫ assocInv Z (X ⊗ W) Y ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y)) ◁ ((assocInvNat (𝟙 Z) (braid W X) (𝟙 Y)).hom ▷ ((assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ assocInv Z (W ⊗ X) Y) ◁ ((tensorRightIso₃₃ (hexS Z W X) Y).inv ▷ ((assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X))) ◁ ((pentRev Z W X Y).hom ▷ ((braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) ◁ ((assocInvNat (𝟙 Z) (𝟙 W) (braid Y X)).hom ▷ (assocInv (Z ⊗ W) X Y ≫ (braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ assocInv Z W (Y ⊗ X)) ◁ ((tensorIdLeft Z W (braid Y X)).hom ▷ (assocInv (Z ⊗ W) X Y ≫ (braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ assocInv Z W (Y ⊗ X)) ◁ ((hexS (Z ⊗ W) Y X).inv ▷ ((assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) ◁ ((varSrcLast ((assocCounit (Z ⊗ W) Y X).symm) ((pentRev Z W Y X).symm)).hom ▷ (assocInv (Z ⊗ W) Y X ≫ braid ((Z ⊗ W) ⊗ Y) X ≫ assocInv X (Z ⊗ W) Y ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ assoc (Z ⊗ W) Y X ≫ assocInv (Z ⊗ W) Y X ≫ braid ((Z ⊗ W) ⊗ Y) X ≫ assocInv X (Z ⊗ W) Y) ◁ ((whiskerRightEquivUnit ((assocCounit X Z W).symm) Y).inv ▷ (assoc X (Z ⊗ W) Y)) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ assoc (Z ⊗ W) Y X ≫ assocInv (Z ⊗ W) Y X ≫ braid ((Z ⊗ W) ⊗ Y) X) ◁ ((assocCounit X (Z ⊗ W) Y).hom) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X)) ◁ ((assocUnit (Z ⊗ W) Y X).inv ▷ (braid ((Z ⊗ W) ⊗ Y) X)) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X) ◁ ((whiskerLeftEquivCounit Z ((assocUnit W Y X).symm)).hom ▷ (assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X)) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X)) ◁ ((assocUnit Z (W ⊗ Y) X).inv ▷ ((assocInv Z W Y ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X)) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ◁ ((whiskerRightEquivCounit ((assocUnit Z W Y).symm) X).hom ▷ (braid ((Z ⊗ W) ⊗ Y) X)) ⊗≫
      (assocUnit (W ⊗ Z) Y X).hom ▷ (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X) ⊗≫
      (assoc (W ⊗ Z) Y X ≫ assocInv (W ⊗ Z) Y X ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X) ◁ ((assocCounit X (Z ⊗ W) Y).inv) ⊗≫
      (assoc (W ⊗ Z) Y X) ◁ ((assocInvNat (braid W Z) (𝟙 Y) (𝟙 X)).inv ▷ (braid ((Z ⊗ W) ⊗ Y) X ≫ assocInv X (Z ⊗ W) Y ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (assoc (W ⊗ Z) Y X ≫ (braid W Z ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X))) ◁ ((hexS (Z ⊗ W) Y X).hom ▷ (assoc X (Z ⊗ W) Y)) ⊗≫
      (assoc (W ⊗ Z) Y X) ◁ ((whiskerNatLeft (braid W Z) (braidNat (𝟙 Y) (𝟙 X))).hom ▷ (assocInv (Z ⊗ W) X Y ≫ (braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X)) ◁ ((assocInvNat (braid W Z) (𝟙 X) (𝟙 Y)).hom ▷ ((braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y) ≫ (braid (Z ⊗ W) X ⊗ₘ 𝟙 Y)) ◁ ((whiskerRightEquivUnit ((assocCounit X Z W).symm) Y).hom ▷ (assoc X (Z ⊗ W) Y)) ⊗≫
      (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y)) ◁ ((whiskerRightEquivCounit ((assocUnit Z W X).symm) Y).inv ▷ ((braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y) ≫ (assoc Z W X ⊗ₘ 𝟙 Y)) ◁ ((tensorRightIso₃₃ (hexS Z W X) Y).hom ▷ ((assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      𝟙 (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y) ≫ (assoc Z W X ⊗ₘ 𝟙 Y) ≫ ((𝟙 Z ⊗ₘ braid W X) ⊗ₘ 𝟙 Y) ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y) := by
  calc _ = 𝟙 (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ (𝟙 Z ⊗ₘ (braid W X ⊗ₘ 𝟙 Y)) ≫ assocInv Z (X ⊗ W) Y ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y) ⊗≫
        (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y)) ◁ ((assocInvNat (𝟙 Z) (braid W X) (𝟙 Y)).hom ▷ ((assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
        (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ assocInv Z (W ⊗ X) Y) ◁ ((tensorRightIso₃₃ (hexS Z W X) Y).inv ▷ ((assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
        (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X))) ◁ ((pentRev Z W X Y).hom ▷ ((braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
        (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) ◁ ((assocInvNat (𝟙 Z) (𝟙 W) (braid Y X)).hom ▷ (assocInv (Z ⊗ W) X Y ≫ (braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
        (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ assocInv Z W (Y ⊗ X)) ◁ ((tensorIdLeft Z W (braid Y X)).hom ▷ (assocInv (Z ⊗ W) X Y ≫ (braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
        (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ assocInv Z W (Y ⊗ X)) ◁ ((hexS (Z ⊗ W) Y X).inv ▷ ((assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
        (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) ◁ ((𝟙 (assocInv Z W (Y ⊗ X) ≫ assocInv (Z ⊗ W) Y X) ⊗≫ (pentRev Z W Y X).inv ⊗≫ 𝟙 ((𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X))) ▷ (braid ((Z ⊗ W) ⊗ Y) X ≫ assocInv X (Z ⊗ W) Y ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
        (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X ≫ assocInv X (Z ⊗ W) Y) ◁ ((whiskerRightEquivUnit ((assocCounit X Z W).symm) Y).inv ▷ (assoc X (Z ⊗ W) Y)) ⊗≫
        (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X) ◁ ((assocCounit X (Z ⊗ W) Y).hom) ⊗≫
        (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X) ◁ ((whiskerLeftEquivCounit Z ((assocUnit W Y X).symm)).hom ▷ (assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X)) ⊗≫
        (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X)) ◁ ((assocUnit Z (W ⊗ Y) X).inv ▷ ((assocInv Z W Y ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X)) ⊗≫
        (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ◁ ((whiskerRightEquivCounit ((assocUnit Z W Y).symm) X).hom ▷ (braid ((Z ⊗ W) ⊗ Y) X)) ⊗≫
        (assocUnit (W ⊗ Z) Y X).hom ▷ (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X) ⊗≫
        (assoc (W ⊗ Z) Y X ≫ assocInv (W ⊗ Z) Y X ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X) ◁ ((assocCounit X (Z ⊗ W) Y).inv) ⊗≫
        (assoc (W ⊗ Z) Y X) ◁ ((assocInvNat (braid W Z) (𝟙 Y) (𝟙 X)).inv ▷ (braid ((Z ⊗ W) ⊗ Y) X ≫ assocInv X (Z ⊗ W) Y ≫ assoc X (Z ⊗ W) Y)) ⊗≫
        (assoc (W ⊗ Z) Y X ≫ (braid W Z ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X))) ◁ ((hexS (Z ⊗ W) Y X).hom ▷ (assoc X (Z ⊗ W) Y)) ⊗≫
        (assoc (W ⊗ Z) Y X) ◁ ((whiskerNatLeft (braid W Z) (braidNat (𝟙 Y) (𝟙 X))).hom ▷ (assocInv (Z ⊗ W) X Y ≫ (braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
        (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X)) ◁ ((assocInvNat (braid W Z) (𝟙 X) (𝟙 Y)).hom ▷ ((braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
        (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y) ≫ (braid (Z ⊗ W) X ⊗ₘ 𝟙 Y)) ◁ ((whiskerRightEquivUnit ((assocCounit X Z W).symm) Y).hom ▷ (assoc X (Z ⊗ W) Y)) ⊗≫
        (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y)) ◁ ((whiskerRightEquivCounit ((assocUnit Z W X).symm) Y).inv ▷ ((braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
        (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y) ≫ (assoc Z W X ⊗ₘ 𝟙 Y)) ◁ ((tensorRightIso₃₃ (hexS Z W X) Y).hom ▷ ((assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
        𝟙 (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y) ≫ (assoc Z W X ⊗ₘ 𝟙 Y) ≫ ((𝟙 Z ⊗ₘ braid W X) ⊗ₘ 𝟙 Y) ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y) := by bicategory
    _ = 𝟙 (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ (𝟙 Z ⊗ₘ (braid W X ⊗ₘ 𝟙 Y)) ≫ assocInv Z (X ⊗ W) Y ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y)) ◁ ((assocInvNat (𝟙 Z) (braid W X) (𝟙 Y)).hom ▷ ((assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ assocInv Z (W ⊗ X) Y) ◁ ((tensorRightIso₃₃ (hexS Z W X) Y).inv ▷ ((assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X))) ◁ ((pentRev Z W X Y).hom ▷ ((braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) ◁ ((assocInvNat (𝟙 Z) (𝟙 W) (braid Y X)).hom ▷ (assocInv (Z ⊗ W) X Y ≫ (braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ assocInv Z W (Y ⊗ X)) ◁ ((tensorIdLeft Z W (braid Y X)).hom ▷ (assocInv (Z ⊗ W) X Y ≫ (braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ assocInv Z W (Y ⊗ X)) ◁ ((hexS (Z ⊗ W) Y X).inv ▷ ((assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) ◁ ((varSrcLast ((assocCounit (Z ⊗ W) Y X).symm) ((pentRev Z W Y X).symm)).hom ▷ (assocInv (Z ⊗ W) Y X ≫ braid ((Z ⊗ W) ⊗ Y) X ≫ assocInv X (Z ⊗ W) Y ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X)) ◁ (((assocUnit (Z ⊗ W) Y X).inv ▷ (braid ((Z ⊗ W) ⊗ Y) X ≫ assocInv X (Z ⊗ W) Y) ▷ _ ≫ _ ◁ (whiskerRightEquivUnit ((assocCounit X Z W).symm) Y).inv) ▷ (assoc X (Z ⊗ W) Y)) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X) ◁ ((assocCounit X (Z ⊗ W) Y).hom) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X) ◁ ((whiskerLeftEquivCounit Z ((assocUnit W Y X).symm)).hom ▷ (assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X)) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X)) ◁ ((assocUnit Z (W ⊗ Y) X).inv ▷ ((assocInv Z W Y ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X)) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ◁ ((whiskerRightEquivCounit ((assocUnit Z W Y).symm) X).hom ▷ (braid ((Z ⊗ W) ⊗ Y) X)) ⊗≫
          (assocUnit (W ⊗ Z) Y X).hom ▷ (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X) ⊗≫
          (assoc (W ⊗ Z) Y X ≫ assocInv (W ⊗ Z) Y X ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X) ◁ ((assocCounit X (Z ⊗ W) Y).inv) ⊗≫
          (assoc (W ⊗ Z) Y X) ◁ ((assocInvNat (braid W Z) (𝟙 Y) (𝟙 X)).inv ▷ (braid ((Z ⊗ W) ⊗ Y) X ≫ assocInv X (Z ⊗ W) Y ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (assoc (W ⊗ Z) Y X ≫ (braid W Z ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X))) ◁ ((hexS (Z ⊗ W) Y X).hom ▷ (assoc X (Z ⊗ W) Y)) ⊗≫
          (assoc (W ⊗ Z) Y X) ◁ ((whiskerNatLeft (braid W Z) (braidNat (𝟙 Y) (𝟙 X))).hom ▷ (assocInv (Z ⊗ W) X Y ≫ (braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X)) ◁ ((assocInvNat (braid W Z) (𝟙 X) (𝟙 Y)).hom ▷ ((braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y) ≫ (braid (Z ⊗ W) X ⊗ₘ 𝟙 Y)) ◁ ((whiskerRightEquivUnit ((assocCounit X Z W).symm) Y).hom ▷ (assoc X (Z ⊗ W) Y)) ⊗≫
          (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y)) ◁ ((whiskerRightEquivCounit ((assocUnit Z W X).symm) Y).inv ▷ ((braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y) ≫ (assoc Z W X ⊗ₘ 𝟙 Y)) ◁ ((tensorRightIso₃₃ (hexS Z W X) Y).hom ▷ ((assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          𝟙 (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y) ≫ (assoc Z W X ⊗ₘ 𝟙 Y) ≫ ((𝟙 Z ⊗ₘ braid W X) ⊗ₘ 𝟙 Y) ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y) := by
      conv_lhs => rw [slideRBoundaryAR_window₁ X Y Z W]
      bicategory
    _ = 𝟙 (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ (𝟙 Z ⊗ₘ (braid W X ⊗ₘ 𝟙 Y)) ≫ assocInv Z (X ⊗ W) Y ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y)) ◁ ((assocInvNat (𝟙 Z) (braid W X) (𝟙 Y)).hom ▷ ((assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ assocInv Z (W ⊗ X) Y) ◁ ((tensorRightIso₃₃ (hexS Z W X) Y).inv ▷ ((assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X))) ◁ ((pentRev Z W X Y).hom ▷ ((braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) ◁ ((assocInvNat (𝟙 Z) (𝟙 W) (braid Y X)).hom ▷ (assocInv (Z ⊗ W) X Y ≫ (braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ assocInv Z W (Y ⊗ X)) ◁ ((tensorIdLeft Z W (braid Y X)).hom ▷ (assocInv (Z ⊗ W) X Y ≫ (braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ assocInv Z W (Y ⊗ X)) ◁ ((hexS (Z ⊗ W) Y X).inv ▷ ((assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) ◁ ((varSrcLast ((assocCounit (Z ⊗ W) Y X).symm) ((pentRev Z W Y X).symm)).hom ▷ (assocInv (Z ⊗ W) Y X ≫ braid ((Z ⊗ W) ⊗ Y) X ≫ assocInv X (Z ⊗ W) Y ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ assoc (Z ⊗ W) Y X ≫ assocInv (Z ⊗ W) Y X ≫ braid ((Z ⊗ W) ⊗ Y) X ≫ assocInv X (Z ⊗ W) Y) ◁ ((whiskerRightEquivUnit ((assocCounit X Z W).symm) Y).inv ▷ (assoc X (Z ⊗ W) Y)) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X)) ◁ (((assocUnit (Z ⊗ W) Y X).inv ▷ (braid ((Z ⊗ W) ⊗ Y) X) ▷ _ ≫ _ ◁ (assocCounit X (Z ⊗ W) Y).hom)) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X) ◁ ((whiskerLeftEquivCounit Z ((assocUnit W Y X).symm)).hom ▷ (assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X)) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X)) ◁ ((assocUnit Z (W ⊗ Y) X).inv ▷ ((assocInv Z W Y ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X)) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ◁ ((whiskerRightEquivCounit ((assocUnit Z W Y).symm) X).hom ▷ (braid ((Z ⊗ W) ⊗ Y) X)) ⊗≫
          (assocUnit (W ⊗ Z) Y X).hom ▷ (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X) ⊗≫
          (assoc (W ⊗ Z) Y X ≫ assocInv (W ⊗ Z) Y X ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X) ◁ ((assocCounit X (Z ⊗ W) Y).inv) ⊗≫
          (assoc (W ⊗ Z) Y X) ◁ ((assocInvNat (braid W Z) (𝟙 Y) (𝟙 X)).inv ▷ (braid ((Z ⊗ W) ⊗ Y) X ≫ assocInv X (Z ⊗ W) Y ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (assoc (W ⊗ Z) Y X ≫ (braid W Z ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X))) ◁ ((hexS (Z ⊗ W) Y X).hom ▷ (assoc X (Z ⊗ W) Y)) ⊗≫
          (assoc (W ⊗ Z) Y X) ◁ ((whiskerNatLeft (braid W Z) (braidNat (𝟙 Y) (𝟙 X))).hom ▷ (assocInv (Z ⊗ W) X Y ≫ (braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X)) ◁ ((assocInvNat (braid W Z) (𝟙 X) (𝟙 Y)).hom ▷ ((braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y) ≫ (braid (Z ⊗ W) X ⊗ₘ 𝟙 Y)) ◁ ((whiskerRightEquivUnit ((assocCounit X Z W).symm) Y).hom ▷ (assoc X (Z ⊗ W) Y)) ⊗≫
          (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y)) ◁ ((whiskerRightEquivCounit ((assocUnit Z W X).symm) Y).inv ▷ ((braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y) ≫ (assoc Z W X ⊗ₘ 𝟙 Y)) ◁ ((tensorRightIso₃₃ (hexS Z W X) Y).hom ▷ ((assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          𝟙 (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y) ≫ (assoc Z W X ⊗ₘ 𝟙 Y) ≫ ((𝟙 Z ⊗ₘ braid W X) ⊗ₘ 𝟙 Y) ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y) := by
      conv_lhs => rw [← whisker_exchange]
      bicategory
    _ = _ := by
      conv_lhs => rw [← whisker_exchange]
      bicategory

/-- The letterwise mirror of `slideBoundaryAiL_moves₂` (BrickSlideBoundaryAiLM1), at the same arguments. -/
theorem slideRBoundaryAR_moves₂ (X Y Z W : B) :
    𝟙 (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ (𝟙 Z ⊗ₘ (braid W X ⊗ₘ 𝟙 Y)) ≫ assocInv Z (X ⊗ W) Y ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y)) ◁ ((assocInvNat (𝟙 Z) (braid W X) (𝟙 Y)).hom ▷ ((assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ assocInv Z (W ⊗ X) Y) ◁ ((tensorRightIso₃₃ (hexS Z W X) Y).inv ▷ ((assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X))) ◁ ((pentRev Z W X Y).hom ▷ ((braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) ◁ ((assocInvNat (𝟙 Z) (𝟙 W) (braid Y X)).hom ▷ (assocInv (Z ⊗ W) X Y ≫ (braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ assocInv Z W (Y ⊗ X)) ◁ ((tensorIdLeft Z W (braid Y X)).hom ▷ (assocInv (Z ⊗ W) X Y ≫ (braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ assocInv Z W (Y ⊗ X)) ◁ ((hexS (Z ⊗ W) Y X).inv ▷ ((assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) ◁ ((varSrcLast ((assocCounit (Z ⊗ W) Y X).symm) ((pentRev Z W Y X).symm)).hom ▷ (assocInv (Z ⊗ W) Y X ≫ braid ((Z ⊗ W) ⊗ Y) X ≫ assocInv X (Z ⊗ W) Y ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ assoc (Z ⊗ W) Y X ≫ assocInv (Z ⊗ W) Y X ≫ braid ((Z ⊗ W) ⊗ Y) X ≫ assocInv X (Z ⊗ W) Y) ◁ ((whiskerRightEquivUnit ((assocCounit X Z W).symm) Y).inv ▷ (assoc X (Z ⊗ W) Y)) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ assoc (Z ⊗ W) Y X ≫ assocInv (Z ⊗ W) Y X ≫ braid ((Z ⊗ W) ⊗ Y) X) ◁ ((assocCounit X (Z ⊗ W) Y).hom) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X)) ◁ ((assocUnit (Z ⊗ W) Y X).inv ▷ (braid ((Z ⊗ W) ⊗ Y) X)) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X) ◁ ((whiskerLeftEquivCounit Z ((assocUnit W Y X).symm)).hom ▷ (assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X)) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X)) ◁ ((assocUnit Z (W ⊗ Y) X).inv ▷ ((assocInv Z W Y ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X)) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ◁ ((whiskerRightEquivCounit ((assocUnit Z W Y).symm) X).hom ▷ (braid ((Z ⊗ W) ⊗ Y) X)) ⊗≫
      (assocUnit (W ⊗ Z) Y X).hom ▷ (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X) ⊗≫
      (assoc (W ⊗ Z) Y X ≫ assocInv (W ⊗ Z) Y X ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X) ◁ ((assocCounit X (Z ⊗ W) Y).inv) ⊗≫
      (assoc (W ⊗ Z) Y X) ◁ ((assocInvNat (braid W Z) (𝟙 Y) (𝟙 X)).inv ▷ (braid ((Z ⊗ W) ⊗ Y) X ≫ assocInv X (Z ⊗ W) Y ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (assoc (W ⊗ Z) Y X ≫ (braid W Z ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X))) ◁ ((hexS (Z ⊗ W) Y X).hom ▷ (assoc X (Z ⊗ W) Y)) ⊗≫
      (assoc (W ⊗ Z) Y X) ◁ ((whiskerNatLeft (braid W Z) (braidNat (𝟙 Y) (𝟙 X))).hom ▷ (assocInv (Z ⊗ W) X Y ≫ (braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X)) ◁ ((assocInvNat (braid W Z) (𝟙 X) (𝟙 Y)).hom ▷ ((braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y) ≫ (braid (Z ⊗ W) X ⊗ₘ 𝟙 Y)) ◁ ((whiskerRightEquivUnit ((assocCounit X Z W).symm) Y).hom ▷ (assoc X (Z ⊗ W) Y)) ⊗≫
      (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y)) ◁ ((whiskerRightEquivCounit ((assocUnit Z W X).symm) Y).inv ▷ ((braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y) ≫ (assoc Z W X ⊗ₘ 𝟙 Y)) ◁ ((tensorRightIso₃₃ (hexS Z W X) Y).hom ▷ ((assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      𝟙 (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y) ≫ (assoc Z W X ⊗ₘ 𝟙 Y) ≫ ((𝟙 Z ⊗ₘ braid W X) ⊗ₘ 𝟙 Y) ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y) =
      𝟙 (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ (𝟙 Z ⊗ₘ (braid W X ⊗ₘ 𝟙 Y)) ≫ assocInv Z (X ⊗ W) Y ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y)) ◁ ((assocInvNat (𝟙 Z) (braid W X) (𝟙 Y)).hom ▷ ((assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ assocInv Z (W ⊗ X) Y) ◁ ((tensorRightIso₃₃ (hexS Z W X) Y).inv ▷ ((assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X))) ◁ ((pentRev Z W X Y).hom ▷ ((braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) ◁ ((assocInvNat (𝟙 Z) (𝟙 W) (braid Y X)).hom ▷ (assocInv (Z ⊗ W) X Y ≫ (braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ assocInv Z W (Y ⊗ X)) ◁ ((tensorIdLeft Z W (braid Y X)).hom ▷ (assocInv (Z ⊗ W) X Y ≫ (braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ assocInv Z W (Y ⊗ X)) ◁ ((hexS (Z ⊗ W) Y X).inv ▷ ((assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) ◁ ((varSrcLast ((assocCounit (Z ⊗ W) Y X).symm) ((pentRev Z W Y X).symm)).hom ▷ (assocInv (Z ⊗ W) Y X ≫ braid ((Z ⊗ W) ⊗ Y) X ≫ assocInv X (Z ⊗ W) Y ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ assoc (Z ⊗ W) Y X ≫ assocInv (Z ⊗ W) Y X ≫ braid ((Z ⊗ W) ⊗ Y) X ≫ assocInv X (Z ⊗ W) Y) ◁ ((whiskerRightEquivUnit ((assocCounit X Z W).symm) Y).inv ▷ (assoc X (Z ⊗ W) Y)) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ assoc (Z ⊗ W) Y X ≫ assocInv (Z ⊗ W) Y X ≫ braid ((Z ⊗ W) ⊗ Y) X) ◁ ((assocCounit X (Z ⊗ W) Y).hom) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X) ◁ ((whiskerLeftEquivCounit Z ((assocUnit W Y X).symm)).hom ▷ (assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ assoc (Z ⊗ W) Y X ≫ assocInv (Z ⊗ W) Y X ≫ braid ((Z ⊗ W) ⊗ Y) X)) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X)) ◁ ((assocUnit Z (W ⊗ Y) X).inv ▷ ((assocInv Z W Y ⊗ₘ 𝟙 X) ≫ assoc (Z ⊗ W) Y X ≫ assocInv (Z ⊗ W) Y X ≫ braid ((Z ⊗ W) ⊗ Y) X)) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ◁ ((whiskerRightEquivCounit ((assocUnit Z W Y).symm) X).hom ▷ (assoc (Z ⊗ W) Y X ≫ assocInv (Z ⊗ W) Y X ≫ braid ((Z ⊗ W) ⊗ Y) X)) ⊗≫
      (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ◁ ((assocUnit (Z ⊗ W) Y X).inv ▷ (braid ((Z ⊗ W) ⊗ Y) X)) ⊗≫
      (assocUnit (W ⊗ Z) Y X).hom ▷ (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X) ⊗≫
      (assoc (W ⊗ Z) Y X ≫ assocInv (W ⊗ Z) Y X ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X) ◁ ((assocCounit X (Z ⊗ W) Y).inv) ⊗≫
      (assoc (W ⊗ Z) Y X) ◁ ((assocInvNat (braid W Z) (𝟙 Y) (𝟙 X)).inv ▷ (braid ((Z ⊗ W) ⊗ Y) X ≫ assocInv X (Z ⊗ W) Y ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (assoc (W ⊗ Z) Y X ≫ (braid W Z ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X))) ◁ ((hexS (Z ⊗ W) Y X).hom ▷ (assoc X (Z ⊗ W) Y)) ⊗≫
      (assoc (W ⊗ Z) Y X) ◁ ((whiskerNatLeft (braid W Z) (braidNat (𝟙 Y) (𝟙 X))).hom ▷ (assocInv (Z ⊗ W) X Y ≫ (braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X)) ◁ ((assocInvNat (braid W Z) (𝟙 X) (𝟙 Y)).hom ▷ ((braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y) ≫ (braid (Z ⊗ W) X ⊗ₘ 𝟙 Y)) ◁ ((whiskerRightEquivUnit ((assocCounit X Z W).symm) Y).hom ▷ (assoc X (Z ⊗ W) Y)) ⊗≫
      (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y)) ◁ ((whiskerRightEquivCounit ((assocUnit Z W X).symm) Y).inv ▷ ((braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y) ≫ (assoc Z W X ⊗ₘ 𝟙 Y)) ◁ ((tensorRightIso₃₃ (hexS Z W X) Y).hom ▷ ((assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
      𝟙 (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y) ≫ (assoc Z W X ⊗ₘ 𝟙 Y) ≫ ((𝟙 Z ⊗ₘ braid W X) ⊗ₘ 𝟙 Y) ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y) := by
  calc _ = 𝟙 (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ (𝟙 Z ⊗ₘ (braid W X ⊗ₘ 𝟙 Y)) ≫ assocInv Z (X ⊗ W) Y ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y) ⊗≫
        (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y)) ◁ ((assocInvNat (𝟙 Z) (braid W X) (𝟙 Y)).hom ▷ ((assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
        (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ assocInv Z (W ⊗ X) Y) ◁ ((tensorRightIso₃₃ (hexS Z W X) Y).inv ▷ ((assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
        (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X))) ◁ ((pentRev Z W X Y).hom ▷ ((braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
        (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) ◁ ((assocInvNat (𝟙 Z) (𝟙 W) (braid Y X)).hom ▷ (assocInv (Z ⊗ W) X Y ≫ (braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
        (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ assocInv Z W (Y ⊗ X)) ◁ ((tensorIdLeft Z W (braid Y X)).hom ▷ (assocInv (Z ⊗ W) X Y ≫ (braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
        (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ assocInv Z W (Y ⊗ X)) ◁ ((hexS (Z ⊗ W) Y X).inv ▷ ((assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
        (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) ◁ ((varSrcLast ((assocCounit (Z ⊗ W) Y X).symm) ((pentRev Z W Y X).symm)).hom ▷ (assocInv (Z ⊗ W) Y X ≫ braid ((Z ⊗ W) ⊗ Y) X ≫ assocInv X (Z ⊗ W) Y ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
        (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ assoc (Z ⊗ W) Y X ≫ assocInv (Z ⊗ W) Y X ≫ braid ((Z ⊗ W) ⊗ Y) X ≫ assocInv X (Z ⊗ W) Y) ◁ ((whiskerRightEquivUnit ((assocCounit X Z W).symm) Y).inv ▷ (assoc X (Z ⊗ W) Y)) ⊗≫
        (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ assoc (Z ⊗ W) Y X ≫ assocInv (Z ⊗ W) Y X ≫ braid ((Z ⊗ W) ⊗ Y) X) ◁ ((assocCounit X (Z ⊗ W) Y).hom) ⊗≫
        (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X) ◁ ((_ ◁ (assocUnit (Z ⊗ W) Y X).inv ≫ (whiskerLeftEquivCounit Z ((assocUnit W Y X).symm)).hom ▷ (assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X)) ▷ _) ▷ (braid ((Z ⊗ W) ⊗ Y) X)) ⊗≫
        (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X)) ◁ ((assocUnit Z (W ⊗ Y) X).inv ▷ ((assocInv Z W Y ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X)) ⊗≫
        (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ◁ ((whiskerRightEquivCounit ((assocUnit Z W Y).symm) X).hom ▷ (braid ((Z ⊗ W) ⊗ Y) X)) ⊗≫
        (assocUnit (W ⊗ Z) Y X).hom ▷ (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X) ⊗≫
        (assoc (W ⊗ Z) Y X ≫ assocInv (W ⊗ Z) Y X ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X) ◁ ((assocCounit X (Z ⊗ W) Y).inv) ⊗≫
        (assoc (W ⊗ Z) Y X) ◁ ((assocInvNat (braid W Z) (𝟙 Y) (𝟙 X)).inv ▷ (braid ((Z ⊗ W) ⊗ Y) X ≫ assocInv X (Z ⊗ W) Y ≫ assoc X (Z ⊗ W) Y)) ⊗≫
        (assoc (W ⊗ Z) Y X ≫ (braid W Z ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X))) ◁ ((hexS (Z ⊗ W) Y X).hom ▷ (assoc X (Z ⊗ W) Y)) ⊗≫
        (assoc (W ⊗ Z) Y X) ◁ ((whiskerNatLeft (braid W Z) (braidNat (𝟙 Y) (𝟙 X))).hom ▷ (assocInv (Z ⊗ W) X Y ≫ (braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
        (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X)) ◁ ((assocInvNat (braid W Z) (𝟙 X) (𝟙 Y)).hom ▷ ((braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
        (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y) ≫ (braid (Z ⊗ W) X ⊗ₘ 𝟙 Y)) ◁ ((whiskerRightEquivUnit ((assocCounit X Z W).symm) Y).hom ▷ (assoc X (Z ⊗ W) Y)) ⊗≫
        (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y)) ◁ ((whiskerRightEquivCounit ((assocUnit Z W X).symm) Y).inv ▷ ((braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
        (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y) ≫ (assoc Z W X ⊗ₘ 𝟙 Y)) ◁ ((tensorRightIso₃₃ (hexS Z W X) Y).hom ▷ ((assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
        𝟙 (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y) ≫ (assoc Z W X ⊗ₘ 𝟙 Y) ≫ ((𝟙 Z ⊗ₘ braid W X) ⊗ₘ 𝟙 Y) ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y) := by bicategory
    _ = 𝟙 (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ (𝟙 Z ⊗ₘ (braid W X ⊗ₘ 𝟙 Y)) ≫ assocInv Z (X ⊗ W) Y ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y)) ◁ ((assocInvNat (𝟙 Z) (braid W X) (𝟙 Y)).hom ▷ ((assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ assocInv Z (W ⊗ X) Y) ◁ ((tensorRightIso₃₃ (hexS Z W X) Y).inv ▷ ((assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X))) ◁ ((pentRev Z W X Y).hom ▷ ((braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) ◁ ((assocInvNat (𝟙 Z) (𝟙 W) (braid Y X)).hom ▷ (assocInv (Z ⊗ W) X Y ≫ (braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ assocInv Z W (Y ⊗ X)) ◁ ((tensorIdLeft Z W (braid Y X)).hom ▷ (assocInv (Z ⊗ W) X Y ≫ (braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ assocInv Z W (Y ⊗ X)) ◁ ((hexS (Z ⊗ W) Y X).inv ▷ ((assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) ◁ ((varSrcLast ((assocCounit (Z ⊗ W) Y X).symm) ((pentRev Z W Y X).symm)).hom ▷ (assocInv (Z ⊗ W) Y X ≫ braid ((Z ⊗ W) ⊗ Y) X ≫ assocInv X (Z ⊗ W) Y ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ assoc (Z ⊗ W) Y X ≫ assocInv (Z ⊗ W) Y X ≫ braid ((Z ⊗ W) ⊗ Y) X ≫ assocInv X (Z ⊗ W) Y) ◁ ((whiskerRightEquivUnit ((assocCounit X Z W).symm) Y).inv ▷ (assoc X (Z ⊗ W) Y)) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ assoc (Z ⊗ W) Y X ≫ assocInv (Z ⊗ W) Y X ≫ braid ((Z ⊗ W) ⊗ Y) X) ◁ ((assocCounit X (Z ⊗ W) Y).hom) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X) ◁ ((whiskerLeftEquivCounit Z ((assocUnit W Y X).symm)).hom ▷ (assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ assoc (Z ⊗ W) Y X ≫ assocInv (Z ⊗ W) Y X ≫ braid ((Z ⊗ W) ⊗ Y) X)) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X)) ◁ ((_ ◁ (assocUnit (Z ⊗ W) Y X).inv ≫ (assocUnit Z (W ⊗ Y) X).inv ▷ ((assocInv Z W Y ⊗ₘ 𝟙 X)) ▷ _) ▷ (braid ((Z ⊗ W) ⊗ Y) X)) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ◁ ((whiskerRightEquivCounit ((assocUnit Z W Y).symm) X).hom ▷ (braid ((Z ⊗ W) ⊗ Y) X)) ⊗≫
          (assocUnit (W ⊗ Z) Y X).hom ▷ (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X) ⊗≫
          (assoc (W ⊗ Z) Y X ≫ assocInv (W ⊗ Z) Y X ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X) ◁ ((assocCounit X (Z ⊗ W) Y).inv) ⊗≫
          (assoc (W ⊗ Z) Y X) ◁ ((assocInvNat (braid W Z) (𝟙 Y) (𝟙 X)).inv ▷ (braid ((Z ⊗ W) ⊗ Y) X ≫ assocInv X (Z ⊗ W) Y ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (assoc (W ⊗ Z) Y X ≫ (braid W Z ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X))) ◁ ((hexS (Z ⊗ W) Y X).hom ▷ (assoc X (Z ⊗ W) Y)) ⊗≫
          (assoc (W ⊗ Z) Y X) ◁ ((whiskerNatLeft (braid W Z) (braidNat (𝟙 Y) (𝟙 X))).hom ▷ (assocInv (Z ⊗ W) X Y ≫ (braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X)) ◁ ((assocInvNat (braid W Z) (𝟙 X) (𝟙 Y)).hom ▷ ((braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y) ≫ (braid (Z ⊗ W) X ⊗ₘ 𝟙 Y)) ◁ ((whiskerRightEquivUnit ((assocCounit X Z W).symm) Y).hom ▷ (assoc X (Z ⊗ W) Y)) ⊗≫
          (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y)) ◁ ((whiskerRightEquivCounit ((assocUnit Z W X).symm) Y).inv ▷ ((braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y) ≫ (assoc Z W X ⊗ₘ 𝟙 Y)) ◁ ((tensorRightIso₃₃ (hexS Z W X) Y).hom ▷ ((assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          𝟙 (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y) ≫ (assoc Z W X ⊗ₘ 𝟙 Y) ≫ ((𝟙 Z ⊗ₘ braid W X) ⊗ₘ 𝟙 Y) ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y) := by
      conv_lhs => rw [whisker_exchange]
      bicategory
    _ = 𝟙 (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ (𝟙 Z ⊗ₘ (braid W X ⊗ₘ 𝟙 Y)) ≫ assocInv Z (X ⊗ W) Y ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y)) ◁ ((assocInvNat (𝟙 Z) (braid W X) (𝟙 Y)).hom ▷ ((assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ assocInv Z (W ⊗ X) Y) ◁ ((tensorRightIso₃₃ (hexS Z W X) Y).inv ▷ ((assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X))) ◁ ((pentRev Z W X Y).hom ▷ ((braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) ◁ ((assocInvNat (𝟙 Z) (𝟙 W) (braid Y X)).hom ▷ (assocInv (Z ⊗ W) X Y ≫ (braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ assocInv Z W (Y ⊗ X)) ◁ ((tensorIdLeft Z W (braid Y X)).hom ▷ (assocInv (Z ⊗ W) X Y ≫ (braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ assocInv Z W (Y ⊗ X)) ◁ ((hexS (Z ⊗ W) Y X).inv ▷ ((assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) ◁ ((varSrcLast ((assocCounit (Z ⊗ W) Y X).symm) ((pentRev Z W Y X).symm)).hom ▷ (assocInv (Z ⊗ W) Y X ≫ braid ((Z ⊗ W) ⊗ Y) X ≫ assocInv X (Z ⊗ W) Y ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ assoc (Z ⊗ W) Y X ≫ assocInv (Z ⊗ W) Y X ≫ braid ((Z ⊗ W) ⊗ Y) X ≫ assocInv X (Z ⊗ W) Y) ◁ ((whiskerRightEquivUnit ((assocCounit X Z W).symm) Y).inv ▷ (assoc X (Z ⊗ W) Y)) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ assoc (Z ⊗ W) Y X ≫ assocInv (Z ⊗ W) Y X ≫ braid ((Z ⊗ W) ⊗ Y) X) ◁ ((assocCounit X (Z ⊗ W) Y).hom) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X) ◁ ((whiskerLeftEquivCounit Z ((assocUnit W Y X).symm)).hom ▷ (assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ assoc (Z ⊗ W) Y X ≫ assocInv (Z ⊗ W) Y X ≫ braid ((Z ⊗ W) ⊗ Y) X)) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X)) ◁ ((assocUnit Z (W ⊗ Y) X).inv ▷ ((assocInv Z W Y ⊗ₘ 𝟙 X) ≫ assoc (Z ⊗ W) Y X ≫ assocInv (Z ⊗ W) Y X ≫ braid ((Z ⊗ W) ⊗ Y) X)) ⊗≫
          (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ◁ ((_ ◁ (assocUnit (Z ⊗ W) Y X).inv ≫ (whiskerRightEquivCounit ((assocUnit Z W Y).symm) X).hom ▷ _) ▷ (braid ((Z ⊗ W) ⊗ Y) X)) ⊗≫
          (assocUnit (W ⊗ Z) Y X).hom ▷ (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X) ⊗≫
          (assoc (W ⊗ Z) Y X ≫ assocInv (W ⊗ Z) Y X ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X) ◁ ((assocCounit X (Z ⊗ W) Y).inv) ⊗≫
          (assoc (W ⊗ Z) Y X) ◁ ((assocInvNat (braid W Z) (𝟙 Y) (𝟙 X)).inv ▷ (braid ((Z ⊗ W) ⊗ Y) X ≫ assocInv X (Z ⊗ W) Y ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (assoc (W ⊗ Z) Y X ≫ (braid W Z ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X))) ◁ ((hexS (Z ⊗ W) Y X).hom ▷ (assoc X (Z ⊗ W) Y)) ⊗≫
          (assoc (W ⊗ Z) Y X) ◁ ((whiskerNatLeft (braid W Z) (braidNat (𝟙 Y) (𝟙 X))).hom ▷ (assocInv (Z ⊗ W) X Y ≫ (braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X)) ◁ ((assocInvNat (braid W Z) (𝟙 X) (𝟙 Y)).hom ▷ ((braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y) ≫ (braid (Z ⊗ W) X ⊗ₘ 𝟙 Y)) ◁ ((whiskerRightEquivUnit ((assocCounit X Z W).symm) Y).hom ▷ (assoc X (Z ⊗ W) Y)) ⊗≫
          (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y)) ◁ ((whiskerRightEquivCounit ((assocUnit Z W X).symm) Y).inv ▷ ((braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y) ≫ (assoc Z W X ⊗ₘ 𝟙 Y)) ◁ ((tensorRightIso₃₃ (hexS Z W X) Y).hom ▷ ((assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y)) ⊗≫
          𝟙 (assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y) ≫ (assoc Z W X ⊗ₘ 𝟙 Y) ≫ ((𝟙 Z ⊗ₘ braid W X) ⊗ₘ 𝟙 Y) ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y) := by
      conv_lhs => rw [whisker_exchange]
      bicategory
    _ = _ := by
      conv_lhs => rw [whisker_exchange]
      bicategory

end BraidedMonoidalBicategory
end Cattrace

