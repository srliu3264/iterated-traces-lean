import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideBoundaryLAM3

/-!
# BRK-B(L|A): the boundary between the Breen slide of `Y ⊗ b` and the slide across `a`, in normal form

Brick BRK-B(L|A) (G1 hand SU2, 2026-12-02; used by `lem_cyclic_shift_braiding_syllepsis_compat`, Stage 3, normal form of `Λ_R`, where it is
the boundary c6 | c7 of the slide block), generic in a symmetric monoidal bicategory and in the letters `X Y Z W`, stated on the bare
window: the letters the boundary's cells act on, no letter of any surrounding word. When a strand `X` slides across a word that contains the letters `a_{Y,Z,W}` and `Y ⊗ b_{Z,W}` next to each other, it first passes
`Y ⊗ b_{Z,W}` (the left-whiskered Breen slide `slideWhiskerLeftFreeBreen X Y Z W`, its Yang–Baxter opened by YB-L) and then `a_{Y,Z,W}`
(the BRK-A slide in normal form, `slideAssocNF X Y Z W`). The closing hexagons of the first slide, `(tensorLeftIso₃₃ Y (hexR X Z W))⁻¹` and
`(hexR X Y (Z ⊗ W))⁻¹`, are the opening hexagons of the second (BRK-A's faces 7 and 10 inverted); they cancel, and so do two unit pairs,
after three mate rewrites of the unit frames (kit BrickSlideBoundaryLAK and M1′ of BrickSlideBoundaryRAiK).
`slideBoundaryLA` is the boundary as it comes out of the two slides (eighteen cells: the seven cells of the Breen slide after its
Yang–Baxter, then BRK-A's four unit pairs and faces 11⁻¹…6⁻¹); `slideBoundaryLANF` is its normal form (eight cells, in the cell names of
the move modules: `c7u1 c7u2 N3 V11c⁻¹ c7f9b⁻¹ c7f9a⁻¹ V8c⁻¹ c7f6⁻¹`). `slideBoundaryLA_hom_eq_NF` is the equation of 2-cells
(18 moves, BrickSlideBoundaryLAM1–M3), `slideBoundaryLA_eq_NF` the equation of isomorphisms.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The boundary L|A on its bare window: the tail of the Breen slide of `Y ⊗ b_{Z,W}` (the closing of its Yang–Baxter, the closing hexagon, the square `j7`, the unit removals), then the head of the slide across `a_{Y,Z,W}` (BRK-A's four unit pairs and faces 11⁻¹…6⁻¹). -/
def slideBoundaryLA (X Y Z W : B) :
    (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ (𝟙 Y ⊗ₘ (braid Z W ⊗ₘ 𝟙 X)) ≫ assocInv Y (W ⊗ Z) X ≅
    assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ braid X Z) ⊗ₘ 𝟙 W) ≫ assoc Y (Z ⊗ X) W ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W)) (whiskerRightIso ((tensorLeftIso₃₃ Y (hexR X Z W)).symm) ((𝟙 Y ⊗ₘ assocInv Z W X) ≫ (𝟙 Y ⊗ₘ (braid Z W ⊗ₘ 𝟙 X)) ≫ assocInv Y (W ⊗ Z) X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W)) (whiskerRightIso (whiskerLeftEquivCounit Y (assocCounit X Z W)) ((𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ (𝟙 Y ⊗ₘ (braid Z W ⊗ₘ 𝟙 X)) ≫ assocInv Y (W ⊗ Z) X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ braid X (Z ⊗ W))) (whiskerRightIso ((whiskerLeftEquivUnit Y (assocUnit Z W X)).symm) ((𝟙 Y ⊗ₘ (braid Z W ⊗ₘ 𝟙 X)) ≫ assocInv Y (W ⊗ Z) X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) (whiskerRightIso ((hexR X Y (Z ⊗ W)).symm) ((𝟙 Y ⊗ₘ (braid Z W ⊗ₘ 𝟙 X)) ≫ assocInv Y (W ⊗ Z) X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ assoc X Y (Z ⊗ W) ≫ braid X (Y ⊗ (Z ⊗ W))) (whiskerRightIso ((assocNat (𝟙 Y) (braid Z W) (𝟙 X)).symm) (assocInv Y (W ⊗ Z) X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ assoc X Y (Z ⊗ W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X)) ((assocUnit Y (W ⊗ Z) X).symm) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W)) (whiskerRightIso (((assocCounit X Y (Z ⊗ W)).symm).symm) (braid X (Y ⊗ (Z ⊗ W)) ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerRightIso ((assocCounit X (Y ⊗ Z) W).symm) ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X)) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit X Y Z) W).symm) (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) (whiskerRightIso (assocUnit Y (Z ⊗ W) X) (((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X) (whiskerRightIso (whiskerLeftEquivUnit Y (assocUnit Z W X)) (assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)) (whiskerRightIso (((pentagonator X Y Z W).symm).symm) (braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) (whiskerRightIso (((hexR X Y (Z ⊗ W)).symm).symm) ((𝟙 Y ⊗ₘ assoc Z W X) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) (whiskerRightIso ((tensorIdRight (braid X Y) Z W).symm) (assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)) (whiskerRightIso ((assocNat (braid X Y) (𝟙 Z) (𝟙 W)).symm) (assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W)) (whiskerRightIso ((pentagonator Y X Z W).symm) ((𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W) ≫ assoc Y (X ⊗ Z) W) (whiskerRightIso (((tensorLeftIso₃₃ Y (hexR X Z W)).symm).symm) ((𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W)) (whiskerRightIso ((assocNat (𝟙 Y) (braid X Z) (𝟙 W)).symm) ((𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ≪⊗≫
    Iso.refl _

/-- The normal form of the boundary L|A: eight cells, the two hexagon pairs and the two unit pairs cancelled. -/
def slideBoundaryLANF (X Y Z W : B) :
    (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ (𝟙 Y ⊗ₘ (braid Z W ⊗ₘ 𝟙 X)) ≫ assocInv Y (W ⊗ Z) X ≅
    assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ braid X Z) ⊗ₘ 𝟙 W) ≫ assoc Y (Z ⊗ X) W ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocCounit X (Y ⊗ Z) W).symm) ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ (𝟙 Y ⊗ₘ (braid Z W ⊗ₘ 𝟙 X)) ≫ assocInv Y (W ⊗ Z) X) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit X Y Z) W).symm) (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ (𝟙 Y ⊗ₘ (braid Z W ⊗ₘ 𝟙 X)) ≫ assocInv Y (W ⊗ Z) X)) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X)) (assocInvNat (𝟙 Y) (braid Z W) (𝟙 X)) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)) (whiskerRightIso ((varSrcLast (assocUnit X Y (Z ⊗ W)) ((pentagonator X Y Z W).symm)).symm) ((braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) (whiskerRightIso ((tensorIdRight (braid X Y) Z W).symm) (assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)) (whiskerRightIso ((assocNat (braid X Y) (𝟙 Z) (𝟙 W)).symm) (assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W)) (whiskerRightIso ((varSrcLast (whiskerLeftEquivUnit Y (assocUnit X Z W)) ((α_ (assoc Y X Z ⊗ₘ 𝟙 W) (assoc Y (X ⊗ Z) W) (𝟙 Y ⊗ₘ assoc X Z W)) ≪≫ pentagonator Y X Z W)).symm) ((𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W)) (whiskerRightIso ((assocNat (𝟙 Y) (braid X Z) (𝟙 W)).symm) ((𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ≪⊗≫
    Iso.refl _

/-- **BRK-B(L|A).** The boundary between the Breen slide of `Y ⊗ b_{Z,W}` and the slide across `a_{Y,Z,W}` equals its normal form. At the level of 2-cells, both sides as `⊗≫` blocks on the bare window: the form a word cites by a literal `rw` after
one coherence step that frames the window by the word's remaining letters. -/
theorem slideBoundaryLA_hom_eq_NF (X Y Z W : B) :
    𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ (𝟙 Y ⊗ₘ (braid Z W ⊗ₘ 𝟙 X)) ≫ assocInv Y (W ⊗ Z) X) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W)) ◁ ((tensorLeftIso₃₃ Y (hexR X Z W)).inv ▷ ((𝟙 Y ⊗ₘ assocInv Z W X) ≫ (𝟙 Y ⊗ₘ (braid Z W ⊗ₘ 𝟙 X)) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W)) ◁ ((whiskerLeftEquivCounit Y (assocCounit X Z W)).hom ▷ ((𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ (𝟙 Y ⊗ₘ (braid Z W ⊗ₘ 𝟙 X)) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ braid X (Z ⊗ W))) ◁ ((whiskerLeftEquivUnit Y (assocUnit Z W X)).inv ▷ ((𝟙 Y ⊗ₘ (braid Z W ⊗ₘ 𝟙 X)) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) ◁ ((hexR X Y (Z ⊗ W)).inv ▷ ((𝟙 Y ⊗ₘ (braid Z W ⊗ₘ 𝟙 X)) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ assoc X Y (Z ⊗ W) ≫ braid X (Y ⊗ (Z ⊗ W))) ◁ ((assocNat (𝟙 Y) (braid Z W) (𝟙 X)).inv ▷ (assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ assoc X Y (Z ⊗ W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X)) ◁ ((assocUnit Y (W ⊗ Z) X).inv) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W)) ◁ ((assocCounit X Y (Z ⊗ W)).hom ▷ (braid X (Y ⊗ (Z ⊗ W)) ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X)) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ◁ ((assocUnit Y (Z ⊗ W) X).hom ▷ (((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X) ◁ ((whiskerLeftEquivUnit Y (assocUnit Z W X)).hom ▷ (assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)) ◁ ((pentagonator X Y Z W).hom ▷ (braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ◁ ((hexR X Y (Z ⊗ W)).hom ▷ ((𝟙 Y ⊗ₘ assoc Z W X) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ◁ ((tensorIdRight (braid X Y) Z W).inv ▷ (assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)) ◁ ((assocNat (braid X Y) (𝟙 Z) (𝟙 W)).inv ▷ (assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W)) ◁ ((pentagonator Y X Z W).inv ▷ ((𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W) ≫ assoc Y (X ⊗ Z) W) ◁ ((tensorLeftIso₃₃ Y (hexR X Z W)).hom ▷ ((𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W)) ◁ ((assocNat (𝟙 Y) (braid X Z) (𝟙 W)).inv ▷ ((𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ⊗≫
        𝟙 (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ braid X Z) ⊗ₘ 𝟙 W) ≫ assoc Y (Z ⊗ X) W ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X)) =
    𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ (𝟙 Y ⊗ₘ (braid Z W ⊗ₘ 𝟙 X)) ≫ assocInv Y (W ⊗ Z) X) ⊗≫
        (assocCounit X (Y ⊗ Z) W).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ (𝟙 Y ⊗ₘ (braid Z W ⊗ₘ 𝟙 X)) ≫ assocInv Y (W ⊗ Z) X) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ (𝟙 Y ⊗ₘ (braid Z W ⊗ₘ 𝟙 X)) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X)) ◁ ((assocInvNat (𝟙 Y) (braid Z W) (𝟙 X)).hom) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)) ◁ ((varSrcLast (assocUnit X Y (Z ⊗ W)) ((pentagonator X Y Z W).symm)).inv ▷ ((braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ◁ ((tensorIdRight (braid X Y) Z W).inv ▷ (assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)) ◁ ((assocNat (braid X Y) (𝟙 Z) (𝟙 W)).inv ▷ (assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W)) ◁ ((varSrcLast (whiskerLeftEquivUnit Y (assocUnit X Z W)) ((α_ (assoc Y X Z ⊗ₘ 𝟙 W) (assoc Y (X ⊗ Z) W) (𝟙 Y ⊗ₘ assoc X Z W)) ≪≫ pentagonator Y X Z W)).inv ▷ ((𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W)) ◁ ((assocNat (𝟙 Y) (braid X Z) (𝟙 W)).inv ▷ ((𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ⊗≫
        𝟙 (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ braid X Z) ⊗ₘ 𝟙 W) ≫ assoc Y (Z ⊗ X) W ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X)) :=
  (slideBoundaryLA_moves₁ X Y Z W).trans ((slideBoundaryLA_moves₂ X Y Z W).trans ((slideBoundaryLA_moves₃ X Y Z W).trans ((slideBoundaryLA_moves₄ X Y Z W).trans ((slideBoundaryLA_moves₅ X Y Z W).trans ((slideBoundaryLA_moves₆ X Y Z W))))))

set_option maxHeartbeats 1000000 in
/-- **BRK-B(L|A).** The boundary between the Breen slide of `Y ⊗ b_{Z,W}` and the slide across `a_{Y,Z,W}` equals its normal form. -/
theorem slideBoundaryLA_eq_NF (X Y Z W : B) : slideBoundaryLA X Y Z W = slideBoundaryLANF X Y Z W := by
  unfold slideBoundaryLA slideBoundaryLANF
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso,
    BicategoricalCoherence.right_iso, Iso.trans_hom, Iso.refl_hom, 
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  calc _ = 𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ (𝟙 Y ⊗ₘ (braid Z W ⊗ₘ 𝟙 X)) ≫ assocInv Y (W ⊗ Z) X) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W)) ◁ ((tensorLeftIso₃₃ Y (hexR X Z W)).inv ▷ ((𝟙 Y ⊗ₘ assocInv Z W X) ≫ (𝟙 Y ⊗ₘ (braid Z W ⊗ₘ 𝟙 X)) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W)) ◁ ((whiskerLeftEquivCounit Y (assocCounit X Z W)).hom ▷ ((𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ (𝟙 Y ⊗ₘ (braid Z W ⊗ₘ 𝟙 X)) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ braid X (Z ⊗ W))) ◁ ((whiskerLeftEquivUnit Y (assocUnit Z W X)).inv ▷ ((𝟙 Y ⊗ₘ (braid Z W ⊗ₘ 𝟙 X)) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) ◁ ((hexR X Y (Z ⊗ W)).inv ▷ ((𝟙 Y ⊗ₘ (braid Z W ⊗ₘ 𝟙 X)) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ assoc X Y (Z ⊗ W) ≫ braid X (Y ⊗ (Z ⊗ W))) ◁ ((assocNat (𝟙 Y) (braid Z W) (𝟙 X)).inv ▷ (assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ assoc X Y (Z ⊗ W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X)) ◁ ((assocUnit Y (W ⊗ Z) X).inv) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W)) ◁ ((assocCounit X Y (Z ⊗ W)).hom ▷ (braid X (Y ⊗ (Z ⊗ W)) ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X)) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ◁ ((assocUnit Y (Z ⊗ W) X).hom ▷ (((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X) ◁ ((whiskerLeftEquivUnit Y (assocUnit Z W X)).hom ▷ (assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)) ◁ ((pentagonator X Y Z W).hom ▷ (braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ◁ ((hexR X Y (Z ⊗ W)).hom ▷ ((𝟙 Y ⊗ₘ assoc Z W X) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ◁ ((tensorIdRight (braid X Y) Z W).inv ▷ (assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)) ◁ ((assocNat (braid X Y) (𝟙 Z) (𝟙 W)).inv ▷ (assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W)) ◁ ((pentagonator Y X Z W).inv ▷ ((𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W) ≫ assoc Y (X ⊗ Z) W) ◁ ((tensorLeftIso₃₃ Y (hexR X Z W)).hom ▷ ((𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W)) ◁ ((assocNat (𝟙 Y) (braid X Z) (𝟙 W)).inv ▷ ((𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ⊗≫
        𝟙 (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ braid X Z) ⊗ₘ 𝟙 W) ≫ assoc Y (Z ⊗ X) W ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X)) := by bicategory
    _ = 𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ (𝟙 Y ⊗ₘ (braid Z W ⊗ₘ 𝟙 X)) ≫ assocInv Y (W ⊗ Z) X) ⊗≫
        (assocCounit X (Y ⊗ Z) W).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ (𝟙 Y ⊗ₘ (braid Z W ⊗ₘ 𝟙 X)) ≫ assocInv Y (W ⊗ Z) X) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ (𝟙 Y ⊗ₘ (braid Z W ⊗ₘ 𝟙 X)) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X)) ◁ ((assocInvNat (𝟙 Y) (braid Z W) (𝟙 X)).hom) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)) ◁ ((varSrcLast (assocUnit X Y (Z ⊗ W)) ((pentagonator X Y Z W).symm)).inv ▷ ((braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ◁ ((tensorIdRight (braid X Y) Z W).inv ▷ (assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)) ◁ ((assocNat (braid X Y) (𝟙 Z) (𝟙 W)).inv ▷ (assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W)) ◁ ((varSrcLast (whiskerLeftEquivUnit Y (assocUnit X Z W)) ((α_ (assoc Y X Z ⊗ₘ 𝟙 W) (assoc Y (X ⊗ Z) W) (𝟙 Y ⊗ₘ assoc X Z W)) ≪≫ pentagonator Y X Z W)).inv ▷ ((𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W)) ◁ ((assocNat (𝟙 Y) (braid X Z) (𝟙 W)).inv ▷ ((𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ⊗≫
        𝟙 (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ braid X Z) ⊗ₘ 𝟙 W) ≫ assoc Y (Z ⊗ X) W ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X)) := slideBoundaryLA_hom_eq_NF X Y Z W
    _ = _ := by bicategory

end BraidedMonoidalBicategory
end Cattrace
