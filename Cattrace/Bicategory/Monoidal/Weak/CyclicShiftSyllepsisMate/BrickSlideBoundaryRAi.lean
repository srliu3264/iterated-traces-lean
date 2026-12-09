import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideBoundaryRAiM3

/-!
# BRK-B(R|A′): the boundary between the Breen slide of `b ⊗ Z` and the slide across `a•`, in normal form

Brick BRK-B(R|A′) (G1 hand SU2, 2026-12-02; used by `lem_cyclic_shift_braiding_syllepsis_compat`, Stage 3, normal form of `Λ_R`, where it is
the boundary c4 | c5 of the slide block), generic in a symmetric monoidal bicategory and in the letters `X Y Z W`, stated on the bare
window: the ten letters the boundary's cells act on, no letter of any surrounding word. When a strand `X` slides across a word that contains the letters `a•_{Y,W,Z}` and `b_{Y,W} ⊗ Z` next to each other, it first passes
`b_{Y,W} ⊗ Z` (the right-whiskered Breen slide `slideWhiskerRightFreeBreen X Y W Z`, its Yang–Baxter opened by YB-R) and then `a•_{Y,W,Z}`
(the BRK-A′ slide in normal form, `slideAssocInvNF X Y W Z`). The closing hexagons of the first slide, `(tensorRightIso₃₃ (hexR X Y W) Z)⁻¹`
and `(hexR X (Y ⊗ W) Z)⁻¹`, are the opening hexagons of the second (BRK-A's faces 5 and 2); they cancel, and so do the two counit pairs,
after three mate rewrites of the unit frames (kit BrickSlideBoundaryRAiK).
`slideBoundaryRAi` is the boundary as it comes out of the two slides (twenty cells: the nine cells of the Breen slide after its
Yang–Baxter, the eleven cells of the BRK-A′ slide up to face 5); `slideBoundaryRAiNF` is its normal form (ten cells: the two `a`-squares
`h4 h5` of the Breen slide, the re-mated `a•`-square `assocInvNat (braid Y W) (𝟙 Z) (𝟙 X)`, the unit `m1`, the units `u3 u4`, the inverse
first variation `(varSrcFirst (assocCounit (Y⊗W) Z X) (pentagonator Y W Z X).symm)⁻¹`, BRK-A's faces 3a 3b, the inverse first variation
`(varSrcFirst (whiskerRightEquivCounit (assocCounit Y W X) Z) (pentagonator Y W X Z))⁻¹`). `slideBoundaryRAi_hom_eq_NF` is the equation of
2-cells (17 moves, BrickSlideBoundaryRAiM1–M3), `slideBoundaryRAi_eq_NF` the equation of isomorphisms.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The boundary R|A′ on its bare window: the tail of the Breen slide of `b_{Y,W} ⊗ Z` (the closing of its Yang–Baxter, the `a`-squares, the far move, the closing hexagon, the unit removals), then the head of the slide across `a•_{Y,W,Z}` (`m1`, BRK-A's four unit insertions and faces 1–5). -/
def slideBoundaryRAi (X Y Z W : B) :
    assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X ≅
    assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) (whiskerRightIso ((tensorRightIso₃₃ (hexR X Y W) Z).symm) ((assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ W) Z) (whiskerRightIso (((whiskerRightEquivCounit (assocCounit X Y W) Z).symm).symm) ((braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ (assoc Y W X ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z)) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit Y W X) Z).symm) (((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z)) (whiskerRightIso (assocNat (braid Y W) (𝟙 X) (𝟙 Z)) ((𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) (whiskerRightIso (whiskerNatLeft (braid Y W) (braidNat (𝟙 X) (𝟙 Z))) (assocInv (W ⊗ Y) Z X)) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ W) Z) (whiskerRightIso ((hexR X (Y ⊗ W) Z).symm) ((braid Y W ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 X)) ≫ assocInv (W ⊗ Y) Z X)) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ W) Z ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z)) (whiskerRightIso ((assocNat (braid Y W) (𝟙 Z) (𝟙 X)).symm) (assocInv (W ⊗ Y) Z X)) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ W) Z ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) ((assocUnit (W ⊗ Y) Z X).symm) ≪⊗≫
    whiskerRightIso (((assocCounit X (Y ⊗ W) Z).symm).symm) (braid X ((Y ⊗ W) ⊗ Z) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) ≪⊗≫
    whiskerLeftIso (braid X ((Y ⊗ W) ⊗ Z)) (whiskerRightIso (whiskerRightEquivUnit (assocUnit Y W Z) X) (((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerRightIso ((assocCounit X (Y ⊗ W) Z).symm) (braid X ((Y ⊗ W) ⊗ Z) ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ W) Z) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit X Y W) Z).symm) (assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z) ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z) ≫ (assoc Y W Z ⊗ₘ 𝟙 X)) (whiskerRightIso (assocUnit Y (W ⊗ Z) X) ((assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z) ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ assoc Y (W ⊗ Z) X) (whiskerRightIso (whiskerLeftEquivUnit Y (assocUnit W Z X)) (assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z)) (whiskerRightIso (pentagonator Y W Z X) ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z)) (whiskerRightIso (hexR X (Y ⊗ W) Z) (assoc Y W (Z ⊗ X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) (whiskerRightIso ((tensorIdLeft Y W (braid X Z)).symm) (assoc Y W (Z ⊗ X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) (whiskerRightIso (assocNat (𝟙 Y) (𝟙 W) (braid X Z)) ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z)) (whiskerRightIso ((pentagonator Y W X Z).symm) ((𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) (whiskerRightIso (tensorRightIso₃₃ (hexR X Y W) Z) (assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ≪⊗≫
    Iso.refl _

/-- The normal form of the boundary R|A′: ten cells, the two hexagon pairs and the two counit pairs cancelled. -/
def slideBoundaryRAiNF (X Y Z W : B) :
    assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X ≅
    assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z)) (whiskerRightIso (assocNat (braid Y W) (𝟙 X) (𝟙 Z)) ((𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) (whiskerRightIso (whiskerNatLeft (braid Y W) (braidNat (𝟙 X) (𝟙 Z))) (assocInv (W ⊗ Y) Z X)) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z)) (assocInvNat (braid Y W) (𝟙 Z) (𝟙 X)) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z) ≫ assocInv (Y ⊗ W) Z X) (whiskerRightIso (whiskerRightEquivUnit (assocUnit Y W Z) X) (((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z) ≫ assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X)) (whiskerRightIso (assocUnit Y (W ⊗ Z) X) ((assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z) ≫ assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ assoc Y (W ⊗ Z) X) (whiskerRightIso (whiskerLeftEquivUnit Y (assocUnit W Z X)) (assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z)) (whiskerRightIso ((varSrcFirst (assocCounit (Y ⊗ W) Z X) ((pentagonator Y W Z X).symm)).symm) ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) (whiskerRightIso ((tensorIdLeft Y W (braid X Z)).symm) (assoc Y W (Z ⊗ X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) (whiskerRightIso (assocNat (𝟙 Y) (𝟙 W) (braid X Z)) ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z)) (whiskerRightIso ((varSrcFirst (whiskerRightEquivCounit (assocCounit Y W X) Z) (pentagonator Y W X Z)).symm) ((𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ≪⊗≫
    Iso.refl _

/-- **BRK-B(R|A′).** The boundary between the Breen slide of `b_{Y,W} ⊗ Z` and the slide across `a•_{Y,W,Z}` equals its normal form. At the level of 2-cells, both sides as `⊗≫` blocks on the bare window: the form a word cites by a literal `rw` after
one coherence step that frames the window by the word's remaining letters. -/
theorem slideBoundaryRAi_hom_eq_NF (X Y Z W : B) :
    𝟙 (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((tensorRightIso₃₃ (hexR X Y W) Z).inv ▷ ((assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z) ◁ ((whiskerRightEquivCounit (assocCounit X Y W) Z).hom ▷ ((braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ (assoc Y W X ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z)) ◁ ((whiskerRightEquivUnit (assocUnit Y W X) Z).inv ▷ (((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z)) ◁ ((assocNat (braid Y W) (𝟙 X) (𝟙 Z)).hom ▷ ((𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) ◁ ((whiskerNatLeft (braid Y W) (braidNat (𝟙 X) (𝟙 Z))).hom ▷ (assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z) ◁ ((hexR X (Y ⊗ W) Z).inv ▷ ((braid Y W ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 X)) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z)) ◁ ((assocNat (braid Y W) (𝟙 Z) (𝟙 X)).inv ▷ (assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) ◁ ((assocUnit (W ⊗ Y) Z X).inv) ⊗≫
        (assocCounit X (Y ⊗ W) Z).hom ▷ (braid X ((Y ⊗ W) ⊗ Z) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) ⊗≫
        (braid X ((Y ⊗ W) ⊗ Z)) ◁ ((whiskerRightEquivUnit (assocUnit Y W Z) X).hom ▷ (((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocCounit X (Y ⊗ W) Z).inv ▷ (braid X ((Y ⊗ W) ⊗ Z) ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) ⊗≫
        (assocInv X (Y ⊗ W) Z) ◁ ((whiskerRightEquivCounit (assocCounit X Y W) Z).inv ▷ (assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z) ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z) ≫ (assoc Y W Z ⊗ₘ 𝟙 X)) ◁ ((assocUnit Y (W ⊗ Z) X).hom ▷ ((assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z) ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ assoc Y (W ⊗ Z) X) ◁ ((whiskerLeftEquivUnit Y (assocUnit W Z X)).hom ▷ (assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z)) ◁ ((pentagonator Y W Z X).hom ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z)) ◁ ((hexR X (Y ⊗ W) Z).hom ▷ (assoc Y W (Z ⊗ X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) ◁ ((tensorIdLeft Y W (braid X Z)).inv ▷ (assoc Y W (Z ⊗ X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) ◁ ((assocNat (𝟙 Y) (𝟙 W) (braid X Z)).hom ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z)) ◁ ((pentagonator Y W X Z).inv ▷ ((𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((tensorRightIso₃₃ (hexR X Y W) Z).hom ▷ (assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        𝟙 (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) =
    𝟙 (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z)) ◁ ((assocNat (braid Y W) (𝟙 X) (𝟙 Z)).hom ▷ ((𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) ◁ ((whiskerNatLeft (braid Y W) (braidNat (𝟙 X) (𝟙 Z))).hom ▷ (assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z)) ◁ ((assocInvNat (braid Y W) (𝟙 Z) (𝟙 X)).hom) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z) ≫ assocInv (Y ⊗ W) Z X) ◁ ((whiskerRightEquivUnit (assocUnit Y W Z) X).hom ▷ (((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z) ≫ assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X)) ◁ ((assocUnit Y (W ⊗ Z) X).hom ▷ ((assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z) ≫ assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ assoc Y (W ⊗ Z) X) ◁ ((whiskerLeftEquivUnit Y (assocUnit W Z X)).hom ▷ (assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z)) ◁ ((varSrcFirst (assocCounit (Y ⊗ W) Z X) ((pentagonator Y W Z X).symm)).inv ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) ◁ ((tensorIdLeft Y W (braid X Z)).inv ▷ (assoc Y W (Z ⊗ X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) ◁ ((assocNat (𝟙 Y) (𝟙 W) (braid X Z)).hom ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z)) ◁ ((varSrcFirst (whiskerRightEquivCounit (assocCounit Y W X) Z) (pentagonator Y W X Z)).inv ▷ ((𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        𝟙 (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) :=
  (slideBoundaryRAi_moves₁ X Y Z W).trans ((slideBoundaryRAi_moves₂ X Y Z W).trans ((slideBoundaryRAi_moves₃ X Y Z W).trans ((slideBoundaryRAi_moves₄ X Y Z W).trans ((slideBoundaryRAi_moves₅ X Y Z W).trans ((slideBoundaryRAi_moves₆ X Y Z W))))))

set_option maxHeartbeats 1000000 in
/-- **BRK-B(R|A′).** The boundary between the Breen slide of `b_{Y,W} ⊗ Z` and the slide across `a•_{Y,W,Z}` equals its normal form. -/
theorem slideBoundaryRAi_eq_NF (X Y Z W : B) : slideBoundaryRAi X Y Z W = slideBoundaryRAiNF X Y Z W := by
  unfold slideBoundaryRAi slideBoundaryRAiNF
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso,
    BicategoricalCoherence.right_iso, Iso.trans_hom, Iso.refl_hom, 
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  calc _ = 𝟙 (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((tensorRightIso₃₃ (hexR X Y W) Z).inv ▷ ((assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z) ◁ ((whiskerRightEquivCounit (assocCounit X Y W) Z).hom ▷ ((braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ (assoc Y W X ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z)) ◁ ((whiskerRightEquivUnit (assocUnit Y W X) Z).inv ▷ (((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z)) ◁ ((assocNat (braid Y W) (𝟙 X) (𝟙 Z)).hom ▷ ((𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) ◁ ((whiskerNatLeft (braid Y W) (braidNat (𝟙 X) (𝟙 Z))).hom ▷ (assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z) ◁ ((hexR X (Y ⊗ W) Z).inv ▷ ((braid Y W ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 X)) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z)) ◁ ((assocNat (braid Y W) (𝟙 Z) (𝟙 X)).inv ▷ (assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) ◁ ((assocUnit (W ⊗ Y) Z X).inv) ⊗≫
        (assocCounit X (Y ⊗ W) Z).hom ▷ (braid X ((Y ⊗ W) ⊗ Z) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) ⊗≫
        (braid X ((Y ⊗ W) ⊗ Z)) ◁ ((whiskerRightEquivUnit (assocUnit Y W Z) X).hom ▷ (((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocCounit X (Y ⊗ W) Z).inv ▷ (braid X ((Y ⊗ W) ⊗ Z) ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) ⊗≫
        (assocInv X (Y ⊗ W) Z) ◁ ((whiskerRightEquivCounit (assocCounit X Y W) Z).inv ▷ (assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z) ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z) ≫ (assoc Y W Z ⊗ₘ 𝟙 X)) ◁ ((assocUnit Y (W ⊗ Z) X).hom ▷ ((assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z) ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ assoc Y (W ⊗ Z) X) ◁ ((whiskerLeftEquivUnit Y (assocUnit W Z X)).hom ▷ (assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z)) ◁ ((pentagonator Y W Z X).hom ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z)) ◁ ((hexR X (Y ⊗ W) Z).hom ▷ (assoc Y W (Z ⊗ X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) ◁ ((tensorIdLeft Y W (braid X Z)).inv ▷ (assoc Y W (Z ⊗ X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) ◁ ((assocNat (𝟙 Y) (𝟙 W) (braid X Z)).hom ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z)) ◁ ((pentagonator Y W X Z).inv ▷ ((𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((tensorRightIso₃₃ (hexR X Y W) Z).hom ▷ (assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        𝟙 (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) := by bicategory
    _ = 𝟙 (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z)) ◁ ((assocNat (braid Y W) (𝟙 X) (𝟙 Z)).hom ▷ ((𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) ◁ ((whiskerNatLeft (braid Y W) (braidNat (𝟙 X) (𝟙 Z))).hom ▷ (assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z)) ◁ ((assocInvNat (braid Y W) (𝟙 Z) (𝟙 X)).hom) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z) ≫ assocInv (Y ⊗ W) Z X) ◁ ((whiskerRightEquivUnit (assocUnit Y W Z) X).hom ▷ (((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z) ≫ assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X)) ◁ ((assocUnit Y (W ⊗ Z) X).hom ▷ ((assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z) ≫ assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ assoc Y (W ⊗ Z) X) ◁ ((whiskerLeftEquivUnit Y (assocUnit W Z X)).hom ▷ (assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z)) ◁ ((varSrcFirst (assocCounit (Y ⊗ W) Z X) ((pentagonator Y W Z X).symm)).inv ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) ◁ ((tensorIdLeft Y W (braid X Z)).inv ▷ (assoc Y W (Z ⊗ X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) ◁ ((assocNat (𝟙 Y) (𝟙 W) (braid X Z)).hom ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z)) ◁ ((varSrcFirst (whiskerRightEquivCounit (assocCounit Y W X) Z) (pentagonator Y W X Z)).inv ▷ ((𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        𝟙 (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) := slideBoundaryRAi_hom_eq_NF X Y Z W
    _ = _ := by bicategory

end BraidedMonoidalBicategory
end Cattrace
