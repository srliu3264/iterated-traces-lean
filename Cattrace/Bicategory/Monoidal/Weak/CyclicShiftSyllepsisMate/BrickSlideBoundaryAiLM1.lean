import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4b2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20b
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4b5k
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideBoundaryAiLK

/-!
# BRK-B(A′|L), the boundary between the slide across `a•` and the Breen slide of `Y ⊗ b` — moves 1–6 of 20

Part module of the brick BRK-B(A′|L), `slideBoundaryAiL_eq_NF` (G1 hand SU2, 2026-12-02; used by `lem_cyclic_shift_braiding_syllepsis_compat`,
Stage 3, normal form of `Λ_R`), generic in a symmetric monoidal bicategory and in the letters `X Y Z W`. When a strand `X` slides across a word that contains the letters `Y ⊗ b_{Z,W}` and `a•_{Y,W,Z}` next to each other, it first passes
`a•_{Y,W,Z}` (the BRK-A′ slide in normal form, `slideAssocInvNF X Y W Z`) and then `Y ⊗ b_{Z,W}` (the left-whiskered Breen slide
`slideWhiskerLeftFreeBreen X Y Z W`, its Yang–Baxter opened by YB-L). The closing hexagons of the first slide, `(hexR X Y (W ⊗ Z))⁻¹` and
`(tensorLeftIso₃₃ Y (hexR X W Z))⁻¹` (BRK-A's faces 10 and 7), are the opening hexagons of the second; they cancel, and so do two unit pairs,
after three mate rewrites of the unit frames (kit BrickSlideBoundaryAiLK and M1 of Region6f4b₅k).
This module: a part of the hom-level move chain on the bare window (the letters the boundary's cells act on). A move is a rewrite of a
window of consecutive cells by a mate, the cancellation of an inverse pair, or the exchange of two groups of cells that act on disjoint
letters (one `whisker_exchange`); each theorem is a calc through the pinned forms of its moves.

Names of the cells in the docstrings: `c5f6 … c5f11` are BRK-A's faces 6–11 of the slide across `a•` (brick letters `X Y W Z`; `c5f9a c5f9b`
the two halves of face 9), `c5u1 … c5u4` its four unit pairs and `m3` the counit of `X ⊗ a_{Y,W,Z}`; `l1` and `c5u3` (`l2`) are the two units
of the Breen slide, `j1 j4` its `a`-squares, `j3` its far move, `c5u4` and `o1L` the units of `Y ⊗ a_{W,Z,X}` and `Y ⊗ a_{X,W,Z}` that open its
Yang–Baxter; `V11` and `V8` are the last variations of `π⁻¹_{X,Y,W,Z}` and `π_{Y,X,W,Z}`, `epsXYWZ` the counit of `a_{X,Y,W⊗Z}`, `N2` the
`a•`-square `assocInvNat (𝟙 X) (𝟙 Y) (braid Z W)`; `⁻¹` marks the inverse cell.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
/-- The window `c5f11`: `π⁻¹_{X,Y,W,Z}` is the last variation of `π⁻¹_{X,Y,W,Z}` along `a_{X,Y,W⊗Z}`, whiskered by that letter, followed by the counit removing `a•_{X,Y,W⊗Z} a_{X,Y,W⊗Z}`. -/
theorem slideBoundaryAiL_window₁ (X Y Z W : B) :
    𝟙 (assoc (X ⊗ Y) W Z ≫ assoc X Y (W ⊗ Z)) ⊗≫
            (pentagonator X Y W Z).inv ⊗≫
            𝟙 ((assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ assoc Y W Z)) =
    𝟙 (assoc (X ⊗ Y) W Z ≫ assoc X Y (W ⊗ Z)) ⊗≫
            (varSrcLast (assocUnit X Y (W ⊗ Z)) ((pentagonator X Y W Z).symm)).hom ▷ (assoc X Y (W ⊗ Z)) ⊗≫
            ((assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ assoc Y W Z)) ◁ ((assocCounit X Y (W ⊗ Z)).hom) ⊗≫
            𝟙 ((assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ assoc Y W Z)) := by
  calc _ = 𝟙 (assoc (X ⊗ Y) W Z ≫ assoc X Y (W ⊗ Z)) ⊗≫ ((pentagonator X Y W Z).inv) ⊗≫ 𝟙 ((assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ assoc Y W Z)) := by bicategory
    _ = 𝟙 (assoc (X ⊗ Y) W Z ≫ assoc X Y (W ⊗ Z)) ⊗≫ ((varSrcLast (assocUnit X Y (W ⊗ Z)) (pentagonator X Y W Z).symm).hom ▷ assoc X Y (W ⊗ Z) ≫ (α_ (pentSrc X Y W Z) (assocInv X Y (W ⊗ Z)) (assoc X Y (W ⊗ Z))).hom ≫ pentSrc X Y W Z ◁ (assocCounit X Y (W ⊗ Z)).hom ≫ (ρ_ (pentSrc X Y W Z)).hom) ⊗≫ 𝟙 ((assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ assoc Y W Z)) := by rw [Cattrace.MonoidalBicategory.pentagonator_inv_eq_varSrcLast_counit X Y W Z]
    _ = _ := by bicategory

/-- Moves 1–3 of the boundary A′|L: the window `c5f11` is rewritten to `V11 epsXYWZ` by `slideBoundaryAiL_window₁`; `epsXYWZ` and `c5u4⁻¹` are exchanged; `epsXYWZ` and `c5u3⁻¹` are exchanged. -/
theorem slideBoundaryAiL_moves₁ (X Y Z W : B) :
    𝟙 ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z)) ◁ ((assocNat (𝟙 Y) (braid X W) (𝟙 Z)).hom ▷ ((𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ assoc Y (X ⊗ W) Z) ◁ ((tensorLeftIso₃₃ Y (hexR X W Z)).inv ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z)) ◁ ((pentagonator Y X W Z).hom ▷ ((𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((assocNat (braid X Y) (𝟙 W) (𝟙 Z)).hom ▷ (assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ assoc (X ⊗ Y) W Z) ◁ ((tensorIdRight (braid X Y) W Z).hom ▷ (assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ assoc (X ⊗ Y) W Z) ◁ ((hexR X Y (W ⊗ Z)).inv ▷ ((𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((pentagonator X Y W Z).inv ▷ (braid X (Y ⊗ (W ⊗ Z)) ≫ assoc Y (W ⊗ Z) X ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ braid X (Y ⊗ (W ⊗ Z)) ≫ assoc Y (W ⊗ Z) X) ◁ ((whiskerLeftEquivUnit Y (assocUnit W Z X)).inv ▷ (assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ braid X (Y ⊗ (W ⊗ Z))) ◁ ((assocUnit Y (W ⊗ Z) X).inv) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z) ◁ ((whiskerRightEquivCounit (assocCounit X Y W) Z).hom ▷ (assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ braid X (Y ⊗ (W ⊗ Z)))) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z)) ◁ ((assocCounit X (Y ⊗ W) Z).hom ▷ ((𝟙 X ⊗ₘ assoc Y W Z) ≫ braid X (Y ⊗ (W ⊗ Z)))) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W))) ◁ ((whiskerLeftEquivCounit X (assocCounit Y W Z)).hom ▷ (braid X (Y ⊗ (W ⊗ Z)))) ⊗≫
        (assocCounit X Y (Z ⊗ W)).inv ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ braid X (Y ⊗ (W ⊗ Z))) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ braid X (Y ⊗ (W ⊗ Z))) ◁ ((assocUnit Y (W ⊗ Z) X).hom) ⊗≫
        (assocInv X Y (Z ⊗ W)) ◁ ((assocNat (𝟙 X) (𝟙 Y) (braid Z W)).inv ▷ (braid X (Y ⊗ (W ⊗ Z)) ≫ assoc Y (W ⊗ Z) X ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ braid Z W)) ◁ ((hexR X Y (W ⊗ Z)).hom ▷ (assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W)) ◁ ((whiskerNatRight (braidNat (𝟙 X) (𝟙 Y)) (braid Z W)).hom ▷ (assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W))) ◁ ((assocNat (𝟙 Y) (𝟙 X) (braid Z W)).hom ▷ ((𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W)) ≫ (𝟙 Y ⊗ₘ braid X (W ⊗ Z))) ◁ ((whiskerLeftEquivUnit Y (assocUnit W Z X)).hom ▷ (assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W))) ◁ ((whiskerLeftEquivCounit Y (assocCounit X W Z)).inv ▷ ((𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W)) ≫ (𝟙 Y ⊗ₘ assocInv X W Z)) ◁ ((tensorLeftIso₃₃ Y (hexR X W Z)).hom ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        𝟙 (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W)) ≫ (𝟙 Y ⊗ₘ assocInv X W Z) ≫ (𝟙 Y ⊗ₘ (braid X W ⊗ₘ 𝟙 Z)) ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X) =
    𝟙 ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z)) ◁ ((assocNat (𝟙 Y) (braid X W) (𝟙 Z)).hom ▷ ((𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ assoc Y (X ⊗ W) Z) ◁ ((tensorLeftIso₃₃ Y (hexR X W Z)).inv ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z)) ◁ ((pentagonator Y X W Z).hom ▷ ((𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((assocNat (braid X Y) (𝟙 W) (𝟙 Z)).hom ▷ (assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ assoc (X ⊗ Y) W Z) ◁ ((tensorIdRight (braid X Y) W Z).hom ▷ (assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ assoc (X ⊗ Y) W Z) ◁ ((hexR X Y (W ⊗ Z)).inv ▷ ((𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((varSrcLast (assocUnit X Y (W ⊗ Z)) ((pentagonator X Y W Z).symm)).hom ▷ (assoc X Y (W ⊗ Z) ≫ braid X (Y ⊗ (W ⊗ Z)) ≫ assoc Y (W ⊗ Z) X ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ assocInv X Y (W ⊗ Z) ≫ assoc X Y (W ⊗ Z) ≫ braid X (Y ⊗ (W ⊗ Z)) ≫ assoc Y (W ⊗ Z) X) ◁ ((whiskerLeftEquivUnit Y (assocUnit W Z X)).inv ▷ (assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ assocInv X Y (W ⊗ Z) ≫ assoc X Y (W ⊗ Z) ≫ braid X (Y ⊗ (W ⊗ Z))) ◁ ((assocUnit Y (W ⊗ Z) X).inv) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ assoc Y W Z)) ◁ ((assocCounit X Y (W ⊗ Z)).hom ▷ (braid X (Y ⊗ (W ⊗ Z)))) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z) ◁ ((whiskerRightEquivCounit (assocCounit X Y W) Z).hom ▷ (assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ braid X (Y ⊗ (W ⊗ Z)))) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z)) ◁ ((assocCounit X (Y ⊗ W) Z).hom ▷ ((𝟙 X ⊗ₘ assoc Y W Z) ≫ braid X (Y ⊗ (W ⊗ Z)))) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W))) ◁ ((whiskerLeftEquivCounit X (assocCounit Y W Z)).hom ▷ (braid X (Y ⊗ (W ⊗ Z)))) ⊗≫
        (assocCounit X Y (Z ⊗ W)).inv ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ braid X (Y ⊗ (W ⊗ Z))) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ braid X (Y ⊗ (W ⊗ Z))) ◁ ((assocUnit Y (W ⊗ Z) X).hom) ⊗≫
        (assocInv X Y (Z ⊗ W)) ◁ ((assocNat (𝟙 X) (𝟙 Y) (braid Z W)).inv ▷ (braid X (Y ⊗ (W ⊗ Z)) ≫ assoc Y (W ⊗ Z) X ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ braid Z W)) ◁ ((hexR X Y (W ⊗ Z)).hom ▷ (assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W)) ◁ ((whiskerNatRight (braidNat (𝟙 X) (𝟙 Y)) (braid Z W)).hom ▷ (assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W))) ◁ ((assocNat (𝟙 Y) (𝟙 X) (braid Z W)).hom ▷ ((𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W)) ≫ (𝟙 Y ⊗ₘ braid X (W ⊗ Z))) ◁ ((whiskerLeftEquivUnit Y (assocUnit W Z X)).hom ▷ (assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W))) ◁ ((whiskerLeftEquivCounit Y (assocCounit X W Z)).inv ▷ ((𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W)) ≫ (𝟙 Y ⊗ₘ assocInv X W Z)) ◁ ((tensorLeftIso₃₃ Y (hexR X W Z)).hom ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        𝟙 (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W)) ≫ (𝟙 Y ⊗ₘ assocInv X W Z) ≫ (𝟙 Y ⊗ₘ (braid X W ⊗ₘ 𝟙 Z)) ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X) := by
  calc _ = 𝟙 ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z)) ◁ ((assocNat (𝟙 Y) (braid X W) (𝟙 Z)).hom ▷ ((𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ assoc Y (X ⊗ W) Z) ◁ ((tensorLeftIso₃₃ Y (hexR X W Z)).inv ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z)) ◁ ((pentagonator Y X W Z).hom ▷ ((𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((assocNat (braid X Y) (𝟙 W) (𝟙 Z)).hom ▷ (assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ assoc (X ⊗ Y) W Z) ◁ ((tensorIdRight (braid X Y) W Z).hom ▷ (assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ assoc (X ⊗ Y) W Z) ◁ ((hexR X Y (W ⊗ Z)).inv ▷ ((𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((𝟙 (assoc (X ⊗ Y) W Z ≫ assoc X Y (W ⊗ Z)) ⊗≫
            (pentagonator X Y W Z).inv ⊗≫
            𝟙 ((assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ assoc Y W Z))) ▷ (braid X (Y ⊗ (W ⊗ Z)) ≫ assoc Y (W ⊗ Z) X ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ braid X (Y ⊗ (W ⊗ Z)) ≫ assoc Y (W ⊗ Z) X) ◁ ((whiskerLeftEquivUnit Y (assocUnit W Z X)).inv ▷ (assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ braid X (Y ⊗ (W ⊗ Z))) ◁ ((assocUnit Y (W ⊗ Z) X).inv) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z) ◁ ((whiskerRightEquivCounit (assocCounit X Y W) Z).hom ▷ (assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ braid X (Y ⊗ (W ⊗ Z)))) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z)) ◁ ((assocCounit X (Y ⊗ W) Z).hom ▷ ((𝟙 X ⊗ₘ assoc Y W Z) ≫ braid X (Y ⊗ (W ⊗ Z)))) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W))) ◁ ((whiskerLeftEquivCounit X (assocCounit Y W Z)).hom ▷ (braid X (Y ⊗ (W ⊗ Z)))) ⊗≫
        (assocCounit X Y (Z ⊗ W)).inv ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ braid X (Y ⊗ (W ⊗ Z))) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ braid X (Y ⊗ (W ⊗ Z))) ◁ ((assocUnit Y (W ⊗ Z) X).hom) ⊗≫
        (assocInv X Y (Z ⊗ W)) ◁ ((assocNat (𝟙 X) (𝟙 Y) (braid Z W)).inv ▷ (braid X (Y ⊗ (W ⊗ Z)) ≫ assoc Y (W ⊗ Z) X ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ braid Z W)) ◁ ((hexR X Y (W ⊗ Z)).hom ▷ (assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W)) ◁ ((whiskerNatRight (braidNat (𝟙 X) (𝟙 Y)) (braid Z W)).hom ▷ (assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W))) ◁ ((assocNat (𝟙 Y) (𝟙 X) (braid Z W)).hom ▷ ((𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W)) ≫ (𝟙 Y ⊗ₘ braid X (W ⊗ Z))) ◁ ((whiskerLeftEquivUnit Y (assocUnit W Z X)).hom ▷ (assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W))) ◁ ((whiskerLeftEquivCounit Y (assocCounit X W Z)).inv ▷ ((𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W)) ≫ (𝟙 Y ⊗ₘ assocInv X W Z)) ◁ ((tensorLeftIso₃₃ Y (hexR X W Z)).hom ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        𝟙 (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W)) ≫ (𝟙 Y ⊗ₘ assocInv X W Z) ≫ (𝟙 Y ⊗ₘ (braid X W ⊗ₘ 𝟙 Z)) ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X) := by bicategory
    _ = 𝟙 ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z)) ◁ ((assocNat (𝟙 Y) (braid X W) (𝟙 Z)).hom ▷ ((𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ assoc Y (X ⊗ W) Z) ◁ ((tensorLeftIso₃₃ Y (hexR X W Z)).inv ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z)) ◁ ((pentagonator Y X W Z).hom ▷ ((𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((assocNat (braid X Y) (𝟙 W) (𝟙 Z)).hom ▷ (assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ assoc (X ⊗ Y) W Z) ◁ ((tensorIdRight (braid X Y) W Z).hom ▷ (assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ assoc (X ⊗ Y) W Z) ◁ ((hexR X Y (W ⊗ Z)).inv ▷ ((𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((varSrcLast (assocUnit X Y (W ⊗ Z)) ((pentagonator X Y W Z).symm)).hom ▷ (assoc X Y (W ⊗ Z) ≫ braid X (Y ⊗ (W ⊗ Z)) ≫ assoc Y (W ⊗ Z) X ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ assoc Y W Z)) ◁ (((assocCounit X Y (W ⊗ Z)).hom ▷ (braid X (Y ⊗ (W ⊗ Z)) ≫ assoc Y (W ⊗ Z) X) ▷ _ ≫ _ ◁ (whiskerLeftEquivUnit Y (assocUnit W Z X)).inv) ▷ (assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ braid X (Y ⊗ (W ⊗ Z))) ◁ ((assocUnit Y (W ⊗ Z) X).inv) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z) ◁ ((whiskerRightEquivCounit (assocCounit X Y W) Z).hom ▷ (assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ braid X (Y ⊗ (W ⊗ Z)))) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z)) ◁ ((assocCounit X (Y ⊗ W) Z).hom ▷ ((𝟙 X ⊗ₘ assoc Y W Z) ≫ braid X (Y ⊗ (W ⊗ Z)))) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W))) ◁ ((whiskerLeftEquivCounit X (assocCounit Y W Z)).hom ▷ (braid X (Y ⊗ (W ⊗ Z)))) ⊗≫
        (assocCounit X Y (Z ⊗ W)).inv ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ braid X (Y ⊗ (W ⊗ Z))) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ braid X (Y ⊗ (W ⊗ Z))) ◁ ((assocUnit Y (W ⊗ Z) X).hom) ⊗≫
        (assocInv X Y (Z ⊗ W)) ◁ ((assocNat (𝟙 X) (𝟙 Y) (braid Z W)).inv ▷ (braid X (Y ⊗ (W ⊗ Z)) ≫ assoc Y (W ⊗ Z) X ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ braid Z W)) ◁ ((hexR X Y (W ⊗ Z)).hom ▷ (assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W)) ◁ ((whiskerNatRight (braidNat (𝟙 X) (𝟙 Y)) (braid Z W)).hom ▷ (assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W))) ◁ ((assocNat (𝟙 Y) (𝟙 X) (braid Z W)).hom ▷ ((𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W)) ≫ (𝟙 Y ⊗ₘ braid X (W ⊗ Z))) ◁ ((whiskerLeftEquivUnit Y (assocUnit W Z X)).hom ▷ (assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W))) ◁ ((whiskerLeftEquivCounit Y (assocCounit X W Z)).inv ▷ ((𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W)) ≫ (𝟙 Y ⊗ₘ assocInv X W Z)) ◁ ((tensorLeftIso₃₃ Y (hexR X W Z)).hom ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        𝟙 (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W)) ≫ (𝟙 Y ⊗ₘ assocInv X W Z) ≫ (𝟙 Y ⊗ₘ (braid X W ⊗ₘ 𝟙 Z)) ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X) := by
      conv_lhs => rw [slideBoundaryAiL_window₁ X Y Z W]
      bicategory
    _ = 𝟙 ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z)) ◁ ((assocNat (𝟙 Y) (braid X W) (𝟙 Z)).hom ▷ ((𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ assoc Y (X ⊗ W) Z) ◁ ((tensorLeftIso₃₃ Y (hexR X W Z)).inv ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z)) ◁ ((pentagonator Y X W Z).hom ▷ ((𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((assocNat (braid X Y) (𝟙 W) (𝟙 Z)).hom ▷ (assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ assoc (X ⊗ Y) W Z) ◁ ((tensorIdRight (braid X Y) W Z).hom ▷ (assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ assoc (X ⊗ Y) W Z) ◁ ((hexR X Y (W ⊗ Z)).inv ▷ ((𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((varSrcLast (assocUnit X Y (W ⊗ Z)) ((pentagonator X Y W Z).symm)).hom ▷ (assoc X Y (W ⊗ Z) ≫ braid X (Y ⊗ (W ⊗ Z)) ≫ assoc Y (W ⊗ Z) X ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ assocInv X Y (W ⊗ Z) ≫ assoc X Y (W ⊗ Z) ≫ braid X (Y ⊗ (W ⊗ Z)) ≫ assoc Y (W ⊗ Z) X) ◁ ((whiskerLeftEquivUnit Y (assocUnit W Z X)).inv ▷ (assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ assoc Y W Z)) ◁ (((assocCounit X Y (W ⊗ Z)).hom ▷ (braid X (Y ⊗ (W ⊗ Z))) ▷ _ ≫ _ ◁ (assocUnit Y (W ⊗ Z) X).inv)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z) ◁ ((whiskerRightEquivCounit (assocCounit X Y W) Z).hom ▷ (assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ braid X (Y ⊗ (W ⊗ Z)))) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z)) ◁ ((assocCounit X (Y ⊗ W) Z).hom ▷ ((𝟙 X ⊗ₘ assoc Y W Z) ≫ braid X (Y ⊗ (W ⊗ Z)))) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W))) ◁ ((whiskerLeftEquivCounit X (assocCounit Y W Z)).hom ▷ (braid X (Y ⊗ (W ⊗ Z)))) ⊗≫
        (assocCounit X Y (Z ⊗ W)).inv ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ braid X (Y ⊗ (W ⊗ Z))) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ braid X (Y ⊗ (W ⊗ Z))) ◁ ((assocUnit Y (W ⊗ Z) X).hom) ⊗≫
        (assocInv X Y (Z ⊗ W)) ◁ ((assocNat (𝟙 X) (𝟙 Y) (braid Z W)).inv ▷ (braid X (Y ⊗ (W ⊗ Z)) ≫ assoc Y (W ⊗ Z) X ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ braid Z W)) ◁ ((hexR X Y (W ⊗ Z)).hom ▷ (assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W)) ◁ ((whiskerNatRight (braidNat (𝟙 X) (𝟙 Y)) (braid Z W)).hom ▷ (assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W))) ◁ ((assocNat (𝟙 Y) (𝟙 X) (braid Z W)).hom ▷ ((𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W)) ≫ (𝟙 Y ⊗ₘ braid X (W ⊗ Z))) ◁ ((whiskerLeftEquivUnit Y (assocUnit W Z X)).hom ▷ (assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W))) ◁ ((whiskerLeftEquivCounit Y (assocCounit X W Z)).inv ▷ ((𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W)) ≫ (𝟙 Y ⊗ₘ assocInv X W Z)) ◁ ((tensorLeftIso₃₃ Y (hexR X W Z)).hom ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        𝟙 (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W)) ≫ (𝟙 Y ⊗ₘ assocInv X W Z) ≫ (𝟙 Y ⊗ₘ (braid X W ⊗ₘ 𝟙 Z)) ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X) := by
      conv_lhs => rw [← whisker_exchange]
      bicategory
    _ = _ := by
      conv_lhs => rw [← whisker_exchange]
      bicategory

/-- Moves 4–6 of the boundary A′|L: `epsXYWZ` and `c5u2⁻¹` are exchanged; `epsXYWZ` and `c5u1⁻¹` are exchanged; `epsXYWZ` and `m3` are exchanged. -/
theorem slideBoundaryAiL_moves₂ (X Y Z W : B) :
    𝟙 ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z)) ◁ ((assocNat (𝟙 Y) (braid X W) (𝟙 Z)).hom ▷ ((𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ assoc Y (X ⊗ W) Z) ◁ ((tensorLeftIso₃₃ Y (hexR X W Z)).inv ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z)) ◁ ((pentagonator Y X W Z).hom ▷ ((𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((assocNat (braid X Y) (𝟙 W) (𝟙 Z)).hom ▷ (assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ assoc (X ⊗ Y) W Z) ◁ ((tensorIdRight (braid X Y) W Z).hom ▷ (assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ assoc (X ⊗ Y) W Z) ◁ ((hexR X Y (W ⊗ Z)).inv ▷ ((𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((varSrcLast (assocUnit X Y (W ⊗ Z)) ((pentagonator X Y W Z).symm)).hom ▷ (assoc X Y (W ⊗ Z) ≫ braid X (Y ⊗ (W ⊗ Z)) ≫ assoc Y (W ⊗ Z) X ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ assocInv X Y (W ⊗ Z) ≫ assoc X Y (W ⊗ Z) ≫ braid X (Y ⊗ (W ⊗ Z)) ≫ assoc Y (W ⊗ Z) X) ◁ ((whiskerLeftEquivUnit Y (assocUnit W Z X)).inv ▷ (assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ assocInv X Y (W ⊗ Z) ≫ assoc X Y (W ⊗ Z) ≫ braid X (Y ⊗ (W ⊗ Z))) ◁ ((assocUnit Y (W ⊗ Z) X).inv) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ assoc Y W Z)) ◁ ((assocCounit X Y (W ⊗ Z)).hom ▷ (braid X (Y ⊗ (W ⊗ Z)))) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z) ◁ ((whiskerRightEquivCounit (assocCounit X Y W) Z).hom ▷ (assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ braid X (Y ⊗ (W ⊗ Z)))) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z)) ◁ ((assocCounit X (Y ⊗ W) Z).hom ▷ ((𝟙 X ⊗ₘ assoc Y W Z) ≫ braid X (Y ⊗ (W ⊗ Z)))) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W))) ◁ ((whiskerLeftEquivCounit X (assocCounit Y W Z)).hom ▷ (braid X (Y ⊗ (W ⊗ Z)))) ⊗≫
        (assocCounit X Y (Z ⊗ W)).inv ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ braid X (Y ⊗ (W ⊗ Z))) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ braid X (Y ⊗ (W ⊗ Z))) ◁ ((assocUnit Y (W ⊗ Z) X).hom) ⊗≫
        (assocInv X Y (Z ⊗ W)) ◁ ((assocNat (𝟙 X) (𝟙 Y) (braid Z W)).inv ▷ (braid X (Y ⊗ (W ⊗ Z)) ≫ assoc Y (W ⊗ Z) X ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ braid Z W)) ◁ ((hexR X Y (W ⊗ Z)).hom ▷ (assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W)) ◁ ((whiskerNatRight (braidNat (𝟙 X) (𝟙 Y)) (braid Z W)).hom ▷ (assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W))) ◁ ((assocNat (𝟙 Y) (𝟙 X) (braid Z W)).hom ▷ ((𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W)) ≫ (𝟙 Y ⊗ₘ braid X (W ⊗ Z))) ◁ ((whiskerLeftEquivUnit Y (assocUnit W Z X)).hom ▷ (assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W))) ◁ ((whiskerLeftEquivCounit Y (assocCounit X W Z)).inv ▷ ((𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W)) ≫ (𝟙 Y ⊗ₘ assocInv X W Z)) ◁ ((tensorLeftIso₃₃ Y (hexR X W Z)).hom ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        𝟙 (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W)) ≫ (𝟙 Y ⊗ₘ assocInv X W Z) ≫ (𝟙 Y ⊗ₘ (braid X W ⊗ₘ 𝟙 Z)) ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X) =
    𝟙 ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z)) ◁ ((assocNat (𝟙 Y) (braid X W) (𝟙 Z)).hom ▷ ((𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ assoc Y (X ⊗ W) Z) ◁ ((tensorLeftIso₃₃ Y (hexR X W Z)).inv ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z)) ◁ ((pentagonator Y X W Z).hom ▷ ((𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((assocNat (braid X Y) (𝟙 W) (𝟙 Z)).hom ▷ (assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ assoc (X ⊗ Y) W Z) ◁ ((tensorIdRight (braid X Y) W Z).hom ▷ (assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ assoc (X ⊗ Y) W Z) ◁ ((hexR X Y (W ⊗ Z)).inv ▷ ((𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((varSrcLast (assocUnit X Y (W ⊗ Z)) ((pentagonator X Y W Z).symm)).hom ▷ (assoc X Y (W ⊗ Z) ≫ braid X (Y ⊗ (W ⊗ Z)) ≫ assoc Y (W ⊗ Z) X ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ assocInv X Y (W ⊗ Z) ≫ assoc X Y (W ⊗ Z) ≫ braid X (Y ⊗ (W ⊗ Z)) ≫ assoc Y (W ⊗ Z) X) ◁ ((whiskerLeftEquivUnit Y (assocUnit W Z X)).inv ▷ (assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ assocInv X Y (W ⊗ Z) ≫ assoc X Y (W ⊗ Z) ≫ braid X (Y ⊗ (W ⊗ Z))) ◁ ((assocUnit Y (W ⊗ Z) X).inv) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z) ◁ ((whiskerRightEquivCounit (assocCounit X Y W) Z).hom ▷ (assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ assocInv X Y (W ⊗ Z) ≫ assoc X Y (W ⊗ Z) ≫ braid X (Y ⊗ (W ⊗ Z)))) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z)) ◁ ((assocCounit X (Y ⊗ W) Z).hom ▷ ((𝟙 X ⊗ₘ assoc Y W Z) ≫ assocInv X Y (W ⊗ Z) ≫ assoc X Y (W ⊗ Z) ≫ braid X (Y ⊗ (W ⊗ Z)))) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W))) ◁ ((whiskerLeftEquivCounit X (assocCounit Y W Z)).hom ▷ (assocInv X Y (W ⊗ Z) ≫ assoc X Y (W ⊗ Z) ≫ braid X (Y ⊗ (W ⊗ Z)))) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W))) ◁ ((assocCounit X Y (W ⊗ Z)).hom ▷ (braid X (Y ⊗ (W ⊗ Z)))) ⊗≫
        (assocCounit X Y (Z ⊗ W)).inv ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ braid X (Y ⊗ (W ⊗ Z))) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ braid X (Y ⊗ (W ⊗ Z))) ◁ ((assocUnit Y (W ⊗ Z) X).hom) ⊗≫
        (assocInv X Y (Z ⊗ W)) ◁ ((assocNat (𝟙 X) (𝟙 Y) (braid Z W)).inv ▷ (braid X (Y ⊗ (W ⊗ Z)) ≫ assoc Y (W ⊗ Z) X ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ braid Z W)) ◁ ((hexR X Y (W ⊗ Z)).hom ▷ (assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W)) ◁ ((whiskerNatRight (braidNat (𝟙 X) (𝟙 Y)) (braid Z W)).hom ▷ (assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W))) ◁ ((assocNat (𝟙 Y) (𝟙 X) (braid Z W)).hom ▷ ((𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W)) ≫ (𝟙 Y ⊗ₘ braid X (W ⊗ Z))) ◁ ((whiskerLeftEquivUnit Y (assocUnit W Z X)).hom ▷ (assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W))) ◁ ((whiskerLeftEquivCounit Y (assocCounit X W Z)).inv ▷ ((𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W)) ≫ (𝟙 Y ⊗ₘ assocInv X W Z)) ◁ ((tensorLeftIso₃₃ Y (hexR X W Z)).hom ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        𝟙 (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W)) ≫ (𝟙 Y ⊗ₘ assocInv X W Z) ≫ (𝟙 Y ⊗ₘ (braid X W ⊗ₘ 𝟙 Z)) ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X) := by
  calc _ = 𝟙 ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z)) ◁ ((assocNat (𝟙 Y) (braid X W) (𝟙 Z)).hom ▷ ((𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ assoc Y (X ⊗ W) Z) ◁ ((tensorLeftIso₃₃ Y (hexR X W Z)).inv ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z)) ◁ ((pentagonator Y X W Z).hom ▷ ((𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((assocNat (braid X Y) (𝟙 W) (𝟙 Z)).hom ▷ (assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ assoc (X ⊗ Y) W Z) ◁ ((tensorIdRight (braid X Y) W Z).hom ▷ (assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ assoc (X ⊗ Y) W Z) ◁ ((hexR X Y (W ⊗ Z)).inv ▷ ((𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((varSrcLast (assocUnit X Y (W ⊗ Z)) ((pentagonator X Y W Z).symm)).hom ▷ (assoc X Y (W ⊗ Z) ≫ braid X (Y ⊗ (W ⊗ Z)) ≫ assoc Y (W ⊗ Z) X ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ assocInv X Y (W ⊗ Z) ≫ assoc X Y (W ⊗ Z) ≫ braid X (Y ⊗ (W ⊗ Z)) ≫ assoc Y (W ⊗ Z) X) ◁ ((whiskerLeftEquivUnit Y (assocUnit W Z X)).inv ▷ (assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ assocInv X Y (W ⊗ Z) ≫ assoc X Y (W ⊗ Z) ≫ braid X (Y ⊗ (W ⊗ Z))) ◁ ((assocUnit Y (W ⊗ Z) X).inv) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z) ◁ ((_ ◁ (assocCounit X Y (W ⊗ Z)).hom ≫ (whiskerRightEquivCounit (assocCounit X Y W) Z).hom ▷ (assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ assoc Y W Z)) ▷ _) ▷ (braid X (Y ⊗ (W ⊗ Z)))) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z)) ◁ ((assocCounit X (Y ⊗ W) Z).hom ▷ ((𝟙 X ⊗ₘ assoc Y W Z) ≫ braid X (Y ⊗ (W ⊗ Z)))) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W))) ◁ ((whiskerLeftEquivCounit X (assocCounit Y W Z)).hom ▷ (braid X (Y ⊗ (W ⊗ Z)))) ⊗≫
        (assocCounit X Y (Z ⊗ W)).inv ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ braid X (Y ⊗ (W ⊗ Z))) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ braid X (Y ⊗ (W ⊗ Z))) ◁ ((assocUnit Y (W ⊗ Z) X).hom) ⊗≫
        (assocInv X Y (Z ⊗ W)) ◁ ((assocNat (𝟙 X) (𝟙 Y) (braid Z W)).inv ▷ (braid X (Y ⊗ (W ⊗ Z)) ≫ assoc Y (W ⊗ Z) X ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ braid Z W)) ◁ ((hexR X Y (W ⊗ Z)).hom ▷ (assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W)) ◁ ((whiskerNatRight (braidNat (𝟙 X) (𝟙 Y)) (braid Z W)).hom ▷ (assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W))) ◁ ((assocNat (𝟙 Y) (𝟙 X) (braid Z W)).hom ▷ ((𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W)) ≫ (𝟙 Y ⊗ₘ braid X (W ⊗ Z))) ◁ ((whiskerLeftEquivUnit Y (assocUnit W Z X)).hom ▷ (assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W))) ◁ ((whiskerLeftEquivCounit Y (assocCounit X W Z)).inv ▷ ((𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W)) ≫ (𝟙 Y ⊗ₘ assocInv X W Z)) ◁ ((tensorLeftIso₃₃ Y (hexR X W Z)).hom ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        𝟙 (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W)) ≫ (𝟙 Y ⊗ₘ assocInv X W Z) ≫ (𝟙 Y ⊗ₘ (braid X W ⊗ₘ 𝟙 Z)) ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X) := by bicategory
    _ = 𝟙 ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z)) ◁ ((assocNat (𝟙 Y) (braid X W) (𝟙 Z)).hom ▷ ((𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ assoc Y (X ⊗ W) Z) ◁ ((tensorLeftIso₃₃ Y (hexR X W Z)).inv ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z)) ◁ ((pentagonator Y X W Z).hom ▷ ((𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((assocNat (braid X Y) (𝟙 W) (𝟙 Z)).hom ▷ (assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ assoc (X ⊗ Y) W Z) ◁ ((tensorIdRight (braid X Y) W Z).hom ▷ (assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ assoc (X ⊗ Y) W Z) ◁ ((hexR X Y (W ⊗ Z)).inv ▷ ((𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((varSrcLast (assocUnit X Y (W ⊗ Z)) ((pentagonator X Y W Z).symm)).hom ▷ (assoc X Y (W ⊗ Z) ≫ braid X (Y ⊗ (W ⊗ Z)) ≫ assoc Y (W ⊗ Z) X ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ assocInv X Y (W ⊗ Z) ≫ assoc X Y (W ⊗ Z) ≫ braid X (Y ⊗ (W ⊗ Z)) ≫ assoc Y (W ⊗ Z) X) ◁ ((whiskerLeftEquivUnit Y (assocUnit W Z X)).inv ▷ (assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ assocInv X Y (W ⊗ Z) ≫ assoc X Y (W ⊗ Z) ≫ braid X (Y ⊗ (W ⊗ Z))) ◁ ((assocUnit Y (W ⊗ Z) X).inv) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z) ◁ ((whiskerRightEquivCounit (assocCounit X Y W) Z).hom ▷ (assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ assocInv X Y (W ⊗ Z) ≫ assoc X Y (W ⊗ Z) ≫ braid X (Y ⊗ (W ⊗ Z)))) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z)) ◁ ((_ ◁ (assocCounit X Y (W ⊗ Z)).hom ≫ (assocCounit X (Y ⊗ W) Z).hom ▷ ((𝟙 X ⊗ₘ assoc Y W Z)) ▷ _) ▷ (braid X (Y ⊗ (W ⊗ Z)))) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W))) ◁ ((whiskerLeftEquivCounit X (assocCounit Y W Z)).hom ▷ (braid X (Y ⊗ (W ⊗ Z)))) ⊗≫
        (assocCounit X Y (Z ⊗ W)).inv ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ braid X (Y ⊗ (W ⊗ Z))) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ braid X (Y ⊗ (W ⊗ Z))) ◁ ((assocUnit Y (W ⊗ Z) X).hom) ⊗≫
        (assocInv X Y (Z ⊗ W)) ◁ ((assocNat (𝟙 X) (𝟙 Y) (braid Z W)).inv ▷ (braid X (Y ⊗ (W ⊗ Z)) ≫ assoc Y (W ⊗ Z) X ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ braid Z W)) ◁ ((hexR X Y (W ⊗ Z)).hom ▷ (assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W)) ◁ ((whiskerNatRight (braidNat (𝟙 X) (𝟙 Y)) (braid Z W)).hom ▷ (assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W))) ◁ ((assocNat (𝟙 Y) (𝟙 X) (braid Z W)).hom ▷ ((𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W)) ≫ (𝟙 Y ⊗ₘ braid X (W ⊗ Z))) ◁ ((whiskerLeftEquivUnit Y (assocUnit W Z X)).hom ▷ (assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W))) ◁ ((whiskerLeftEquivCounit Y (assocCounit X W Z)).inv ▷ ((𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W)) ≫ (𝟙 Y ⊗ₘ assocInv X W Z)) ◁ ((tensorLeftIso₃₃ Y (hexR X W Z)).hom ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        𝟙 (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W)) ≫ (𝟙 Y ⊗ₘ assocInv X W Z) ≫ (𝟙 Y ⊗ₘ (braid X W ⊗ₘ 𝟙 Z)) ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X) := by
      conv_lhs => rw [whisker_exchange]
      bicategory
    _ = 𝟙 ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z)) ◁ ((assocNat (𝟙 Y) (braid X W) (𝟙 Z)).hom ▷ ((𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ assoc Y (X ⊗ W) Z) ◁ ((tensorLeftIso₃₃ Y (hexR X W Z)).inv ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z)) ◁ ((pentagonator Y X W Z).hom ▷ ((𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((assocNat (braid X Y) (𝟙 W) (𝟙 Z)).hom ▷ (assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ assoc (X ⊗ Y) W Z) ◁ ((tensorIdRight (braid X Y) W Z).hom ▷ (assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ assoc (X ⊗ Y) W Z) ◁ ((hexR X Y (W ⊗ Z)).inv ▷ ((𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((varSrcLast (assocUnit X Y (W ⊗ Z)) ((pentagonator X Y W Z).symm)).hom ▷ (assoc X Y (W ⊗ Z) ≫ braid X (Y ⊗ (W ⊗ Z)) ≫ assoc Y (W ⊗ Z) X ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ assocInv X Y (W ⊗ Z) ≫ assoc X Y (W ⊗ Z) ≫ braid X (Y ⊗ (W ⊗ Z)) ≫ assoc Y (W ⊗ Z) X) ◁ ((whiskerLeftEquivUnit Y (assocUnit W Z X)).inv ▷ (assocInv Y (W ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ assocInv X Y (W ⊗ Z) ≫ assoc X Y (W ⊗ Z) ≫ braid X (Y ⊗ (W ⊗ Z))) ◁ ((assocUnit Y (W ⊗ Z) X).inv) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z) ◁ ((whiskerRightEquivCounit (assocCounit X Y W) Z).hom ▷ (assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ assocInv X Y (W ⊗ Z) ≫ assoc X Y (W ⊗ Z) ≫ braid X (Y ⊗ (W ⊗ Z)))) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z)) ◁ ((assocCounit X (Y ⊗ W) Z).hom ▷ ((𝟙 X ⊗ₘ assoc Y W Z) ≫ assocInv X Y (W ⊗ Z) ≫ assoc X Y (W ⊗ Z) ≫ braid X (Y ⊗ (W ⊗ Z)))) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W))) ◁ ((_ ◁ (assocCounit X Y (W ⊗ Z)).hom ≫ (whiskerLeftEquivCounit X (assocCounit Y W Z)).hom ▷ _) ▷ (braid X (Y ⊗ (W ⊗ Z)))) ⊗≫
        (assocCounit X Y (Z ⊗ W)).inv ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ braid X (Y ⊗ (W ⊗ Z))) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ braid X (Y ⊗ (W ⊗ Z))) ◁ ((assocUnit Y (W ⊗ Z) X).hom) ⊗≫
        (assocInv X Y (Z ⊗ W)) ◁ ((assocNat (𝟙 X) (𝟙 Y) (braid Z W)).inv ▷ (braid X (Y ⊗ (W ⊗ Z)) ≫ assoc Y (W ⊗ Z) X ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ braid Z W)) ◁ ((hexR X Y (W ⊗ Z)).hom ▷ (assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W)) ◁ ((whiskerNatRight (braidNat (𝟙 X) (𝟙 Y)) (braid Z W)).hom ▷ (assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W))) ◁ ((assocNat (𝟙 Y) (𝟙 X) (braid Z W)).hom ▷ ((𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W)) ≫ (𝟙 Y ⊗ₘ braid X (W ⊗ Z))) ◁ ((whiskerLeftEquivUnit Y (assocUnit W Z X)).hom ▷ (assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W))) ◁ ((whiskerLeftEquivCounit Y (assocCounit X W Z)).inv ▷ ((𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ (𝟙 Y ⊗ₘ assoc W Z X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W)) ≫ (𝟙 Y ⊗ₘ assocInv X W Z)) ◁ ((tensorLeftIso₃₃ Y (hexR X W Z)).hom ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
        𝟙 (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W)) ≫ (𝟙 Y ⊗ₘ assocInv X W Z) ≫ (𝟙 Y ⊗ₘ (braid X W ⊗ₘ 𝟙 Z)) ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X) := by
      conv_lhs => rw [whisker_exchange]
      bicategory
    _ = _ := by
      conv_lhs => rw [whisker_exchange]
      bicategory

end BraidedMonoidalBicategory
end Cattrace
