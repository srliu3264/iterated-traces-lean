import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideBoundaryRAiM1

/-!
# BRK-B(R|A′), the boundary between the Breen slide of `b ⊗ Z` and the slide across `a•` — moves 7–12 of 17

Part module of the brick BRK-B(R|A′), `slideBoundaryRAi_eq_NF` (G1 hand SU2, 2026-12-02; used by `lem_cyclic_shift_braiding_syllepsis_compat`,
Stage 3, normal form of `Λ_R`), generic in a symmetric monoidal bicategory and in the letters `X Y Z W`. When a strand `X` slides across a word that contains the letters `a•_{Y,W,Z}` and `b_{Y,W} ⊗ Z` next to each other, it first passes
`b_{Y,W} ⊗ Z` (the right-whiskered Breen slide `slideWhiskerRightFreeBreen X Y W Z`, its Yang–Baxter opened by YB-R) and then `a•_{Y,W,Z}`
(the BRK-A′ slide in normal form, `slideAssocInvNF X Y W Z`). The closing hexagons of the first slide, `(tensorRightIso₃₃ (hexR X Y W) Z)⁻¹`
and `(hexR X (Y ⊗ W) Z)⁻¹`, are the opening hexagons of the second (BRK-A's faces 5 and 2); they cancel, and so do the two counit pairs,
after three mate rewrites of the unit frames (kit BrickSlideBoundaryRAiK).
This module: a part of the hom-level move chain on the bare window (the letters the boundary's cells act on). A move is a rewrite of a
window of consecutive cells by a mate, the cancellation of an inverse pair, or the exchange of two groups of cells that act on disjoint
letters (one `whisker_exchange`); each theorem is a calc through the pinned forms of its moves.

Names of the cells in the docstrings: `c5f1 … c5f5` are BRK-A's faces 1–5 of the slide across `a•` (brick letters `X Y W Z`; `c5f3a c5f3b`
the two halves of face 3) and `c5u1 … c5u4` its four unit insertions; `m1` is the unit of `a_{Y,W,Z} ⊗ X`; `h4 h5 h7` are the `a`-squares
and the far move of the Breen slide, `k2` its unit, `o2c5` the removal of the unit pair of its Yang–Baxter opening; `N1` is the `a•`-square
`assocInvNat (braid Y W) (𝟙 Z) (𝟙 X)`, `etaYW` the unit of `a_{Y⊗W,Z,X}`, `F0p` and `G1` the first variations of `π⁻¹_{Y,W,Z,X}` and
`π_{Y,W,X,Z}`; `⁻¹` marks the inverse cell.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
/-- The window `c5f1 etaYW⁻¹`: `π_{Y,W,Z,X}` followed by the removal of the unit pair `a_{Y⊗W,Z,X} a•` in front of it is the inverse of the first variation of `π⁻¹_{Y,W,Z,X}` along `a•_{Y⊗W,Z,X}` (the zigzag of `a ⊣ a•`). -/
theorem slideBoundaryRAi_window₂ (X Y Z W : B) :
    𝟙 (assoc (Y ⊗ W) Z X ≫ assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ assoc Y (W ⊗ Z) X ≫ (𝟙 Y ⊗ₘ assoc W Z X)) ⊗≫
            (assoc (Y ⊗ W) Z X ≫ assocInv (Y ⊗ W) Z X) ◁ ((pentagonator Y W Z X).hom) ⊗≫
            (assocUnit (Y ⊗ W) Z X).inv ▷ (assoc (Y ⊗ W) Z X ≫ assoc Y W (Z ⊗ X)) ⊗≫
            𝟙 (assoc (Y ⊗ W) Z X ≫ assoc Y W (Z ⊗ X)) =
    𝟙 (assoc (Y ⊗ W) Z X ≫ assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ assoc Y (W ⊗ Z) X ≫ (𝟙 Y ⊗ₘ assoc W Z X)) ⊗≫
            (assoc (Y ⊗ W) Z X) ◁ ((varSrcFirst (assocCounit (Y ⊗ W) Z X) ((pentagonator Y W Z X).symm)).inv) ⊗≫
            𝟙 (assoc (Y ⊗ W) Z X ≫ assoc Y W (Z ⊗ X)) := by
  calc _ = 𝟙 (assoc (Y ⊗ W) Z X ≫ assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ assoc Y (W ⊗ Z) X ≫ (𝟙 Y ⊗ₘ assoc W Z X)) ⊗≫ ((assoc (Y ⊗ W) Z X ≫ assocInv (Y ⊗ W) Z X) ◁ (pentagonator Y W Z X).hom ⊗≫
        ((assocUnit (Y ⊗ W) Z X).inv ▷ assoc (Y ⊗ W) Z X) ▷ assoc Y W (Z ⊗ X)) ⊗≫ 𝟙 (assoc (Y ⊗ W) Z X ≫ assoc Y W (Z ⊗ X)) := by bicategory
    _ = 𝟙 (assoc (Y ⊗ W) Z X ≫ assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ assoc Y (W ⊗ Z) X ≫ (𝟙 Y ⊗ₘ assoc W Z X)) ⊗≫ ((assoc (Y ⊗ W) Z X ≫ assocInv (Y ⊗ W) Z X) ◁ (pentagonator Y W Z X).hom ⊗≫
        (((α_ (assoc (Y ⊗ W) Z X) (assocInv (Y ⊗ W) Z X) (assoc (Y ⊗ W) Z X)).hom ≫ assoc (Y ⊗ W) Z X ◁ (assocCounit (Y ⊗ W) Z X).hom ≫
          (ρ_ (assoc (Y ⊗ W) Z X)).hom ≫ (λ_ (assoc (Y ⊗ W) Z X)).inv) ▷ assoc Y W (Z ⊗ X))) ⊗≫ 𝟙 (assoc (Y ⊗ W) Z X ≫ assoc Y W (Z ⊗ X)) := by
          rw [Cattrace.MonoidalBicategory.assocUnit_inv_whiskerRight_eq]
    _ = _ := by
          simp only [varSrcFirst, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
          bicategory

/-- Moves 7–9 of the boundary R|A′: the window `c5f1 etaYW⁻¹` is rewritten to `F0p⁻¹` by `slideBoundaryRAi_window₂`; `c5f2⁻¹` and `N1 m1` are exchanged; `c5f2⁻¹` and `c5u2` are exchanged. -/
theorem slideBoundaryRAi_moves₃ (X Y Z W : B) :
    𝟙 (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((tensorRightIso₃₃ (hexR X Y W) Z).inv ▷ ((assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z) ◁ ((whiskerRightEquivCounit (assocCounit X Y W) Z).hom ▷ ((braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ (assoc Y W X ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z)) ◁ ((whiskerRightEquivUnit (assocUnit Y W X) Z).inv ▷ (((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z)) ◁ ((assocNat (braid Y W) (𝟙 X) (𝟙 Z)).hom ▷ ((𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) ◁ ((whiskerNatLeft (braid Y W) (braidNat (𝟙 X) (𝟙 Z))).hom ▷ (assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z) ◁ ((hexR X (Y ⊗ W) Z).inv ▷ ((braid Y W ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 X)) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z) ≫ assoc (Y ⊗ W) Z X) ◁ ((assocInvNat (braid Y W) (𝟙 Z) (𝟙 X)).hom) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z) ≫ assoc (Y ⊗ W) Z X ≫ assocInv (Y ⊗ W) Z X) ◁ ((whiskerRightEquivUnit (assocUnit Y W Z) X).hom ▷ (((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z) ◁ ((whiskerRightEquivCounit (assocCounit X Y W) Z).inv ▷ (assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z) ≫ assoc (Y ⊗ W) Z X ≫ assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z) ≫ assoc (Y ⊗ W) Z X ≫ assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X)) ◁ ((assocUnit Y (W ⊗ Z) X).hom ▷ ((assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z) ≫ assoc (Y ⊗ W) Z X ≫ assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ assoc Y (W ⊗ Z) X) ◁ ((whiskerLeftEquivUnit Y (assocUnit W Z X)).hom ▷ (assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z) ≫ assoc (Y ⊗ W) Z X ≫ assocInv (Y ⊗ W) Z X) ◁ ((pentagonator Y W Z X).hom ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z)) ◁ ((assocUnit (Y ⊗ W) Z X).inv ▷ (assoc (Y ⊗ W) Z X ≫ assoc Y W (Z ⊗ X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z)) ◁ ((hexR X (Y ⊗ W) Z).hom ▷ (assoc Y W (Z ⊗ X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) ◁ ((tensorIdLeft Y W (braid X Z)).inv ▷ (assoc Y W (Z ⊗ X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) ◁ ((assocNat (𝟙 Y) (𝟙 W) (braid X Z)).hom ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z)) ◁ ((pentagonator Y W X Z).inv ▷ ((𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((tensorRightIso₃₃ (hexR X Y W) Z).hom ▷ (assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        𝟙 (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) =
    𝟙 (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((tensorRightIso₃₃ (hexR X Y W) Z).inv ▷ ((assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z) ◁ ((whiskerRightEquivCounit (assocCounit X Y W) Z).hom ▷ ((braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ (assoc Y W X ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z)) ◁ ((whiskerRightEquivUnit (assocUnit Y W X) Z).inv ▷ (((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z)) ◁ ((assocNat (braid Y W) (𝟙 X) (𝟙 Z)).hom ▷ ((𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) ◁ ((whiskerNatLeft (braid Y W) (braidNat (𝟙 X) (𝟙 Z))).hom ▷ (assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z)) ◁ ((assocInvNat (braid Y W) (𝟙 Z) (𝟙 X)).hom) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z) ≫ assocInv (Y ⊗ W) Z X) ◁ ((whiskerRightEquivUnit (assocUnit Y W Z) X).hom ▷ (((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z) ◁ ((whiskerRightEquivCounit (assocCounit X Y W) Z).inv ▷ ((braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z) ≫ assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z)) ◁ ((hexR X (Y ⊗ W) Z).inv ▷ (assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z) ≫ assoc (Y ⊗ W) Z X ≫ assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X)) ◁ ((assocUnit Y (W ⊗ Z) X).hom ▷ ((assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z) ≫ assoc (Y ⊗ W) Z X ≫ assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ assoc Y (W ⊗ Z) X) ◁ ((whiskerLeftEquivUnit Y (assocUnit W Z X)).hom ▷ (assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z) ≫ assoc (Y ⊗ W) Z X) ◁ ((varSrcFirst (assocCounit (Y ⊗ W) Z X) ((pentagonator Y W Z X).symm)).inv ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z)) ◁ ((hexR X (Y ⊗ W) Z).hom ▷ (assoc Y W (Z ⊗ X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) ◁ ((tensorIdLeft Y W (braid X Z)).inv ▷ (assoc Y W (Z ⊗ X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) ◁ ((assocNat (𝟙 Y) (𝟙 W) (braid X Z)).hom ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z)) ◁ ((pentagonator Y W X Z).inv ▷ ((𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((tensorRightIso₃₃ (hexR X Y W) Z).hom ▷ (assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        𝟙 (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) := by
  calc _ = 𝟙 (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((tensorRightIso₃₃ (hexR X Y W) Z).inv ▷ ((assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z) ◁ ((whiskerRightEquivCounit (assocCounit X Y W) Z).hom ▷ ((braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ (assoc Y W X ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z)) ◁ ((whiskerRightEquivUnit (assocUnit Y W X) Z).inv ▷ (((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z)) ◁ ((assocNat (braid Y W) (𝟙 X) (𝟙 Z)).hom ▷ ((𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) ◁ ((whiskerNatLeft (braid Y W) (braidNat (𝟙 X) (𝟙 Z))).hom ▷ (assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z) ◁ ((hexR X (Y ⊗ W) Z).inv ▷ ((braid Y W ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 X)) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z) ≫ assoc (Y ⊗ W) Z X) ◁ ((assocInvNat (braid Y W) (𝟙 Z) (𝟙 X)).hom) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z) ≫ assoc (Y ⊗ W) Z X ≫ assocInv (Y ⊗ W) Z X) ◁ ((whiskerRightEquivUnit (assocUnit Y W Z) X).hom ▷ (((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z) ◁ ((whiskerRightEquivCounit (assocCounit X Y W) Z).inv ▷ (assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z) ≫ assoc (Y ⊗ W) Z X ≫ assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z) ≫ assoc (Y ⊗ W) Z X ≫ assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X)) ◁ ((assocUnit Y (W ⊗ Z) X).hom ▷ ((assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z) ≫ assoc (Y ⊗ W) Z X ≫ assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ assoc Y (W ⊗ Z) X) ◁ ((whiskerLeftEquivUnit Y (assocUnit W Z X)).hom ▷ (assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z)) ◁ ((𝟙 (assoc (Y ⊗ W) Z X ≫ assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ assoc Y (W ⊗ Z) X ≫ (𝟙 Y ⊗ₘ assoc W Z X)) ⊗≫
            (assoc (Y ⊗ W) Z X ≫ assocInv (Y ⊗ W) Z X) ◁ ((pentagonator Y W Z X).hom) ⊗≫
            (assocUnit (Y ⊗ W) Z X).inv ▷ (assoc (Y ⊗ W) Z X ≫ assoc Y W (Z ⊗ X)) ⊗≫
            𝟙 (assoc (Y ⊗ W) Z X ≫ assoc Y W (Z ⊗ X))) ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z)) ◁ ((hexR X (Y ⊗ W) Z).hom ▷ (assoc Y W (Z ⊗ X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) ◁ ((tensorIdLeft Y W (braid X Z)).inv ▷ (assoc Y W (Z ⊗ X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) ◁ ((assocNat (𝟙 Y) (𝟙 W) (braid X Z)).hom ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z)) ◁ ((pentagonator Y W X Z).inv ▷ ((𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((tensorRightIso₃₃ (hexR X Y W) Z).hom ▷ (assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        𝟙 (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) := by bicategory
    _ = 𝟙 (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((tensorRightIso₃₃ (hexR X Y W) Z).inv ▷ ((assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z) ◁ ((whiskerRightEquivCounit (assocCounit X Y W) Z).hom ▷ ((braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ (assoc Y W X ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z)) ◁ ((whiskerRightEquivUnit (assocUnit Y W X) Z).inv ▷ (((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z)) ◁ ((assocNat (braid Y W) (𝟙 X) (𝟙 Z)).hom ▷ ((𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) ◁ ((whiskerNatLeft (braid Y W) (braidNat (𝟙 X) (𝟙 Z))).hom ▷ (assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z) ◁ (((hexR X (Y ⊗ W) Z).inv ▷ _ ≫ _ ◁ (𝟙 ((braid Y W ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 X)) ≫ assocInv (W ⊗ Y) Z X) ⊗≫
            (assocInvNat (braid Y W) (𝟙 Z) (𝟙 X)).hom ⊗≫
            (assocInv (Y ⊗ W) Z X) ◁ ((whiskerRightEquivUnit (assocUnit Y W Z) X).hom ▷ (((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
            𝟙 (assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))))) ⊗≫
        (assocInv X (Y ⊗ W) Z) ◁ ((whiskerRightEquivCounit (assocCounit X Y W) Z).inv ▷ (assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z) ≫ assoc (Y ⊗ W) Z X ≫ assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z) ≫ assoc (Y ⊗ W) Z X ≫ assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X)) ◁ ((assocUnit Y (W ⊗ Z) X).hom ▷ ((assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z) ≫ assoc (Y ⊗ W) Z X ≫ assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ assoc Y (W ⊗ Z) X) ◁ ((whiskerLeftEquivUnit Y (assocUnit W Z X)).hom ▷ (assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z) ≫ assoc (Y ⊗ W) Z X) ◁ ((varSrcFirst (assocCounit (Y ⊗ W) Z X) ((pentagonator Y W Z X).symm)).inv ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z)) ◁ ((hexR X (Y ⊗ W) Z).hom ▷ (assoc Y W (Z ⊗ X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) ◁ ((tensorIdLeft Y W (braid X Z)).inv ▷ (assoc Y W (Z ⊗ X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) ◁ ((assocNat (𝟙 Y) (𝟙 W) (braid X Z)).hom ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z)) ◁ ((pentagonator Y W X Z).inv ▷ ((𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((tensorRightIso₃₃ (hexR X Y W) Z).hom ▷ (assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        𝟙 (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) := by
      conv_lhs => rw [slideBoundaryRAi_window₂ X Y Z W]
      bicategory
    _ = 𝟙 (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((tensorRightIso₃₃ (hexR X Y W) Z).inv ▷ ((assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z) ◁ ((whiskerRightEquivCounit (assocCounit X Y W) Z).hom ▷ ((braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ (assoc Y W X ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z)) ◁ ((whiskerRightEquivUnit (assocUnit Y W X) Z).inv ▷ (((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z)) ◁ ((assocNat (braid Y W) (𝟙 X) (𝟙 Z)).hom ▷ ((𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) ◁ ((whiskerNatLeft (braid Y W) (braidNat (𝟙 X) (𝟙 Z))).hom ▷ (assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z)) ◁ ((assocInvNat (braid Y W) (𝟙 Z) (𝟙 X)).hom) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z) ≫ assocInv (Y ⊗ W) Z X) ◁ ((whiskerRightEquivUnit (assocUnit Y W Z) X).hom ▷ (((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z) ◁ ((_ ◁ (hexR X (Y ⊗ W) Z).inv ≫ (whiskerRightEquivCounit (assocCounit X Y W) Z).inv ▷ _) ▷ (assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z) ≫ assoc (Y ⊗ W) Z X ≫ assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X)) ◁ ((assocUnit Y (W ⊗ Z) X).hom ▷ ((assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z) ≫ assoc (Y ⊗ W) Z X ≫ assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ assoc Y (W ⊗ Z) X) ◁ ((whiskerLeftEquivUnit Y (assocUnit W Z X)).hom ▷ (assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z) ≫ assoc (Y ⊗ W) Z X) ◁ ((varSrcFirst (assocCounit (Y ⊗ W) Z X) ((pentagonator Y W Z X).symm)).inv ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z)) ◁ ((hexR X (Y ⊗ W) Z).hom ▷ (assoc Y W (Z ⊗ X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) ◁ ((tensorIdLeft Y W (braid X Z)).inv ▷ (assoc Y W (Z ⊗ X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) ◁ ((assocNat (𝟙 Y) (𝟙 W) (braid X Z)).hom ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z)) ◁ ((pentagonator Y W X Z).inv ▷ ((𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((tensorRightIso₃₃ (hexR X Y W) Z).hom ▷ (assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        𝟙 (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) := by
      conv_lhs => rw [← whisker_exchange]
      bicategory
    _ = _ := by
      conv_lhs => rw [whisker_exchange]
      bicategory

/-- Moves 10–12 of the boundary R|A′: `c5f2⁻¹` and `c5u3 c5u4 F0p⁻¹` are exchanged; `c5f2⁻¹` and `c5f2` cancel; `c5u2⁻¹` and `o2c5 h4 h5 N1 m1` are exchanged. -/
theorem slideBoundaryRAi_moves₄ (X Y Z W : B) :
    𝟙 (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((tensorRightIso₃₃ (hexR X Y W) Z).inv ▷ ((assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z) ◁ ((whiskerRightEquivCounit (assocCounit X Y W) Z).hom ▷ ((braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ (assoc Y W X ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z)) ◁ ((whiskerRightEquivUnit (assocUnit Y W X) Z).inv ▷ (((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z)) ◁ ((assocNat (braid Y W) (𝟙 X) (𝟙 Z)).hom ▷ ((𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) ◁ ((whiskerNatLeft (braid Y W) (braidNat (𝟙 X) (𝟙 Z))).hom ▷ (assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z)) ◁ ((assocInvNat (braid Y W) (𝟙 Z) (𝟙 X)).hom) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z) ≫ assocInv (Y ⊗ W) Z X) ◁ ((whiskerRightEquivUnit (assocUnit Y W Z) X).hom ▷ (((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z) ◁ ((whiskerRightEquivCounit (assocCounit X Y W) Z).inv ▷ ((braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z) ≫ assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z)) ◁ ((hexR X (Y ⊗ W) Z).inv ▷ (assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z) ≫ assoc (Y ⊗ W) Z X ≫ assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X)) ◁ ((assocUnit Y (W ⊗ Z) X).hom ▷ ((assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z) ≫ assoc (Y ⊗ W) Z X ≫ assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ assoc Y (W ⊗ Z) X) ◁ ((whiskerLeftEquivUnit Y (assocUnit W Z X)).hom ▷ (assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z) ≫ assoc (Y ⊗ W) Z X) ◁ ((varSrcFirst (assocCounit (Y ⊗ W) Z X) ((pentagonator Y W Z X).symm)).inv ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z)) ◁ ((hexR X (Y ⊗ W) Z).hom ▷ (assoc Y W (Z ⊗ X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) ◁ ((tensorIdLeft Y W (braid X Z)).inv ▷ (assoc Y W (Z ⊗ X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) ◁ ((assocNat (𝟙 Y) (𝟙 W) (braid X Z)).hom ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z)) ◁ ((pentagonator Y W X Z).inv ▷ ((𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((tensorRightIso₃₃ (hexR X Y W) Z).hom ▷ (assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        𝟙 (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) =
    𝟙 (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((tensorRightIso₃₃ (hexR X Y W) Z).inv ▷ ((assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z)) ◁ ((whiskerRightEquivUnit (assocUnit Y W X) Z).inv ▷ (((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z)) ◁ ((assocNat (braid Y W) (𝟙 X) (𝟙 Z)).hom ▷ ((𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) ◁ ((whiskerNatLeft (braid Y W) (braidNat (𝟙 X) (𝟙 Z))).hom ▷ (assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z)) ◁ ((assocInvNat (braid Y W) (𝟙 Z) (𝟙 X)).hom) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z) ≫ assocInv (Y ⊗ W) Z X) ◁ ((whiskerRightEquivUnit (assocUnit Y W Z) X).hom ▷ (((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z) ◁ ((whiskerRightEquivCounit (assocCounit X Y W) Z).hom ▷ ((braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z) ≫ assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z) ◁ ((whiskerRightEquivCounit (assocCounit X Y W) Z).inv ▷ ((braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z) ≫ assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z) ≫ assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X)) ◁ ((assocUnit Y (W ⊗ Z) X).hom ▷ ((assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z) ≫ assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ assoc Y (W ⊗ Z) X) ◁ ((whiskerLeftEquivUnit Y (assocUnit W Z X)).hom ▷ (assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z)) ◁ ((varSrcFirst (assocCounit (Y ⊗ W) Z X) ((pentagonator Y W Z X).symm)).inv ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) ◁ ((tensorIdLeft Y W (braid X Z)).inv ▷ (assoc Y W (Z ⊗ X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) ◁ ((assocNat (𝟙 Y) (𝟙 W) (braid X Z)).hom ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z)) ◁ ((pentagonator Y W X Z).inv ▷ ((𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((tensorRightIso₃₃ (hexR X Y W) Z).hom ▷ (assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        𝟙 (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) := by
  calc _ = 𝟙 (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((tensorRightIso₃₃ (hexR X Y W) Z).inv ▷ ((assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z) ◁ ((whiskerRightEquivCounit (assocCounit X Y W) Z).hom ▷ ((braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ (assoc Y W X ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z)) ◁ ((whiskerRightEquivUnit (assocUnit Y W X) Z).inv ▷ (((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z)) ◁ ((assocNat (braid Y W) (𝟙 X) (𝟙 Z)).hom ▷ ((𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) ◁ ((whiskerNatLeft (braid Y W) (braidNat (𝟙 X) (𝟙 Z))).hom ▷ (assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z)) ◁ ((assocInvNat (braid Y W) (𝟙 Z) (𝟙 X)).hom) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z) ≫ assocInv (Y ⊗ W) Z X) ◁ ((whiskerRightEquivUnit (assocUnit Y W Z) X).hom ▷ (((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z) ◁ ((whiskerRightEquivCounit (assocCounit X Y W) Z).inv ▷ ((braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z) ≫ assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z)) ◁ (((hexR X (Y ⊗ W) Z).inv ▷ _ ≫ _ ◁ (𝟙 (assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X)) ⊗≫
            (assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X)) ◁ ((assocUnit Y (W ⊗ Z) X).hom) ⊗≫
            (assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ assoc Y (W ⊗ Z) X) ◁ ((whiskerLeftEquivUnit Y (assocUnit W Z X)).hom ▷ (assocInv Y (W ⊗ Z) X)) ⊗≫
            (varSrcFirst (assocCounit (Y ⊗ W) Z X) ((pentagonator Y W Z X).symm)).inv ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X) ⊗≫
            𝟙 (assoc Y W (Z ⊗ X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X))) ▷ ((assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z)) ◁ ((hexR X (Y ⊗ W) Z).hom ▷ (assoc Y W (Z ⊗ X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) ◁ ((tensorIdLeft Y W (braid X Z)).inv ▷ (assoc Y W (Z ⊗ X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) ◁ ((assocNat (𝟙 Y) (𝟙 W) (braid X Z)).hom ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z)) ◁ ((pentagonator Y W X Z).inv ▷ ((𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((tensorRightIso₃₃ (hexR X Y W) Z).hom ▷ (assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        𝟙 (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) := by bicategory
    _ = 𝟙 (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((tensorRightIso₃₃ (hexR X Y W) Z).inv ▷ ((assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z) ◁ ((whiskerRightEquivCounit (assocCounit X Y W) Z).hom ▷ ((braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ (assoc Y W X ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z)) ◁ ((whiskerRightEquivUnit (assocUnit Y W X) Z).inv ▷ (((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z)) ◁ ((assocNat (braid Y W) (𝟙 X) (𝟙 Z)).hom ▷ ((𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) ◁ ((whiskerNatLeft (braid Y W) (braidNat (𝟙 X) (𝟙 Z))).hom ▷ (assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z)) ◁ ((assocInvNat (braid Y W) (𝟙 Z) (𝟙 X)).hom) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z) ≫ assocInv (Y ⊗ W) Z X) ◁ ((whiskerRightEquivUnit (assocUnit Y W Z) X).hom ▷ (((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z) ◁ ((whiskerRightEquivCounit (assocCounit X Y W) Z).inv ▷ ((braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z) ≫ assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z) ≫ assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X)) ◁ ((assocUnit Y (W ⊗ Z) X).hom ▷ ((assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z) ≫ assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ assoc Y (W ⊗ Z) X) ◁ ((whiskerLeftEquivUnit Y (assocUnit W Z X)).hom ▷ (assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z)) ◁ ((varSrcFirst (assocCounit (Y ⊗ W) Z X) ((pentagonator Y W Z X).symm)).inv ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z)) ◁ (((hexR X (Y ⊗ W) Z).inv ≫ (hexR X (Y ⊗ W) Z).hom) ▷ (assoc Y W (Z ⊗ X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) ◁ ((tensorIdLeft Y W (braid X Z)).inv ▷ (assoc Y W (Z ⊗ X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) ◁ ((assocNat (𝟙 Y) (𝟙 W) (braid X Z)).hom ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z)) ◁ ((pentagonator Y W X Z).inv ▷ ((𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((tensorRightIso₃₃ (hexR X Y W) Z).hom ▷ (assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        𝟙 (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) := by
      conv_lhs => rw [← whisker_exchange]
      bicategory
    _ = 𝟙 (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((tensorRightIso₃₃ (hexR X Y W) Z).inv ▷ ((assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X)) ⊗≫
        (assocInv X (Y ⊗ W) Z) ◁ (((whiskerRightEquivCounit (assocCounit X Y W) Z).hom ▷ ((braid X (Y ⊗ W) ⊗ₘ 𝟙 Z)) ▷ _ ≫ _ ◁ (𝟙 ((assoc Y W X ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X) ⊗≫
            (whiskerRightEquivUnit (assocUnit Y W X) Z).inv ▷ (((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X) ⊗≫
            (assocNat (braid Y W) (𝟙 X) (𝟙 Z)).hom ▷ ((𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X) ⊗≫
            (assoc (Y ⊗ W) X Z) ◁ ((whiskerNatLeft (braid Y W) (braidNat (𝟙 X) (𝟙 Z))).hom ▷ (assocInv (W ⊗ Y) Z X)) ⊗≫
            (assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z)) ◁ ((assocInvNat (braid Y W) (𝟙 Z) (𝟙 X)).hom) ⊗≫
            (assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z) ≫ assocInv (Y ⊗ W) Z X) ◁ ((whiskerRightEquivUnit (assocUnit Y W Z) X).hom ▷ (((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
            𝟙 (assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z) ≫ assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))))) ⊗≫
        (assocInv X (Y ⊗ W) Z) ◁ ((whiskerRightEquivCounit (assocCounit X Y W) Z).inv ▷ ((braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z) ≫ assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z) ≫ assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X)) ◁ ((assocUnit Y (W ⊗ Z) X).hom ▷ ((assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z) ≫ assocInv (Y ⊗ W) Z X ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ assoc Y (W ⊗ Z) X) ◁ ((whiskerLeftEquivUnit Y (assocUnit W Z X)).hom ▷ (assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid X Z)) ◁ ((varSrcFirst (assocCounit (Y ⊗ W) Z X) ((pentagonator Y W Z X).symm)).inv ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) ◁ ((tensorIdLeft Y W (braid X Z)).inv ▷ (assoc Y W (Z ⊗ X) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) ◁ ((assocNat (𝟙 Y) (𝟙 W) (braid X Z)).hom ▷ ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z)) ◁ ((pentagonator Y W X Z).inv ▷ ((𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((tensorRightIso₃₃ (hexR X Y W) Z).hom ▷ (assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ⊗≫
        𝟙 (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) := by
      conv_lhs => rw [Iso.inv_hom_id]
      bicategory
    _ = _ := by
      conv_lhs => rw [← whisker_exchange]
      bicategory

end BraidedMonoidalBicategory
end Cattrace
