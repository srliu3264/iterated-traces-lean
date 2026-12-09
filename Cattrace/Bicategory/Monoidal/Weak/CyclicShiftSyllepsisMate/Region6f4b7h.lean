import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4b7g
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideBoundaryAiL

/-!
# Region 6f₄b₇h: the boundary c5 | c6 of the slide block as an equation of isomorphisms

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand SU2, 2026-12-02; Stage 3 M-half (A), Region6f4b, normal form of `Λ_R`).
`slideBnd56_eq_NF : slideBnd56 = slideBnd56NF` is the brick BRK-B(A′|L) (`slideBoundaryAiL_hom_eq_NF`, BrickSlideBoundaryAiL) at the block's
letters: one coherence step frames the brick's window by the block's outer letters (`X ⊗ a_{Y,Z,W}` on the left, the three letters `· ⊗ X` on
the right), the brick rewrites it, one coherence step unframes. `slideHexSMidFlat_regroup₃` places the boundaries c1 | c4, c4 | c5 and c5 | c6
in the slide block.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
/-- **Boundary c5 | c6.** The brick BRK-B(A′|L) framed by the outer letters of the slide word. -/
theorem slideBnd56_eq_NF (X Y Z W : B) : slideBnd56 X Y Z W = slideBnd56NF X Y Z W := by
  unfold slideBnd56 slideBnd56NF slideC5Tail slideC6Head
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso,
    Iso.trans_hom, Iso.refl_hom, 
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  calc _ = 𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W)) ◁ ((𝟙 ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X) ⊗≫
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
            𝟙 (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W)) ≫ (𝟙 Y ⊗ₘ assocInv X W Z) ≫ (𝟙 Y ⊗ₘ (braid X W ⊗ₘ 𝟙 Z)) ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ▷ ((assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ⊗≫
        𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W)) ≫ (𝟙 Y ⊗ₘ assocInv X W Z) ≫ (𝟙 Y ⊗ₘ (braid X W ⊗ₘ 𝟙 Z)) ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X)) := by bicategory
    _ = 𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W)) ◁ ((𝟙 ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X) ⊗≫
            ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z)) ◁ ((assocNat (𝟙 Y) (braid X W) (𝟙 Z)).hom ▷ ((𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
            ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z)) ◁ ((varSrcLast (whiskerLeftEquivUnit Y (assocUnit X W Z)) ((α_ (assoc Y X W ⊗ₘ 𝟙 Z) (assoc Y (X ⊗ W) Z) (𝟙 Y ⊗ₘ assoc X W Z)) ≪≫ pentagonator Y X W Z)).hom ▷ ((𝟙 Y ⊗ₘ (braid X W ⊗ₘ 𝟙 Z)) ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
            ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((assocNat (braid X Y) (𝟙 W) (𝟙 Z)).hom ▷ (assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ assocInv X W Z) ≫ (𝟙 Y ⊗ₘ (braid X W ⊗ₘ 𝟙 Z)) ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
            ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ assoc (X ⊗ Y) W Z) ◁ ((tensorIdRight (braid X Y) W Z).hom ▷ (assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ assocInv X W Z) ≫ (𝟙 Y ⊗ₘ (braid X W ⊗ₘ 𝟙 Z)) ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
            ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) ◁ ((varSrcLast (assocUnit X Y (W ⊗ Z)) ((pentagonator X Y W Z).symm)).hom ▷ ((braid X Y ⊗ₘ 𝟙 (W ⊗ Z)) ≫ assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ assocInv X W Z) ≫ (𝟙 Y ⊗ₘ (braid X W ⊗ₘ 𝟙 Z)) ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
            ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z) ◁ ((whiskerRightEquivCounit (assocCounit X Y W) Z).hom ▷ (assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ assocInv X Y (W ⊗ Z) ≫ (braid X Y ⊗ₘ 𝟙 (W ⊗ Z)) ≫ assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ assocInv X W Z) ≫ (𝟙 Y ⊗ₘ (braid X W ⊗ₘ 𝟙 Z)) ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
            ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z)) ◁ ((assocCounit X (Y ⊗ W) Z).hom ▷ ((𝟙 X ⊗ₘ assoc Y W Z) ≫ assocInv X Y (W ⊗ Z) ≫ (braid X Y ⊗ₘ 𝟙 (W ⊗ Z)) ≫ assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ assocInv X W Z) ≫ (𝟙 Y ⊗ₘ (braid X W ⊗ₘ 𝟙 Z)) ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
            ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W))) ◁ ((whiskerLeftEquivCounit X (assocCounit Y W Z)).hom ▷ (assocInv X Y (W ⊗ Z) ≫ (braid X Y ⊗ₘ 𝟙 (W ⊗ Z)) ≫ assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ assocInv X W Z) ≫ (𝟙 Y ⊗ₘ (braid X W ⊗ₘ 𝟙 Z)) ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
            (assocInvNat (𝟙 X) (𝟙 Y) (braid Z W)).hom ▷ ((braid X Y ⊗ₘ 𝟙 (W ⊗ Z)) ≫ assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ assocInv X W Z) ≫ (𝟙 Y ⊗ₘ (braid X W ⊗ₘ 𝟙 Z)) ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X) ⊗≫
            (assocInv X Y (Z ⊗ W)) ◁ ((whiskerNatRight (braidNat (𝟙 X) (𝟙 Y)) (braid Z W)).hom ▷ (assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ assocInv X W Z) ≫ (𝟙 Y ⊗ₘ (braid X W ⊗ₘ 𝟙 Z)) ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
            (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W))) ◁ ((assocNat (𝟙 Y) (𝟙 X) (braid Z W)).hom ▷ ((𝟙 Y ⊗ₘ assocInv X W Z) ≫ (𝟙 Y ⊗ₘ (braid X W ⊗ₘ 𝟙 Z)) ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
            𝟙 (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W)) ≫ (𝟙 Y ⊗ₘ assocInv X W Z) ≫ (𝟙 Y ⊗ₘ (braid X W ⊗ₘ 𝟙 Z)) ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X)) ▷ ((assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ⊗≫
        𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ braid Z W)) ≫ (𝟙 Y ⊗ₘ assocInv X W Z) ≫ (𝟙 Y ⊗ₘ (braid X W ⊗ₘ 𝟙 Z)) ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X)) := by rw [slideBoundaryAiL_hom_eq_NF X Y Z W]
    _ = _ := by bicategory

set_option maxHeartbeats 1000000 in
/-- The slide block regrouped around the boundaries c1 | c4, c4 | c5 and c5 | c6. -/
theorem slideHexSMidFlat_regroup₃ (X Y Z W : B) : slideHexSMidFlat X Y Z W =
    (Iso.refl _ ≪⊗≫ slideC1Head X Y Z W ≪⊗≫ slideBnd14 X Y Z W ≪⊗≫ slideC4Yb X Y Z W ≪⊗≫ slideBnd45 X Y Z W ≪⊗≫
      slideBnd56 X Y Z W ≪⊗≫ slideC6Yb X Y Z W ≪⊗≫ slideC6Tail X Y Z W ≪⊗≫ slideFlatC7 X Y Z W ≪⊗≫ Iso.refl _ :
      ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ (𝟙 X ⊗ₘ assoc W Y Z)) ≫ braid X (W ⊗ (Y ⊗ Z)) ≅
      braid X ((Y ⊗ Z) ⊗ W) ≫ ((assoc Y Z W ⊗ₘ 𝟙 X) ≫ (((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) ≫
        (assoc W Y Z ⊗ₘ 𝟙 X))) := by
  rw [slideHexSMidFlat_regroup₂, slideFlatC6_split]
  unfold slideBnd56
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, 
    Iso.trans_hom, Iso.refl_hom, 
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
