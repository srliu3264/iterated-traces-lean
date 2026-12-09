import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4b8g
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideBoundaryLA

/-!
# Region 6f₄b₈h: the boundary c6 | c7 of the slide block as an equation of isomorphisms

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand SU2, 2026-12-02; Stage 3 M-half (A), Region6f4b, normal form of `Λ_R`).
`slideBnd67_eq_NF : slideBnd67 = slideBnd67NF` is the brick BRK-B(L|A) (`slideBoundaryLA_hom_eq_NF`, BrickSlideBoundaryLA) at the block's
letters: one coherence step frames the brick's window by the block's outer letters (the three letters `· ⊗ X` on the right), the brick
rewrites it, one coherence step unframes. `slideHexSMidFlat_regroup₄` places the four boundaries c1 | c4, c4 | c5, c5 | c6 and c6 | c7 in the
slide block.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
/-- **Boundary c6 | c7.** The brick BRK-B(L|A) framed by the outer letters of the slide word. -/
theorem slideBnd67_eq_NF (X Y Z W : B) : slideBnd67 X Y Z W = slideBnd67NF X Y Z W := by
  unfold slideBnd67 slideBnd67NF slideC6Tail slideC7Head
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso,
    Iso.trans_hom, Iso.refl_hom, 
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  calc _ = 𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ (𝟙 Y ⊗ₘ (braid Z W ⊗ₘ 𝟙 X)) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X)) ⊗≫
        ((𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ (𝟙 Y ⊗ₘ (braid Z W ⊗ₘ 𝟙 X)) ≫ assocInv Y (W ⊗ Z) X) ⊗≫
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
            𝟙 (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ braid X Z) ⊗ₘ 𝟙 W) ≫ assoc Y (Z ⊗ X) W ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ▷ ((assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ⊗≫
        𝟙 (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ braid X Z) ⊗ₘ 𝟙 W) ≫ assoc Y (Z ⊗ X) W ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X)) := by bicategory
    _ = 𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ (𝟙 Y ⊗ₘ (braid Z W ⊗ₘ 𝟙 X)) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X)) ⊗≫
        ((𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ (𝟙 Y ⊗ₘ (braid Z W ⊗ₘ 𝟙 X)) ≫ assocInv Y (W ⊗ Z) X) ⊗≫
            (assocCounit X (Y ⊗ Z) W).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ (𝟙 Y ⊗ₘ (braid Z W ⊗ₘ 𝟙 X)) ≫ assocInv Y (W ⊗ Z) X) ⊗≫
            (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ (𝟙 Y ⊗ₘ (braid Z W ⊗ₘ 𝟙 X)) ≫ assocInv Y (W ⊗ Z) X)) ⊗≫
            (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X)) ◁ ((assocInvNat (𝟙 Y) (braid Z W) (𝟙 X)).hom) ⊗≫
            (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)) ◁ ((varSrcLast (assocUnit X Y (Z ⊗ W)) ((pentagonator X Y Z W).symm)).inv ▷ ((braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ⊗≫
            (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ◁ ((tensorIdRight (braid X Y) Z W).inv ▷ (assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ⊗≫
            (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)) ◁ ((assocNat (braid X Y) (𝟙 Z) (𝟙 W)).inv ▷ (assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ⊗≫
            (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W)) ◁ ((varSrcLast (whiskerLeftEquivUnit Y (assocUnit X Z W)) ((α_ (assoc Y X Z ⊗ₘ 𝟙 W) (assoc Y (X ⊗ Z) W) (𝟙 Y ⊗ₘ assoc X Z W)) ≪≫ pentagonator Y X Z W)).inv ▷ ((𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ⊗≫
            (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W)) ◁ ((assocNat (𝟙 Y) (braid X Z) (𝟙 W)).inv ▷ ((𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ⊗≫
            𝟙 (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ braid X Z) ⊗ₘ 𝟙 W) ≫ assoc Y (Z ⊗ X) W ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X))) ▷ ((assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ⊗≫
        𝟙 (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ braid X Z) ⊗ₘ 𝟙 W) ≫ assoc Y (Z ⊗ X) W ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X)) := by rw [slideBoundaryLA_hom_eq_NF X Y Z W]
    _ = _ := by bicategory

set_option maxHeartbeats 1000000 in
/-- The slide block regrouped around its four boundaries. -/
theorem slideHexSMidFlat_regroup₄ (X Y Z W : B) : slideHexSMidFlat X Y Z W =
    (Iso.refl _ ≪⊗≫ slideC1Head X Y Z W ≪⊗≫ slideBnd14 X Y Z W ≪⊗≫ slideC4Yb X Y Z W ≪⊗≫ slideBnd45 X Y Z W ≪⊗≫
      slideBnd56 X Y Z W ≪⊗≫ slideC6Yb X Y Z W ≪⊗≫ slideBnd67 X Y Z W ≪⊗≫ slideC7Tail X Y Z W ≪⊗≫ Iso.refl _ :
      ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ (𝟙 X ⊗ₘ assoc W Y Z)) ≫ braid X (W ⊗ (Y ⊗ Z)) ≅
      braid X ((Y ⊗ Z) ⊗ W) ≫ ((assoc Y Z W ⊗ₘ 𝟙 X) ≫ (((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) ≫
        (assoc W Y Z ⊗ₘ 𝟙 X))) := by
  rw [slideHexSMidFlat_regroup₃, slideFlatC7_split]
  unfold slideBnd67
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, 
    Iso.trans_hom, Iso.refl_hom, 
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
