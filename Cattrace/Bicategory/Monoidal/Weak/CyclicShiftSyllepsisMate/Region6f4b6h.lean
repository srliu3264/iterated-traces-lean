import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4b6g
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideBoundaryRAi

/-!
# Region 6f₄b₆h: the boundary c4 | c5 of the slide block as an equation of isomorphisms

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand SU2, 2026-12-02; Stage 3 M-half (A), Region6f4b, normal form of `Λ_R`).
`slideBnd45_eq_NF : slideBnd45 = slideBnd45NF` is the brick BRK-B(R|A′) (`slideBoundaryRAi_hom_eq_NF`, BrickSlideBoundaryRAi) at the block's
letters: one coherence step frames the brick's window by the block's outer letters (`X ⊗ a_{Y,Z,W}`, `X ⊗ (Y ⊗ b_{Z,W})`, `X ⊗ a•_{Y,W,Z}` on
the left, `a_{W,Y,Z} ⊗ X` on the right), the brick rewrites it, one coherence step unframes. `slideHexSMidFlat_regroup₂` places the boundaries
c1 | c4 and c4 | c5 in the slide block.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
/-- **Boundary c4 | c5.** The brick BRK-B(R|A′) framed by the outer letters of the slide word. -/
theorem slideBnd45_eq_NF (X Y Z W : B) : slideBnd45 X Y Z W = slideBnd45NF X Y Z W := by
  unfold slideBnd45 slideBnd45NF slideC4Tail slideC5Head
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso,
    Iso.trans_hom, Iso.refl_hom, 
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  calc _ = 𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z)) ◁ ((𝟙 (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X) ⊗≫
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
            𝟙 (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ▷ ((assoc W Y Z ⊗ₘ 𝟙 X))) ⊗≫
        𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X)) := by bicategory
    _ = 𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z)) ◁ ((𝟙 (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X) ⊗≫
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
            𝟙 (assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X))) ▷ ((assoc W Y Z ⊗ₘ 𝟙 X))) ⊗≫
        𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ assoc W X Z) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid X Z)) ≫ (𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X)) := by rw [slideBoundaryRAi_hom_eq_NF X Y Z W]
    _ = _ := by bicategory

set_option maxHeartbeats 1000000 in
/-- The slide block regrouped around the boundaries c1 | c4 and c4 | c5. -/
theorem slideHexSMidFlat_regroup₂ (X Y Z W : B) : slideHexSMidFlat X Y Z W =
    (Iso.refl _ ≪⊗≫ slideC1Head X Y Z W ≪⊗≫ slideBnd14 X Y Z W ≪⊗≫ slideC4Yb X Y Z W ≪⊗≫ slideBnd45 X Y Z W ≪⊗≫
      slideC5Tail X Y Z W ≪⊗≫ slideFlatC6 X Y Z W ≪⊗≫ slideFlatC7 X Y Z W ≪⊗≫ Iso.refl _ :
      ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ (𝟙 X ⊗ₘ assoc W Y Z)) ≫ braid X (W ⊗ (Y ⊗ Z)) ≅
      braid X ((Y ⊗ Z) ⊗ W) ≫ ((assoc Y Z W ⊗ₘ 𝟙 X) ≫ (((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) ≫
        (assoc W Y Z ⊗ₘ 𝟙 X))) := by
  rw [slideHexSMidFlat_regroup, slideFlatC5_split]
  unfold slideBnd45
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, 
    Iso.trans_hom, Iso.refl_hom, 
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
