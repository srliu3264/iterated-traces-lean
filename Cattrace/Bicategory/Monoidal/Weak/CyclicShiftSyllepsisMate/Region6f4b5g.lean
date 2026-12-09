import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4b5f
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickYangBaxterTransport

/-!
# Region 6f₄b₅g: the boundary c1 | c4 of the slide block as an equation of isomorphisms

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand SU2, 2026-11-18; Stage 3 M-half (A), Region6f4b, normal form of `Λ_R`).
The slide block `slideHexSMidFlat` (Region6f4b₃) is regrouped around its first boundary: `slideFlatC1 = C1head ≪⊗≫ C1tail` (the units and
BRK-A's faces 11⁻¹…6⁻¹ — `O`, the opening of `S × (R' ⊗ Z)` into its three crossings with its frames — then the faces 5⁻¹…1⁻¹ and the
unit removals), `slideFlatC4 = C4head ≪⊗≫ yb ≪⊗≫ C4tail` through YB-R (`whiskerNatRight_braidNatSndViaBreen_eq`: the Yang–Baxter opened into
`hexRVar₁TensorRight`, `tensorRightIso₆₆ (breenFramedIsoMirror X Y W).symm Z`, its closing). `slideBnd14 = C1tail ≪⊗≫ c2 ≪⊗≫ c3 ≪⊗≫ C4head` is
the boundary; `slideBnd14NF` its normal form (nine cells: the two re-mated pentagon variations `varSrcFirst … (pentagonator …)`, the two
`a`-squares of `O`, the re-mated `a•`-square `assocInvNat (𝟙 X) (braid Y W) (𝟙 Z)`, the unit removals, the unfusions): the three hexagon
pairs are gone. `slideBnd14_eq_NF` by the 43-move hom chain of Region6f4b₅a–f; `slideHexSMidFlat_regroup` places the boundary in the block.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `C1head`: the units of the first associator slide and BRK-A's faces 11⁻¹…6⁻¹ — `O` with its frames. -/
def slideC1Head (X Y Z W : B) : (𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ (𝟙 X ⊗ₘ assoc W Y Z) ≫ braid X (W ⊗ (Y ⊗ Z)) ≅ (𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z) ≫ (assoc W X Y ⊗ₘ 𝟙 Z) ≫ ((𝟙 W ⊗ₘ braid X Y) ⊗ₘ 𝟙 Z) ≫ assoc W (Y ⊗ X) Z ≫ (𝟙 W ⊗ₘ assoc Y X Z) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 W ⊗ₘ assocInv Y Z X) ≫ assocInv W (Y ⊗ Z) X :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W)) (whiskerRightIso ((assocCounit X (W ⊗ Y) Z).symm) ((𝟙 X ⊗ₘ assoc W Y Z) ≫ braid X (W ⊗ (Y ⊗ Z)))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit X W Y) Z).symm) (assoc X (W ⊗ Y) Z ≫ (𝟙 X ⊗ₘ assoc W Y Z) ≫ braid X (W ⊗ (Y ⊗ Z)))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ (assoc X W Y ⊗ₘ 𝟙 Z) ≫ assoc X (W ⊗ Y) Z ≫ (𝟙 X ⊗ₘ assoc W Y Z) ≫ braid X (W ⊗ (Y ⊗ Z))) (assocUnit W (Y ⊗ Z) X) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ (assoc X W Y ⊗ₘ 𝟙 Z) ≫ assoc X (W ⊗ Y) Z ≫ (𝟙 X ⊗ₘ assoc W Y Z) ≫ braid X (W ⊗ (Y ⊗ Z)) ≫ assoc W (Y ⊗ Z) X) (whiskerRightIso (whiskerLeftEquivUnit W (assocUnit Y Z X)) (assocInv W (Y ⊗ Z) X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z)) (whiskerRightIso (((pentagonator X W Y Z).symm).symm) (braid X (W ⊗ (Y ⊗ Z)) ≫ assoc W (Y ⊗ Z) X ≫ (𝟙 W ⊗ₘ assoc Y Z X) ≫ (𝟙 W ⊗ₘ assocInv Y Z X) ≫ assocInv W (Y ⊗ Z) X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ assoc (X ⊗ W) Y Z) (whiskerRightIso (((hexR X W (Y ⊗ Z)).symm).symm) ((𝟙 W ⊗ₘ assoc Y Z X) ≫ (𝟙 W ⊗ₘ assocInv Y Z X) ≫ assocInv W (Y ⊗ Z) X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ assoc (X ⊗ W) Y Z) (whiskerRightIso ((tensorIdRight (braid X W) Y Z).symm) (assoc W X (Y ⊗ Z) ≫ (𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ≫ (𝟙 W ⊗ₘ assoc Y Z X) ≫ (𝟙 W ⊗ₘ assocInv Y Z X) ≫ assocInv W (Y ⊗ Z) X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z)) (whiskerRightIso ((assocNat (braid X W) (𝟙 Y) (𝟙 Z)).symm) (assoc W X (Y ⊗ Z) ≫ (𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ≫ (𝟙 W ⊗ₘ assoc Y Z X) ≫ (𝟙 W ⊗ₘ assocInv Y Z X) ≫ assocInv W (Y ⊗ Z) X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z)) (whiskerRightIso ((pentagonator W X Y Z).symm) ((𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ≫ (𝟙 W ⊗ₘ assoc Y Z X) ≫ (𝟙 W ⊗ₘ assocInv Y Z X) ≫ assocInv W (Y ⊗ Z) X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z) ≫ (assoc W X Y ⊗ₘ 𝟙 Z) ≫ assoc W (X ⊗ Y) Z) (whiskerRightIso (((tensorLeftIso₃₃ W (hexR X Y Z)).symm).symm) ((𝟙 W ⊗ₘ assocInv Y Z X) ≫ assocInv W (Y ⊗ Z) X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z) ≫ (assoc W X Y ⊗ₘ 𝟙 Z)) (whiskerRightIso ((assocNat (𝟙 W) (braid X Y) (𝟙 Z)).symm) ((𝟙 W ⊗ₘ assoc Y X Z) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 W ⊗ₘ assocInv Y Z X) ≫ assocInv W (Y ⊗ Z) X)) ≪⊗≫
    Iso.refl _

/-- `C1tail`: BRK-A's faces 5⁻¹…1⁻¹ (the re-fusions) and the unit removals of the first associator slide. -/
def slideC1Tail (X Y Z W : B) : (𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z) ≫ (assoc W X Y ⊗ₘ 𝟙 Z) ≫ ((𝟙 W ⊗ₘ braid X Y) ⊗ₘ 𝟙 Z) ≫ assoc W (Y ⊗ X) Z ≫ (𝟙 W ⊗ₘ assoc Y X Z) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 W ⊗ₘ assocInv Y Z X) ≫ assocInv W (Y ⊗ Z) X ≅ (𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ braid X ((W ⊗ Y) ⊗ Z) ≫ (assoc W Y Z ⊗ₘ 𝟙 X) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z)) (whiskerRightIso ((tensorRightIso₃₃ (hexR X W Y) Z).symm) (assoc W (Y ⊗ X) Z ≫ (𝟙 W ⊗ₘ assoc Y X Z) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 W ⊗ₘ assocInv Y Z X) ≫ assocInv W (Y ⊗ Z) X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ (assoc X W Y ⊗ₘ 𝟙 Z) ≫ (braid X (W ⊗ Y) ⊗ₘ 𝟙 Z)) (whiskerRightIso (((pentagonator W Y X Z).symm).symm) ((𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 W ⊗ₘ assocInv Y Z X) ≫ assocInv W (Y ⊗ Z) X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ (assoc X W Y ⊗ₘ 𝟙 Z) ≫ (braid X (W ⊗ Y) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z) (whiskerRightIso ((assocNat (𝟙 W) (𝟙 Y) (braid X Z)).symm) ((𝟙 W ⊗ₘ assocInv Y Z X) ≫ assocInv W (Y ⊗ Z) X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ (assoc X W Y ⊗ₘ 𝟙 Z) ≫ (braid X (W ⊗ Y) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z) (whiskerRightIso (((tensorIdLeft W Y (braid X Z)).symm).symm) (assoc W Y (Z ⊗ X) ≫ (𝟙 W ⊗ₘ assocInv Y Z X) ≫ assocInv W (Y ⊗ Z) X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ (assoc X W Y ⊗ₘ 𝟙 Z)) (whiskerRightIso ((hexR X (W ⊗ Y) Z).symm) (assoc W Y (Z ⊗ X) ≫ (𝟙 W ⊗ₘ assocInv Y Z X) ≫ assocInv W (Y ⊗ Z) X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ (assoc X W Y ⊗ₘ 𝟙 Z) ≫ assoc X (W ⊗ Y) Z ≫ braid X ((W ⊗ Y) ⊗ Z)) (whiskerRightIso ((pentagonator W Y Z X).symm) ((𝟙 W ⊗ₘ assocInv Y Z X) ≫ assocInv W (Y ⊗ Z) X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ (assoc X W Y ⊗ₘ 𝟙 Z) ≫ assoc X (W ⊗ Y) Z ≫ braid X ((W ⊗ Y) ⊗ Z) ≫ (assoc W Y Z ⊗ₘ 𝟙 X) ≫ assoc W (Y ⊗ Z) X) (whiskerRightIso ((whiskerLeftEquivUnit W (assocUnit Y Z X)).symm) (assocInv W (Y ⊗ Z) X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ (assoc X W Y ⊗ₘ 𝟙 Z) ≫ assoc X (W ⊗ Y) Z ≫ braid X ((W ⊗ Y) ⊗ Z) ≫ (assoc W Y Z ⊗ₘ 𝟙 X)) ((assocUnit W (Y ⊗ Z) X).symm) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z) (whiskerRightIso (((whiskerRightEquivCounit (assocCounit X W Y) Z).symm).symm) (assoc X (W ⊗ Y) Z ≫ braid X ((W ⊗ Y) ⊗ Z) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W)) (whiskerRightIso (((assocCounit X (W ⊗ Y) Z).symm).symm) (braid X ((W ⊗ Y) ⊗ Z) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    Iso.refl _

/-- `C4head`: the first Breen slide up to the opening of its Yang–Baxter (`k1 k2`, the `a`-square, `hexR X (W ⊗ Y) Z`, `hexRVar₁TensorRight X W Y Z`). -/
def slideC4Head (X Y Z W : B) : (𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z)) ≫ braid X ((W ⊗ Y) ⊗ Z) ≫ (assoc W Y Z ⊗ₘ 𝟙 X) ≅ (𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ ((𝟙 X ⊗ₘ braid Y W) ⊗ₘ 𝟙 Z) ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z) ≫ (assoc W X Y ⊗ₘ 𝟙 Z) ≫ ((𝟙 W ⊗ₘ braid X Y) ⊗ₘ 𝟙 Z) ≫ (assocInv W Y X ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z)) (whiskerRightIso ((assocCounit X (Y ⊗ W) Z).symm) ((𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z)) ≫ braid X ((W ⊗ Y) ⊗ Z) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z)) ≫ braid X ((W ⊗ Y) ⊗ Z)) (whiskerRightIso (assocUnit (W ⊗ Y) Z X) ((assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z) (whiskerRightIso ((assocNat (𝟙 X) (braid Y W) (𝟙 Z)).symm) (braid X ((W ⊗ Y) ⊗ Z) ≫ assoc (W ⊗ Y) Z X ≫ assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ ((𝟙 X ⊗ₘ braid Y W) ⊗ₘ 𝟙 Z)) (whiskerRightIso (hexR X (W ⊗ Y) Z) (assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ ((𝟙 X ⊗ₘ braid Y W) ⊗ₘ 𝟙 Z) ≫ (braid X (W ⊗ Y) ⊗ₘ 𝟙 Z)) (whiskerRightIso (whiskerRightEquivUnit (assocUnit W Y X) Z) (assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ ((𝟙 X ⊗ₘ braid Y W) ⊗ₘ 𝟙 Z)) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit X W Y) Z).symm) ((braid X (W ⊗ Y) ⊗ₘ 𝟙 Z) ≫ (assoc W Y X ⊗ₘ 𝟙 Z) ≫ (assocInv W Y X ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ ((𝟙 X ⊗ₘ braid Y W) ⊗ₘ 𝟙 Z) ≫ (assocInv X W Y ⊗ₘ 𝟙 Z)) (whiskerRightIso (tensorRightIso₃₃ (hexR X W Y) Z) ((assocInv W Y X ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    Iso.refl _

/-- The Yang–Baxter of the first Breen slide, under `− ⊗ Z`. -/
def slideC4Yb (X Y Z W : B) : (𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ ((𝟙 X ⊗ₘ braid Y W) ⊗ₘ 𝟙 Z) ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z) ≫ (assoc W X Y ⊗ₘ 𝟙 Z) ≫ ((𝟙 W ⊗ₘ braid X Y) ⊗ₘ 𝟙 Z) ≫ (assocInv W Y X ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X) ≅ (𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z) (whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirror X Y W).symm Z) (assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    Iso.refl _

/-- `C4tail`: the closing of the Yang–Baxter, the far move, the closing hexagon and the unit removals of the first Breen slide. -/
def slideC4Tail (X Y Z W : B) : (𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ ((braid X Y ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (assoc Y X W ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid X W) ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X) ≅ (𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ braid X ((Y ⊗ W) ⊗ Z) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) (whiskerRightIso ((tensorRightIso₃₃ (hexR X Y W) Z).symm) ((assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z) (whiskerRightIso (((whiskerRightEquivCounit (assocCounit X Y W) Z).symm).symm) ((braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ (assoc Y W X ⊗ₘ 𝟙 Z) ≫ (assocInv Y W X ⊗ₘ 𝟙 Z) ≫ ((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z)) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit Y W X) Z).symm) (((braid Y W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z)) (whiskerRightIso (assocNat (braid Y W) (𝟙 X) (𝟙 Z)) ((𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) (whiskerRightIso (whiskerNatLeft (braid Y W) (braidNat (𝟙 X) (𝟙 Z))) (assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z) (whiskerRightIso ((hexR X (Y ⊗ W) Z).symm) ((braid Y W ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 X)) ≫ assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z)) (whiskerRightIso ((assocNat (braid Y W) (𝟙 Z) (𝟙 X)).symm) (assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) (whiskerRightIso ((assocUnit (W ⊗ Y) Z X).symm) ((assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z)) (whiskerRightIso (((assocCounit X (Y ⊗ W) Z).symm).symm) (braid X ((Y ⊗ W) ⊗ Z) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- The first associator slide splits at BRK-A's face 6⁻¹. -/
theorem slideFlatC1_split (X Y Z W : B) : slideFlatC1 X Y Z W =
    (Iso.refl _ ≪⊗≫ slideC1Head X Y Z W ≪⊗≫ slideC1Tail X Y Z W ≪⊗≫ Iso.refl _ :
      ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W)) ≫ ((𝟙 X ⊗ₘ assoc W Y Z) ≫ braid X (W ⊗ (Y ⊗ Z))) ≅
      ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W)) ≫ (braid X ((W ⊗ Y) ⊗ Z) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) := by
  unfold slideFlatC1 slideAssocBlocks slideC1Head slideC1Tail
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso,
    BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  bicategory

set_option maxHeartbeats 1000000 in
/-- The first Breen slide splits around its Yang–Baxter, opened by YB-R. -/
theorem slideFlatC4_split (X Y Z W : B) : slideFlatC4 X Y Z W =
    (Iso.refl _ ≪⊗≫ slideC4Head X Y Z W ≪⊗≫ slideC4Yb X Y Z W ≪⊗≫ slideC4Tail X Y Z W ≪⊗≫ Iso.refl _ :
      ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z)) ≫ (((𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z)) ≫ braid X ((W ⊗ Y) ⊗ Z)) ≫ ((assoc W Y Z ⊗ₘ 𝟙 X))) ≅
      ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z)) ≫ ((braid X ((Y ⊗ W) ⊗ Z) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) ≫ ((assoc W Y Z ⊗ₘ 𝟙 X)))) := by
  simp only [slideFlatC4]
  rw [whiskerNatRight_braidNatSndViaBreen_eq]
  unfold slideC4Head slideC4Yb slideC4Tail hexRVar₁TensorRight varSrcLast varSrcFirst
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso,
    Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  bicategory

/-- The boundary c1 | c4: `C1tail`, the two unfusions, `C4head`. -/
def slideBnd14 (X Y Z W : B) : (𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z) ≫ (assoc W X Y ⊗ₘ 𝟙 Z) ≫ ((𝟙 W ⊗ₘ braid X Y) ⊗ₘ 𝟙 Z) ≫ assoc W (Y ⊗ X) Z ≫ (𝟙 W ⊗ₘ assoc Y X Z) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 W ⊗ₘ assocInv Y Z X) ≫ assocInv W (Y ⊗ Z) X ≅ (𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ ((𝟙 X ⊗ₘ braid Y W) ⊗ₘ 𝟙 Z) ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z) ≫ (assoc W X Y ⊗ₘ 𝟙 Z) ≫ ((𝟙 W ⊗ₘ braid X Y) ⊗ₘ 𝟙 Z) ≫ (assocInv W Y X ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X) :=
  Iso.refl _ ≪⊗≫ slideC1Tail X Y Z W ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W)) (whiskerRightIso ((tensorLeftComp X ((𝟙 Y ⊗ₘ braid Z W)) (assocInv Y W Z ≫ (braid Y W ⊗ₘ 𝟙 Z))).symm) (braid X ((W ⊗ Y) ⊗ Z) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W))) (whiskerRightIso ((tensorLeftComp X (assocInv Y W Z) ((braid Y W ⊗ₘ 𝟙 Z))).symm) (braid X ((W ⊗ Y) ⊗ Z) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    slideC4Head X Y Z W ≪⊗≫ Iso.refl _

/-- The normal form of the boundary c1 | c4: nine cells, the three hexagon pairs cancelled. -/
def slideBnd14NF (X Y Z W : B) : (𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z) ≫ (assoc W X Y ⊗ₘ 𝟙 Z) ≫ ((𝟙 W ⊗ₘ braid X Y) ⊗ₘ 𝟙 Z) ≫ assoc W (Y ⊗ X) Z ≫ (𝟙 W ⊗ₘ assoc Y X Z) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 W ⊗ₘ assocInv Y Z X) ≫ assocInv W (Y ⊗ Z) X ≅ (𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ ((𝟙 X ⊗ₘ braid Y W) ⊗ₘ 𝟙 Z) ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z) ≫ (assoc W X Y ⊗ₘ 𝟙 Z) ≫ ((𝟙 W ⊗ₘ braid X Y) ⊗ₘ 𝟙 Z) ≫ (assocInv W Y X ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z) ≫ (assoc W X Y ⊗ₘ 𝟙 Z) ≫ ((𝟙 W ⊗ₘ braid X Y) ⊗ₘ 𝟙 Z)) (whiskerRightIso (varSrcFirst (whiskerRightEquivCounit (assocCounit W Y X) Z) (pentagonator W Y X Z)) ((𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 W ⊗ₘ assocInv Y Z X) ≫ assocInv W (Y ⊗ Z) X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z) ≫ (assoc W X Y ⊗ₘ 𝟙 Z) ≫ ((𝟙 W ⊗ₘ braid X Y) ⊗ₘ 𝟙 Z) ≫ (assocInv W Y X ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z) (whiskerRightIso ((assocNat (𝟙 W) (𝟙 Y) (braid X Z)).symm) ((𝟙 W ⊗ₘ assocInv Y Z X) ≫ assocInv W (Y ⊗ Z) X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z) ≫ (assoc W X Y ⊗ₘ 𝟙 Z) ≫ ((𝟙 W ⊗ₘ braid X Y) ⊗ₘ 𝟙 Z) ≫ (assocInv W Y X ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z) (whiskerRightIso (((tensorIdLeft W Y (braid X Z)).symm).symm) (assoc W Y (Z ⊗ X) ≫ (𝟙 W ⊗ₘ assocInv Y Z X) ≫ assocInv W (Y ⊗ Z) X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z) ≫ (assoc W X Y ⊗ₘ 𝟙 Z) ≫ ((𝟙 W ⊗ₘ braid X Y) ⊗ₘ 𝟙 Z) ≫ (assocInv W Y X ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z)) (whiskerRightIso (varSrcFirst (assocCounit (W ⊗ Y) Z X) ((pentagonator W Y Z X).symm)) ((𝟙 W ⊗ₘ assocInv Y Z X) ≫ assocInv W (Y ⊗ Z) X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z) ≫ (assoc W X Y ⊗ₘ 𝟙 Z) ≫ ((𝟙 W ⊗ₘ braid X Y) ⊗ₘ 𝟙 Z) ≫ (assocInv W Y X ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X) ≫ assoc W (Y ⊗ Z) X) (whiskerRightIso ((whiskerLeftEquivUnit W (assocUnit Y Z X)).symm) (assocInv W (Y ⊗ Z) X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z) ≫ (assoc W X Y ⊗ₘ 𝟙 Z) ≫ ((𝟙 W ⊗ₘ braid X Y) ⊗ₘ 𝟙 Z) ≫ (assocInv W Y X ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X)) ((assocUnit W (Y ⊗ Z) X).symm) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W)) (whiskerRightIso ((tensorLeftComp X ((𝟙 Y ⊗ₘ braid Z W)) (assocInv Y W Z ≫ (braid Y W ⊗ₘ 𝟙 Z))).symm) (assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z) ≫ (assoc W X Y ⊗ₘ 𝟙 Z) ≫ ((𝟙 W ⊗ₘ braid X Y) ⊗ₘ 𝟙 Z) ≫ (assocInv W Y X ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W))) (whiskerRightIso ((tensorLeftComp X (assocInv Y W Z) ((braid Y W ⊗ₘ 𝟙 Z))).symm) (assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z) ≫ (assoc W X Y ⊗ₘ 𝟙 Z) ≫ ((𝟙 W ⊗ₘ braid X Y) ⊗ₘ 𝟙 Z) ≫ (assocInv W Y X ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z)) (whiskerRightIso (assocInvNat (𝟙 X) (braid Y W) (𝟙 Z)) ((assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z) ≫ (assoc W X Y ⊗ₘ 𝟙 Z) ≫ ((𝟙 W ⊗ₘ braid X Y) ⊗ₘ 𝟙 Z) ≫ (assocInv W Y X ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- **Boundary c1 | c4.** The 43-move hom chain of Region6f4b₅a–f. -/
theorem slideBnd14_eq_NF (X Y Z W : B) : slideBnd14 X Y Z W = slideBnd14NF X Y Z W := by
  unfold slideBnd14 slideBnd14NF slideC1Tail slideC4Head
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso,
    BicategoricalCoherence.right_iso, Iso.trans_hom, Iso.refl_hom, 
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  calc _ = 𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z) ≫ (assoc W X Y ⊗ₘ 𝟙 Z) ≫ ((𝟙 W ⊗ₘ braid X Y) ⊗ₘ 𝟙 Z) ≫ assoc W (Y ⊗ X) Z ≫ (𝟙 W ⊗ₘ assoc Y X Z) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 W ⊗ₘ assocInv Y Z X) ≫ assocInv W (Y ⊗ Z) X) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z)) ◁ ((tensorRightIso₃₃ (hexR X W Y) Z).inv ▷ (assoc W (Y ⊗ X) Z ≫ (𝟙 W ⊗ₘ assoc Y X Z) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 W ⊗ₘ assocInv Y Z X) ≫ assocInv W (Y ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ (assoc X W Y ⊗ₘ 𝟙 Z) ≫ (braid X (W ⊗ Y) ⊗ₘ 𝟙 Z)) ◁ ((pentagonator W Y X Z).hom ▷ ((𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 W ⊗ₘ assocInv Y Z X) ≫ assocInv W (Y ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ (assoc X W Y ⊗ₘ 𝟙 Z) ≫ (braid X (W ⊗ Y) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z) ◁ ((assocNat (𝟙 W) (𝟙 Y) (braid X Z)).inv ▷ ((𝟙 W ⊗ₘ assocInv Y Z X) ≫ assocInv W (Y ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ (assoc X W Y ⊗ₘ 𝟙 Z) ≫ (braid X (W ⊗ Y) ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z) ◁ ((tensorIdLeft W Y (braid X Z)).hom ▷ (assoc W Y (Z ⊗ X) ≫ (𝟙 W ⊗ₘ assocInv Y Z X) ≫ assocInv W (Y ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ (assoc X W Y ⊗ₘ 𝟙 Z)) ◁ ((hexR X (W ⊗ Y) Z).inv ▷ (assoc W Y (Z ⊗ X) ≫ (𝟙 W ⊗ₘ assocInv Y Z X) ≫ assocInv W (Y ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ (assoc X W Y ⊗ₘ 𝟙 Z) ≫ assoc X (W ⊗ Y) Z ≫ braid X ((W ⊗ Y) ⊗ Z)) ◁ ((pentagonator W Y Z X).inv ▷ ((𝟙 W ⊗ₘ assocInv Y Z X) ≫ assocInv W (Y ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ (assoc X W Y ⊗ₘ 𝟙 Z) ≫ assoc X (W ⊗ Y) Z ≫ braid X ((W ⊗ Y) ⊗ Z) ≫ (assoc W Y Z ⊗ₘ 𝟙 X) ≫ assoc W (Y ⊗ Z) X) ◁ ((whiskerLeftEquivUnit W (assocUnit Y Z X)).inv ▷ (assocInv W (Y ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ (assoc X W Y ⊗ₘ 𝟙 Z) ≫ assoc X (W ⊗ Y) Z ≫ braid X ((W ⊗ Y) ⊗ Z) ≫ (assoc W Y Z ⊗ₘ 𝟙 X)) ◁ ((assocUnit W (Y ⊗ Z) X).inv) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z) ◁ ((whiskerRightEquivCounit (assocCounit X W Y) Z).hom ▷ (assoc X (W ⊗ Y) Z ≫ braid X ((W ⊗ Y) ⊗ Z) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W)) ◁ ((assocCounit X (W ⊗ Y) Z).hom ▷ (braid X ((W ⊗ Y) ⊗ Z) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W)) ◁ ((tensorLeftComp X ((𝟙 Y ⊗ₘ braid Z W)) (assocInv Y W Z ≫ (braid Y W ⊗ₘ 𝟙 Z))).inv ▷ (braid X ((W ⊗ Y) ⊗ Z) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W))) ◁ ((tensorLeftComp X (assocInv Y W Z) ((braid Y W ⊗ₘ 𝟙 Z))).inv ▷ (braid X ((W ⊗ Y) ⊗ Z) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z)) ◁ ((assocCounit X (Y ⊗ W) Z).inv ▷ ((𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z)) ≫ braid X ((W ⊗ Y) ⊗ Z) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z)) ≫ braid X ((W ⊗ Y) ⊗ Z)) ◁ ((assocUnit (W ⊗ Y) Z X).hom ▷ ((assoc W Y Z ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z) ◁ ((assocNat (𝟙 X) (braid Y W) (𝟙 Z)).inv ▷ (braid X ((W ⊗ Y) ⊗ Z) ≫ assoc (W ⊗ Y) Z X ≫ assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ ((𝟙 X ⊗ₘ braid Y W) ⊗ₘ 𝟙 Z)) ◁ ((hexR X (W ⊗ Y) Z).hom ▷ (assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ ((𝟙 X ⊗ₘ braid Y W) ⊗ₘ 𝟙 Z) ≫ (braid X (W ⊗ Y) ⊗ₘ 𝟙 Z)) ◁ ((whiskerRightEquivUnit (assocUnit W Y X) Z).hom ▷ (assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ ((𝟙 X ⊗ₘ braid Y W) ⊗ₘ 𝟙 Z)) ◁ ((whiskerRightEquivCounit (assocCounit X W Y) Z).inv ▷ ((braid X (W ⊗ Y) ⊗ₘ 𝟙 Z) ≫ (assoc W Y X ⊗ₘ 𝟙 Z) ≫ (assocInv W Y X ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ ((𝟙 X ⊗ₘ braid Y W) ⊗ₘ 𝟙 Z) ≫ (assocInv X W Y ⊗ₘ 𝟙 Z)) ◁ ((tensorRightIso₃₃ (hexR X W Y) Z).hom ▷ ((assocInv W Y X ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ⊗≫
        𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ ((𝟙 X ⊗ₘ braid Y W) ⊗ₘ 𝟙 Z) ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z) ≫ (assoc W X Y ⊗ₘ 𝟙 Z) ≫ ((𝟙 W ⊗ₘ braid X Y) ⊗ₘ 𝟙 Z) ≫ (assocInv W Y X ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X)) := by bicategory
    _ = 𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z) ≫ (assoc W X Y ⊗ₘ 𝟙 Z) ≫ ((𝟙 W ⊗ₘ braid X Y) ⊗ₘ 𝟙 Z) ≫ assoc W (Y ⊗ X) Z ≫ (𝟙 W ⊗ₘ assoc Y X Z) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 W ⊗ₘ assocInv Y Z X) ≫ assocInv W (Y ⊗ Z) X) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z) ≫ (assoc W X Y ⊗ₘ 𝟙 Z) ≫ ((𝟙 W ⊗ₘ braid X Y) ⊗ₘ 𝟙 Z)) ◁ ((varSrcFirst (whiskerRightEquivCounit (assocCounit W Y X) Z) (pentagonator W Y X Z)).hom ▷ ((𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 W ⊗ₘ assocInv Y Z X) ≫ assocInv W (Y ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z) ≫ (assoc W X Y ⊗ₘ 𝟙 Z) ≫ ((𝟙 W ⊗ₘ braid X Y) ⊗ₘ 𝟙 Z) ≫ (assocInv W Y X ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z) ◁ ((assocNat (𝟙 W) (𝟙 Y) (braid X Z)).inv ▷ ((𝟙 W ⊗ₘ assocInv Y Z X) ≫ assocInv W (Y ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z) ≫ (assoc W X Y ⊗ₘ 𝟙 Z) ≫ ((𝟙 W ⊗ₘ braid X Y) ⊗ₘ 𝟙 Z) ≫ (assocInv W Y X ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z) ◁ ((tensorIdLeft W Y (braid X Z)).hom ▷ (assoc W Y (Z ⊗ X) ≫ (𝟙 W ⊗ₘ assocInv Y Z X) ≫ assocInv W (Y ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z) ≫ (assoc W X Y ⊗ₘ 𝟙 Z) ≫ ((𝟙 W ⊗ₘ braid X Y) ⊗ₘ 𝟙 Z) ≫ (assocInv W Y X ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z)) ◁ ((varSrcFirst (assocCounit (W ⊗ Y) Z X) ((pentagonator W Y Z X).symm)).hom ▷ ((𝟙 W ⊗ₘ assocInv Y Z X) ≫ assocInv W (Y ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z) ≫ (assoc W X Y ⊗ₘ 𝟙 Z) ≫ ((𝟙 W ⊗ₘ braid X Y) ⊗ₘ 𝟙 Z) ≫ (assocInv W Y X ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X) ≫ assoc W (Y ⊗ Z) X) ◁ ((whiskerLeftEquivUnit W (assocUnit Y Z X)).inv ▷ (assocInv W (Y ⊗ Z) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z) ≫ (assoc W X Y ⊗ₘ 𝟙 Z) ≫ ((𝟙 W ⊗ₘ braid X Y) ⊗ₘ 𝟙 Z) ≫ (assocInv W Y X ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X)) ◁ ((assocUnit W (Y ⊗ Z) X).inv) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W)) ◁ ((tensorLeftComp X ((𝟙 Y ⊗ₘ braid Z W)) (assocInv Y W Z ≫ (braid Y W ⊗ₘ 𝟙 Z))).inv ▷ (assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z) ≫ (assoc W X Y ⊗ₘ 𝟙 Z) ≫ ((𝟙 W ⊗ₘ braid X Y) ⊗ₘ 𝟙 Z) ≫ (assocInv W Y X ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W))) ◁ ((tensorLeftComp X (assocInv Y W Z) ((braid Y W ⊗ₘ 𝟙 Z))).inv ▷ (assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z) ≫ (assoc W X Y ⊗ₘ 𝟙 Z) ≫ ((𝟙 W ⊗ₘ braid X Y) ⊗ₘ 𝟙 Z) ≫ (assocInv W Y X ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z)) ◁ ((assocInvNat (𝟙 X) (braid Y W) (𝟙 Z)).hom ▷ ((assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z) ≫ (assoc W X Y ⊗ₘ 𝟙 Z) ≫ ((𝟙 W ⊗ₘ braid X Y) ⊗ₘ 𝟙 Z) ≫ (assocInv W Y X ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ⊗≫
        𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ ((𝟙 X ⊗ₘ braid Y W) ⊗ₘ 𝟙 Z) ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z) ≫ (assoc W X Y ⊗ₘ 𝟙 Z) ≫ ((𝟙 W ⊗ₘ braid X Y) ⊗ₘ 𝟙 Z) ≫ (assocInv W Y X ⊗ₘ 𝟙 Z) ≫ assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X)) := (bnd14a X Y Z W).trans ((bnd14b X Y Z W).trans ((bnd14c X Y Z W).trans ((bnd14d X Y Z W).trans ((bnd14e X Y Z W).trans (bnd14f X Y Z W)))))
    _ = _ := by bicategory

set_option maxHeartbeats 1000000 in
/-- The slide block regrouped around the boundary c1 | c4. -/
theorem slideHexSMidFlat_regroup (X Y Z W : B) : slideHexSMidFlat X Y Z W =
    (Iso.refl _ ≪⊗≫ slideC1Head X Y Z W ≪⊗≫ slideBnd14 X Y Z W ≪⊗≫ slideC4Yb X Y Z W ≪⊗≫ slideC4Tail X Y Z W ≪⊗≫
      slideFlatC5 X Y Z W ≪⊗≫ slideFlatC6 X Y Z W ≪⊗≫ slideFlatC7 X Y Z W ≪⊗≫ Iso.refl _ :
      ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ (𝟙 X ⊗ₘ assoc W Y Z)) ≫ braid X (W ⊗ (Y ⊗ Z)) ≅
      braid X ((Y ⊗ Z) ⊗ W) ≫ ((assoc Y Z W ⊗ₘ 𝟙 X) ≫ (((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) ≫
        (assoc W Y Z ⊗ₘ 𝟙 X))) := by
  unfold slideHexSMidFlat
  rw [slideFlatC1_split, slideFlatC4_split]
  unfold slideBnd14
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, 
    Iso.trans_hom, Iso.refl_hom, 
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
