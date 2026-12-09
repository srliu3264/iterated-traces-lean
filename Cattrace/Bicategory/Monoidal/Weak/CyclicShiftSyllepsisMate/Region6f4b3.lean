import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4b2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20b

/-!
# Region 6f₄b₃: the letter slides of `S` across `hexSTgt R S' R'` — blocks form and flat form

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand SU2, 2026-11-18; Stage 3 M-half (A), Region6f4b). `cyclicShiftSlideZMidE`
(CR, T20b) is `Y₃`'s slide block: `S` across `a_{R',R,S'}`, the three letters of `hexSTgt R S' R'` and `a_{R,S',R'}`. In generic letters
`X Y Z W := S R S' R'`:

* `slideHexSMidBlocks`: the seven atoms in their places — the three associator slides in their blocks normal forms (`slideAssocNF`,
  `slideAssocInvNF`, Region6f4b₁/₂), the two unfusions of `X ⊗ hexSTgt Y Z W` (`tensorLeftComp`), T20b's two `…FreeBreen` slides;
  `slideZMidE_eq_blocks`: the T20b cell is this chain (three `rw`s and coherence).
* `slideFlatC1 … slideFlatC7`: each of the five non-elementary atoms written letter for letter in its place of the slide word (53 cells in all);
  `slideBlocksC1_eq …`: the whiskered atom is its flat expansion (coherence, one small proof each — one coherence proof for the whole chain
  does not terminate in the budget, 2026-11-18).
* `slideHexSMidFlat`: the chain of the expansions; `slideZMidE_eq_flat`: the T20b cell is the flat chain (`rw` with the five lemmas).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The slides of `X` across `a_{W,Y,Z}`, the letters of `hexSTgt Y Z W` and `a_{Y,Z,W}`: the seven atoms in their places. -/
def slideHexSMidBlocks (X Y Z W : B) :
    ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ (𝟙 X ⊗ₘ assoc W Y Z)) ≫ braid X (W ⊗ (Y ⊗ Z)) ≅
      braid X ((Y ⊗ Z) ⊗ W) ≫ ((assoc Y Z W ⊗ₘ 𝟙 X) ≫ (((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) ≫
        (assoc W Y Z ⊗ₘ 𝟙 X)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W)) (slideAssocNF X W Y Z) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W)) (whiskerRightIso ((tensorLeftComp X (𝟙 Y ⊗ₘ braid Z W) (assocInv Y W Z ≫ (braid Y W ⊗ₘ 𝟙 Z))).symm) (braid X ((W ⊗ Y) ⊗ Z) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W))) (whiskerRightIso ((tensorLeftComp X (assocInv Y W Z) (braid Y W ⊗ₘ 𝟙 Z)).symm) (braid X ((W ⊗ Y) ⊗ Z) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z)) (whiskerRightIso (slideWhiskerRightFreeBreen X Y W Z) ((assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W))) (whiskerRightIso (slideAssocInvNF X Y W Z) (((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W)) (whiskerRightIso (slideWhiskerLeftFreeBreen X Y Z W) ((assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerRightIso (slideAssocNF X Y Z W) (((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X)) ≪⊗≫
    Iso.refl _

/-- `cyclicShiftSlideZMidE` (T20b) is the blocks chain at `(S, R, S', R')`. -/
theorem slideZMidE_eq_blocks (R R' S S' : B) : cyclicShiftSlideZMidE R R' S S' = slideHexSMidBlocks S R S' R' := by
  unfold cyclicShiftSlideZMidE
  rw [braidNat_assoc_eq_NF S R' R S', braidNat_assocInv_eq_NF S R R' S', braidNat_assoc_eq_NF S R S' R']
  unfold slideHexSMidBlocks
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, 
    Iso.trans_hom, Iso.refl_hom, 
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  bicategory

/-- `slideAssocNF X W Y Z` in its place of the slide word, letter for letter: the slide of `X` across `a_{W,Y,Z}` (`slideAssocNF X W Y Z`: four unit pairs around BRK-A's faces). -/
def slideFlatC1 (X Y Z W : B) :
    ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W)) ≫ ((𝟙 X ⊗ₘ assoc W Y Z) ≫ braid X (W ⊗ (Y ⊗ Z))) ≅
      ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W)) ≫ (braid X ((W ⊗ Y) ⊗ Z) ≫ (assoc W Y Z ⊗ₘ 𝟙 X)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W)) (whiskerRightIso ((assocCounit X (W ⊗ Y) Z).symm) ((𝟙 X ⊗ₘ assoc W Y Z) ≫ braid X (W ⊗ (Y ⊗ Z)))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit X W Y) Z).symm) (assoc X (W ⊗ Y) Z ≫ (𝟙 X ⊗ₘ assoc W Y Z) ≫ braid X (W ⊗ (Y ⊗ Z)))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ (assoc X W Y ⊗ₘ 𝟙 Z) ≫ assoc X (W ⊗ Y) Z ≫ (𝟙 X ⊗ₘ assoc W Y Z) ≫ braid X (W ⊗ (Y ⊗ Z))) (assocUnit W (Y ⊗ Z) X) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ (assoc X W Y ⊗ₘ 𝟙 Z) ≫ assoc X (W ⊗ Y) Z ≫ (𝟙 X ⊗ₘ assoc W Y Z) ≫ braid X (W ⊗ (Y ⊗ Z)) ≫ assoc W (Y ⊗ Z) X) (whiskerRightIso (whiskerLeftEquivUnit W (assocUnit Y Z X)) (assocInv W (Y ⊗ Z) X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z)) (whiskerRightIso ((slideAssocBlocks X W Y Z).symm) ((𝟙 W ⊗ₘ assocInv Y Z X) ≫ assocInv W (Y ⊗ Z) X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ (assoc X W Y ⊗ₘ 𝟙 Z) ≫ assoc X (W ⊗ Y) Z ≫ braid X ((W ⊗ Y) ⊗ Z) ≫ (assoc W Y Z ⊗ₘ 𝟙 X) ≫ assoc W (Y ⊗ Z) X) (whiskerRightIso ((whiskerLeftEquivUnit W (assocUnit Y Z X)).symm) (assocInv W (Y ⊗ Z) X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ (assoc X W Y ⊗ₘ 𝟙 Z) ≫ assoc X (W ⊗ Y) Z ≫ braid X ((W ⊗ Y) ⊗ Z) ≫ (assoc W Y Z ⊗ₘ 𝟙 X)) ((assocUnit W (Y ⊗ Z) X).symm) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ assocInv X (W ⊗ Y) Z) (whiskerRightIso (((whiskerRightEquivCounit (assocCounit X W Y) Z).symm).symm) (assoc X (W ⊗ Y) Z ≫ braid X ((W ⊗ Y) ⊗ Z) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W)) (whiskerRightIso (((assocCounit X (W ⊗ Y) Z).symm).symm) (braid X ((W ⊗ Y) ⊗ Z) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    Iso.refl _

/-- The atom `slideAssocNF X W Y Z` of `slideHexSMidBlocks` is `slideFlatC1`. -/
theorem slideBlocksC1_eq (X Y Z W : B) :
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W)) (slideAssocNF X W Y Z) =
      slideFlatC1 X Y Z W := by
  unfold slideFlatC1 slideAssocNF
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso,
    BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.refl_hom, 
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  bicategory

/-- `slideWhiskerRightFreeBreen X Y W Z` in its place of the slide word, letter for letter: T20b's `slideWhiskerRightFreeBreen X Y W Z` (the `a`-counit/unit pair `k1 k2`, the squares `h1 h4 h7`, the hexagon openings `h2`/`h6`, the far move `h5`, the Yang–Baxter `h3`). -/
def slideFlatC4 (X Y Z W : B) :
    ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z)) ≫ (((𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z)) ≫ braid X ((W ⊗ Y) ⊗ Z)) ≫ ((assoc W Y Z ⊗ₘ 𝟙 X))) ≅
      ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z)) ≫ ((braid X ((Y ⊗ W) ⊗ Z) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) ≫ ((assoc W Y Z ⊗ₘ 𝟙 X))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z)) (whiskerRightIso ((assocCounit X (Y ⊗ W) Z).symm) ((𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z)) ≫ braid X ((W ⊗ Y) ⊗ Z) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z)) ≫ braid X ((W ⊗ Y) ⊗ Z)) (whiskerRightIso (assocUnit (W ⊗ Y) Z X) ((assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z) (whiskerRightIso ((assocNat (𝟙 X) (braid Y W) (𝟙 Z)).symm) (braid X ((W ⊗ Y) ⊗ Z) ≫ assoc (W ⊗ Y) Z X ≫ assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ ((𝟙 X ⊗ₘ braid Y W) ⊗ₘ 𝟙 Z)) (whiskerRightIso (hexR X (W ⊗ Y) Z) (assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z) (whiskerRightIso (whiskerNatRight (braidNatSndViaBreen X Y W) (𝟙 Z)) (assoc (W ⊗ Y) X Z ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z)) (whiskerRightIso (assocNat (braid Y W) (𝟙 X) (𝟙 Z)) ((𝟙 (W ⊗ Y) ⊗ₘ braid X Z) ≫ assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (braid X (Y ⊗ W) ⊗ₘ 𝟙 Z) ≫ assoc (Y ⊗ W) X Z) (whiskerRightIso (whiskerNatLeft (braid Y W) (braidNat (𝟙 X) (𝟙 Z))) (assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z) (whiskerRightIso ((hexR X (Y ⊗ W) Z).symm) ((braid Y W ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 X)) ≫ assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z)) (whiskerRightIso ((assocNat (braid Y W) (𝟙 Z) (𝟙 X)).symm) (assocInv (W ⊗ Y) Z X ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) (whiskerRightIso ((assocUnit (W ⊗ Y) Z X).symm) ((assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z)) (whiskerRightIso (((assocCounit X (Y ⊗ W) Z).symm).symm) (braid X ((Y ⊗ W) ⊗ Z) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    Iso.refl _

/-- The atom `slideWhiskerRightFreeBreen X Y W Z` of `slideHexSMidBlocks` is `slideFlatC4`. -/
theorem slideBlocksC4_eq (X Y Z W : B) :
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z)) (whiskerRightIso (slideWhiskerRightFreeBreen X Y W Z) ((assoc W Y Z ⊗ₘ 𝟙 X))) =
      slideFlatC4 X Y Z W := by
  unfold slideFlatC4 slideWhiskerRightFreeBreen slideWhiskerRightHexRBreen
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso,
    BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.refl_hom, 
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  bicategory

/-- `slideAssocInvNF X Y W Z` in its place of the slide word, letter for letter: the slide of `X` across `a•_{Y,W,Z}` (`slideAssocInvNF X Y W Z`: BRK-A′'s unit dressing `m1 m3` around `slideAssocNF X Y W Z` reversed). -/
def slideFlatC5 (X Y Z W : B) :
    ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W))) ≫ (((𝟙 X ⊗ₘ assocInv Y W Z) ≫ braid X ((Y ⊗ W) ⊗ Z)) ≫ (((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≅
      ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W))) ≫ ((braid X (Y ⊗ (W ⊗ Z)) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X)) ≫ (((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ braid X ((Y ⊗ W) ⊗ Z)) (whiskerRightIso (whiskerRightEquivUnit (assocUnit Y W Z) X) (((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z)) (whiskerRightIso ((assocCounit X (Y ⊗ W) Z).symm) (braid X ((Y ⊗ W) ⊗ Z) ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit X Y W) Z).symm) (assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z) ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z) ≫ (assoc Y W Z ⊗ₘ 𝟙 X)) (whiskerRightIso (assocUnit Y (W ⊗ Z) X) ((assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ braid X ((Y ⊗ W) ⊗ Z) ≫ (assoc Y W Z ⊗ₘ 𝟙 X) ≫ assoc Y (W ⊗ Z) X) (whiskerRightIso (whiskerLeftEquivUnit Y (assocUnit W Z X)) (assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z)) (whiskerRightIso (slideAssocBlocks X Y W Z) ((𝟙 Y ⊗ₘ assocInv W Z X) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ braid X (Y ⊗ (W ⊗ Z)) ≫ assoc Y (W ⊗ Z) X) (whiskerRightIso ((whiskerLeftEquivUnit Y (assocUnit W Z X)).symm) (assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (assoc X Y W ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ braid X (Y ⊗ (W ⊗ Z))) (whiskerRightIso ((assocUnit Y (W ⊗ Z) X).symm) ((assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z) (whiskerRightIso (((whiskerRightEquivCounit (assocCounit X Y W) Z).symm).symm) (assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ assoc Y W Z) ≫ braid X (Y ⊗ (W ⊗ Z)) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z)) (whiskerRightIso (((assocCounit X (Y ⊗ W) Z).symm).symm) ((𝟙 X ⊗ₘ assoc Y W Z) ≫ braid X (Y ⊗ (W ⊗ Z)) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W))) (whiskerRightIso (whiskerLeftEquivCounit X (assocCounit Y W Z)) (braid X (Y ⊗ (W ⊗ Z)) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    Iso.refl _

/-- The atom `slideAssocInvNF X Y W Z` of `slideHexSMidBlocks` is `slideFlatC5`. -/
theorem slideBlocksC5_eq (X Y Z W : B) :
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W))) (whiskerRightIso (slideAssocInvNF X Y W Z) (((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) =
      slideFlatC5 X Y Z W := by
  unfold slideFlatC5 slideAssocInvNF slideAssocNF
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso,
    BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  bicategory

/-- `slideWhiskerLeftFreeBreen X Y Z W` in its place of the slide word, letter for letter: T20b's `slideWhiskerLeftFreeBreen X Y Z W` (`l1 l2`, `j1 j4 j7`, `j2`/`j6`, `j3`, the Yang–Baxter `j5`). -/
def slideFlatC6 (X Y Z W : B) :
    ((𝟙 X ⊗ₘ assoc Y Z W)) ≫ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ braid X (Y ⊗ (W ⊗ Z))) ≫ ((assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≅
      ((𝟙 X ⊗ₘ assoc Y Z W)) ≫ ((braid X (Y ⊗ (Z ⊗ W)) ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X)) ≫ ((assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W)) (whiskerRightIso ((assocCounit X Y (Z ⊗ W)).symm) ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ braid X (Y ⊗ (W ⊗ Z)) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ braid X (Y ⊗ (W ⊗ Z))) (whiskerRightIso (assocUnit Y (W ⊗ Z) X) ((assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) (whiskerRightIso ((assocNat (𝟙 X) (𝟙 Y) (braid Z W)).symm) (braid X (Y ⊗ (W ⊗ Z)) ≫ assoc Y (W ⊗ Z) X ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ braid Z W)) (whiskerRightIso (hexR X Y (W ⊗ Z)) (assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) (whiskerRightIso (whiskerNatRight (braidNat (𝟙 X) (𝟙 Y)) (braid Z W)) (assoc Y X (W ⊗ Z) ≫ (𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W))) (whiskerRightIso (assocNat (𝟙 Y) (𝟙 X) (braid Z W)) ((𝟙 Y ⊗ₘ braid X (W ⊗ Z)) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W)) (whiskerRightIso (whiskerNatLeft (𝟙 Y) (braidNatSndViaBreen X Z W)) (assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) (whiskerRightIso ((hexR X Y (Z ⊗ W)).symm) ((𝟙 Y ⊗ₘ (braid Z W ⊗ₘ 𝟙 X)) ≫ assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ assoc X Y (Z ⊗ W) ≫ braid X (Y ⊗ (Z ⊗ W))) (whiskerRightIso ((assocNat (𝟙 Y) (braid Z W) (𝟙 X)).symm) (assocInv Y (W ⊗ Z) X ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ assoc X Y (Z ⊗ W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X)) (whiskerRightIso ((assocUnit Y (W ⊗ Z) X).symm) ((assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W)) (whiskerRightIso (((assocCounit X Y (Z ⊗ W)).symm).symm) (braid X (Y ⊗ (Z ⊗ W)) ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    Iso.refl _

/-- The atom `slideWhiskerLeftFreeBreen X Y Z W` of `slideHexSMidBlocks` is `slideFlatC6`. -/
theorem slideBlocksC6_eq (X Y Z W : B) :
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W)) (whiskerRightIso (slideWhiskerLeftFreeBreen X Y Z W) ((assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) =
      slideFlatC6 X Y Z W := by
  unfold slideFlatC6 slideWhiskerLeftFreeBreen slideWhiskerLeftHexRBreen
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso,
    BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.refl_hom, 
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  bicategory

/-- `slideAssocNF X Y Z W` in its place of the slide word, letter for letter: the slide of `X` across `a_{Y,Z,W}` (`slideAssocNF X Y Z W`). -/
def slideFlatC7 (X Y Z W : B) :
    (((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ≫ (((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≅
      ((braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ≫ (((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocCounit X (Y ⊗ Z) W).symm) ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X)) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit X Y Z) W).symm) (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) (whiskerRightIso (assocUnit Y (Z ⊗ W) X) (((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X) (whiskerRightIso (whiskerLeftEquivUnit Y (assocUnit Z W X)) (assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)) (whiskerRightIso ((slideAssocBlocks X Y Z W).symm) ((𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X) (whiskerRightIso ((whiskerLeftEquivUnit Y (assocUnit Z W X)).symm) (assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) (whiskerRightIso ((assocUnit Y (Z ⊗ W) X).symm) (((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W) (whiskerRightIso (((whiskerRightEquivCounit (assocCounit X Y Z) W).symm).symm) (assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerRightIso (((assocCounit X (Y ⊗ Z) W).symm).symm) (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X)) ≪⊗≫
    Iso.refl _

/-- The atom `slideAssocNF X Y Z W` of `slideHexSMidBlocks` is `slideFlatC7`. -/
theorem slideBlocksC7_eq (X Y Z W : B) :
    whiskerRightIso (slideAssocNF X Y Z W) (((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X)) =
      slideFlatC7 X Y Z W := by
  unfold slideFlatC7 slideAssocNF
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso,
    BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.refl_hom, 
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  bicategory

/-- The slides of `X` across `a_{W,Y,Z}`, the letters of `hexSTgt Y Z W` and `a_{Y,Z,W}`, letter for letter (53 cells): the chain of the expansions. -/
def slideHexSMidFlat (X Y Z W : B) :
    ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ (𝟙 X ⊗ₘ assoc W Y Z)) ≫ braid X (W ⊗ (Y ⊗ Z)) ≅
      braid X ((Y ⊗ Z) ⊗ W) ≫ ((assoc Y Z W ⊗ₘ 𝟙 X) ≫ (((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) ≫
        (assoc W Y Z ⊗ₘ 𝟙 X)) :=
  Iso.refl _ ≪⊗≫
    slideFlatC1 X Y Z W ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W)) (whiskerRightIso ((tensorLeftComp X (𝟙 Y ⊗ₘ braid Z W) (assocInv Y W Z ≫ (braid Y W ⊗ₘ 𝟙 Z))).symm) (braid X ((W ⊗ Y) ⊗ Z) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W))) (whiskerRightIso ((tensorLeftComp X (assocInv Y W Z) (braid Y W ⊗ₘ 𝟙 Z)).symm) (braid X ((W ⊗ Y) ⊗ Z) ≫ (assoc W Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
    slideFlatC4 X Y Z W ≪⊗≫
    slideFlatC5 X Y Z W ≪⊗≫
    slideFlatC6 X Y Z W ≪⊗≫
    slideFlatC7 X Y Z W ≪⊗≫
    Iso.refl _

/-- `cyclicShiftSlideZMidE` (T20b) is the flat chain at `(S, R, S', R')`. -/
theorem slideZMidE_eq_flat (R R' S S' : B) : cyclicShiftSlideZMidE R R' S S' = slideHexSMidFlat S R S' R' := by
  rw [slideZMidE_eq_blocks]
  unfold slideHexSMidBlocks slideHexSMidFlat
  rw [slideBlocksC1_eq, slideBlocksC4_eq, slideBlocksC5_eq, slideBlocksC6_eq, slideBlocksC7_eq]

end BraidedMonoidalBicategory
end Cattrace
