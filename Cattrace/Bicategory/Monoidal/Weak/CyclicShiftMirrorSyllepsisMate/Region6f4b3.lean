import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4b2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT20b

/-!
# Region 6f₄b₃ of the MIRROR mate identity: the letter slides of the right strand `S` across `hexRTgt R' S' R` — blocks form and flat form

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02): the mirror of SU2's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4b3` (md5 e07bbff3; Stage 3 M-half (A), normal form of `Λ_Rᵐ`). `cyclicShiftMirrorSlideZMidE` (T20bᵐ) is the slide block of `Y₃ᵐ`; in generic letters: `slideRHexRMidBlocks X Y Z W` (the seven atoms in their places:
the three associator slides in their blocks normal forms `slideRAssocInvNF`/`slideRAssocNF`, the two unfusions, T20bᵐ's two `…FreeBreen` slides),
`slideZMidEMirror_eq_blocks`; `slideRFlatC1 … C7` with `slideRBlocksC1_eq …` (each atom letter for letter in its place); `slideRHexRMidFlat` and
`slideZMidEMirror_eq_flat`.
Generic declarations are twins at SU2's argument lists (`slide… ↦ slideR…`, `HexS ↦ HexR`, `bnd14… ↦ bndR14…`); generator `BB/cs/s3/gen_region.py` on
`gm.py` (objects reversed, `assoc ↔ assocInv`, `hexR ↔ hexS`, `pentagonator ↔ pentRev`, `assocNat ↔ assocInvNat`, `tensorLeftComp ↔ tensorRightComp`,
`whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`,
`braidNatSndViaBreen X Y Z ↦ braidNatFstViaBreenR Z Y X`, `breenFramedIsoMirror ↦ breenFramedIsoMirrorR`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letterwise mirror of `slideHexSMidBlocks` (lower module Region6f4b3). -/
def slideRHexRMidBlocks (X Y Z W : B) :
    ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ (assocInv Z Y W ⊗ₘ 𝟙 X)) ≫ braid ((Z ⊗ Y) ⊗ W) X ≅
      braid (W ⊗ (Z ⊗ Y)) X ≫ ((𝟙 X ⊗ₘ assocInv W Z Y) ≫ ((𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y))) ≫ (𝟙 X ⊗ₘ assocInv Z Y W)) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X)) (slideRAssocInvNF X W Y Z) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X)) (whiskerRightIso ((tensorRightComp (braid W Z ⊗ₘ 𝟙 Y) (assoc Z W Y ≫ (𝟙 Z ⊗ₘ braid W Y)) X).symm) (braid (Z ⊗ (Y ⊗ W)) X ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) (whiskerRightIso ((tensorRightComp (assoc Z W Y) (𝟙 Z ⊗ₘ braid W Y) X).symm) (braid (Z ⊗ (Y ⊗ W)) X ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X)) (whiskerRightIso (slideRWhiskerLeftFreeBreen X Y W Z) ((𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) (whiskerRightIso (slideRAssocNF X Y W Z) ((𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X)) (whiskerRightIso (slideRWhiskerRightFreeBreen X Y Z W) ((𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerRightIso (slideRAssocInvNF X Y Z W) ((𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W)) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `slideZMidE_eq_blocks` (lower module Region6f4b3). -/
theorem slideZMidEMirror_eq_blocks (R R' S S' : B) :
    cyclicShiftMirrorSlideZMidE R R' S S' = slideRHexRMidBlocks S R S' R' := by
  unfold cyclicShiftMirrorSlideZMidE
  rw [braidNatR_assocInv_eq_NF S R' R S', braidNatR_assoc_eq_NF S R R' S', braidNatR_assocInv_eq_NF S R S' R']
  unfold slideRHexRMidBlocks
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  bicategory

/-- The letterwise mirror of `slideFlatC1` (lower module Region6f4b3). -/
def slideRFlatC1 (X Y Z W : B) :
    ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X)) ≫ ((assocInv Z Y W ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ Y) ⊗ W) X) ≅
      ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X)) ≫ (braid (Z ⊗ (Y ⊗ W)) X ≫ (𝟙 X ⊗ₘ assocInv Z Y W)) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X)) (whiskerRightIso ((assocUnit Z (Y ⊗ W) X)) ((assocInv Z Y W ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ Y) ⊗ W) X)) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X) (whiskerRightIso ((whiskerLeftEquivCounit Z ((assocUnit Y W X).symm)).symm) (assocInv Z (Y ⊗ W) X ≫ (assocInv Z Y W ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ Y) ⊗ W) X)) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ assocInv Y W X) ≫ assocInv Z (Y ⊗ W) X ≫ (assocInv Z Y W ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ Y) ⊗ W) X) ((assocCounit X (Z ⊗ Y) W).symm) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ assocInv Y W X) ≫ assocInv Z (Y ⊗ W) X ≫ (assocInv Z Y W ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ Y) ⊗ W) X ≫ assocInv X (Z ⊗ Y) W) (whiskerRightIso (whiskerRightEquivUnit ((assocCounit X Z Y).symm) W) (assoc X (Z ⊗ Y) W)) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X)) (whiskerRightIso ((slideRAssocInvBlocks X W Y Z).symm) ((assoc X Z Y ⊗ₘ 𝟙 W) ≫ assoc X (Z ⊗ Y) W)) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ assocInv Y W X) ≫ assocInv Z (Y ⊗ W) X ≫ braid (Z ⊗ (Y ⊗ W)) X ≫ (𝟙 X ⊗ₘ assocInv Z Y W) ≫ assocInv X (Z ⊗ Y) W) (whiskerRightIso ((whiskerRightEquivUnit ((assocCounit X Z Y).symm) W).symm) (assoc X (Z ⊗ Y) W)) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ assocInv Y W X) ≫ assocInv Z (Y ⊗ W) X ≫ braid (Z ⊗ (Y ⊗ W)) X ≫ (𝟙 X ⊗ₘ assocInv Z Y W)) ((assocCounit X (Z ⊗ Y) W)) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X) (whiskerRightIso ((whiskerLeftEquivCounit Z ((assocUnit Y W X).symm))) (assocInv Z (Y ⊗ W) X ≫ braid (Z ⊗ (Y ⊗ W)) X ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X)) (whiskerRightIso (((assocUnit Z (Y ⊗ W) X)).symm) (braid (Z ⊗ (Y ⊗ W)) X ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `slideBlocksC1_eq` (lower module Region6f4b3). -/
theorem slideRBlocksC1_eq (X Y Z W : B) :
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X)) (slideRAssocInvNF X W Y Z) =
      slideRFlatC1 X Y Z W := by
  unfold slideRFlatC1 slideRAssocInvNF
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  bicategory

/-- The letterwise mirror of `slideFlatC4` (lower module Region6f4b3). -/
def slideRFlatC4 (X Y Z W : B) :
    ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X)) ≫ ((((𝟙 Z ⊗ₘ braid W Y) ⊗ₘ 𝟙 X) ≫ braid (Z ⊗ (Y ⊗ W)) X) ≫ ((𝟙 X ⊗ₘ assocInv Z Y W))) ≅
      ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X)) ≫ ((braid (Z ⊗ (W ⊗ Y)) X ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y))) ≫ ((𝟙 X ⊗ₘ assocInv Z Y W))) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X)) (whiskerRightIso ((assocUnit Z (W ⊗ Y) X)) (((𝟙 Z ⊗ₘ braid W Y) ⊗ₘ 𝟙 X) ≫ braid (Z ⊗ (Y ⊗ W)) X ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ assocInv Z (W ⊗ Y) X ≫ ((𝟙 Z ⊗ₘ braid W Y) ⊗ₘ 𝟙 X) ≫ braid (Z ⊗ (Y ⊗ W)) X) (whiskerRightIso ((assocCounit X Z (Y ⊗ W)).symm) ((𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X) (whiskerRightIso ((assocInvNat (𝟙 Z) (braid W Y) (𝟙 X)).symm) (braid (Z ⊗ (Y ⊗ W)) X ≫ assocInv X Z (Y ⊗ W) ≫ assoc X Z (Y ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ (braid W Y ⊗ₘ 𝟙 X))) (whiskerRightIso (hexS Z (Y ⊗ W) X) (assoc X Z (Y ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X) (whiskerRightIso (whiskerNatLeft (𝟙 Z) (braidNatFstViaBreenR W Y X)) (assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X)) (whiskerRightIso (assocInvNat (𝟙 Z) (𝟙 X) (braid W Y)) ((braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X) ≫ assocInv Z X (W ⊗ Y)) (whiskerRightIso (whiskerNatRight (braidNat (𝟙 Z) (𝟙 X)) (braid W Y)) (assoc X Z (Y ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X) (whiskerRightIso ((hexS Z (W ⊗ Y) X).symm) (((𝟙 X ⊗ₘ 𝟙 Z) ⊗ₘ braid W Y) ≫ assoc X Z (Y ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X) (whiskerRightIso ((assocInvNat (𝟙 X) (𝟙 Z) (braid W Y)).symm) (assoc X Z (Y ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y))) (whiskerRightIso ((assocCounit X Z (Y ⊗ W))) ((𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X)) (whiskerRightIso (((assocUnit Z (W ⊗ Y) X)).symm) (braid (Z ⊗ (W ⊗ Y)) X ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `slideBlocksC4_eq` (lower module Region6f4b3). -/
theorem slideRBlocksC4_eq (X Y Z W : B) :
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X)) (whiskerRightIso (slideRWhiskerLeftFreeBreen X Y W Z) ((𝟙 X ⊗ₘ assocInv Z Y W))) =
      slideRFlatC4 X Y Z W := by
  unfold slideRFlatC4 slideRWhiskerLeftFreeBreen slideRWhiskerLeftHexSBreen
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  bicategory

/-- The letterwise mirror of `slideFlatC5` (lower module Region6f4b3). -/
def slideRFlatC5 (X Y Z W : B) :
    ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ≫ (((assoc Z W Y ⊗ₘ 𝟙 X) ≫ braid (Z ⊗ (W ⊗ Y)) X) ≫ ((𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≅
      ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ≫ ((braid ((Z ⊗ W) ⊗ Y) X ≫ (𝟙 X ⊗ₘ assoc Z W Y)) ≫ ((𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ braid (Z ⊗ (W ⊗ Y)) X) (whiskerRightIso (whiskerLeftEquivUnit X ((assocCounit Z W Y).symm)) ((𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X)) (whiskerRightIso ((assocUnit Z (W ⊗ Y) X)) (braid (Z ⊗ (W ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv Z W Y) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X) (whiskerRightIso ((whiskerLeftEquivCounit Z ((assocUnit W Y X).symm)).symm) (assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv Z W Y) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv Z W Y)) (whiskerRightIso ((assocCounit X (Z ⊗ W) Y).symm) ((𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv Z W Y) ≫ assocInv X (Z ⊗ W) Y) (whiskerRightIso (whiskerRightEquivUnit ((assocCounit X Z W).symm) Y) (assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) (whiskerRightIso (slideRAssocInvBlocks X Y W Z) ((assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X ≫ assocInv X (Z ⊗ W) Y) (whiskerRightIso ((whiskerRightEquivUnit ((assocCounit X Z W).symm) Y).symm) (assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ assocInv W Y X) ≫ assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X) (whiskerRightIso ((assocCounit X (Z ⊗ W) Y)) ((𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X) (whiskerRightIso ((whiskerLeftEquivCounit Z ((assocUnit W Y X).symm))) (assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X)) (whiskerRightIso (((assocUnit Z (W ⊗ Y) X)).symm) ((assocInv Z W Y ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) (whiskerRightIso (whiskerRightEquivCounit ((assocUnit Z W Y).symm) X) (braid ((Z ⊗ W) ⊗ Y) X ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `slideBlocksC5_eq` (lower module Region6f4b3). -/
theorem slideRBlocksC5_eq (X Y Z W : B) :
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) (whiskerRightIso (slideRAssocNF X Y W Z) ((𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) =
      slideRFlatC5 X Y Z W := by
  unfold slideRFlatC5 slideRAssocNF slideRAssocInvNF
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  bicategory

/-- The letterwise mirror of `slideFlatC6` (lower module Region6f4b3). -/
def slideRFlatC6 (X Y Z W : B) :
    ((assocInv W Z Y ⊗ₘ 𝟙 X)) ≫ ((((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X) ≫ ((𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≅
      ((assocInv W Z Y ⊗ₘ 𝟙 X)) ≫ ((braid ((W ⊗ Z) ⊗ Y) X ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y))) ≫ ((𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X)) (whiskerRightIso ((assocUnit (W ⊗ Z) Y X)) (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X ≫ assocInv (W ⊗ Z) Y X ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X) (whiskerRightIso ((assocCounit X (Z ⊗ W) Y).symm) ((𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X) (whiskerRightIso ((assocInvNat (braid W Z) (𝟙 Y) (𝟙 X)).symm) (braid ((Z ⊗ W) ⊗ Y) X ≫ assocInv X (Z ⊗ W) Y ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X ≫ (braid W Z ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X))) (whiskerRightIso (hexS (Z ⊗ W) Y X) (assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X) (whiskerRightIso (whiskerNatLeft (braid W Z) (braidNat (𝟙 Y) (𝟙 X))) (assocInv (Z ⊗ W) X Y ≫ (braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X)) (whiskerRightIso (assocInvNat (braid W Z) (𝟙 X) (𝟙 Y)) ((braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y) (whiskerRightIso (whiskerNatRight (braidNatFstViaBreenR W Z X) (𝟙 Y)) (assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X) (whiskerRightIso ((hexS (W ⊗ Z) Y X).symm) (((𝟙 X ⊗ₘ braid W Z) ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X ≫ assocInv (W ⊗ Z) Y X ≫ braid ((W ⊗ Z) ⊗ Y) X) (whiskerRightIso ((assocInvNat (𝟙 X) (braid W Z) (𝟙 Y)).symm) (assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X ≫ assocInv (W ⊗ Z) Y X ≫ braid ((W ⊗ Z) ⊗ Y) X ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y))) (whiskerRightIso ((assocCounit X (Z ⊗ W) Y)) ((𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X)) (whiskerRightIso (((assocUnit (W ⊗ Z) Y X)).symm) (braid ((W ⊗ Z) ⊗ Y) X ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `slideBlocksC6_eq` (lower module Region6f4b3). -/
theorem slideRBlocksC6_eq (X Y Z W : B) :
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X)) (whiskerRightIso (slideRWhiskerRightFreeBreen X Y Z W) ((𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) =
      slideRFlatC6 X Y Z W := by
  unfold slideRFlatC6 slideRWhiskerRightFreeBreen slideRWhiskerRightHexSBreen
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  bicategory

/-- The letterwise mirror of `slideFlatC7` (lower module Region6f4b3). -/
def slideRFlatC7 (X Y Z W : B) :
    (((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ≫ ((𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≅
      ((braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ≫ ((𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso ((assocUnit W (Z ⊗ Y) X)) ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W)) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X) (whiskerRightIso ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).symm) (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) (whiskerRightIso ((assocCounit X (W ⊗ Z) Y).symm) ((𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X ≫ assocInv X (W ⊗ Z) Y) (whiskerRightIso (whiskerRightEquivUnit ((assocCounit X W Z).symm) Y) (assoc X (W ⊗ Z) Y ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X)) (whiskerRightIso ((slideRAssocInvBlocks X Y Z W).symm) ((assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≫ assocInv X (W ⊗ Z) Y) (whiskerRightIso ((whiskerRightEquivUnit ((assocCounit X W Z).symm) Y).symm) (assoc X (W ⊗ Z) Y ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) (whiskerRightIso ((assocCounit X (W ⊗ Z) Y)) ((𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X) (whiskerRightIso ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm))) (assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerRightIso (((assocUnit W (Z ⊗ Y) X)).symm) (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W)) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `slideBlocksC7_eq` (lower module Region6f4b3). -/
theorem slideRBlocksC7_eq (X Y Z W : B) :
    whiskerRightIso (slideRAssocInvNF X Y Z W) ((𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W)) =
      slideRFlatC7 X Y Z W := by
  unfold slideRFlatC7 slideRAssocInvNF
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  bicategory

/-- The letterwise mirror of `slideHexSMidFlat` (lower module Region6f4b3). -/
def slideRHexRMidFlat (X Y Z W : B) :
    ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ (assocInv Z Y W ⊗ₘ 𝟙 X)) ≫ braid ((Z ⊗ Y) ⊗ W) X ≅
      braid (W ⊗ (Z ⊗ Y)) X ≫ ((𝟙 X ⊗ₘ assocInv W Z Y) ≫ ((𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y))) ≫ (𝟙 X ⊗ₘ assocInv Z Y W)) :=
  Iso.refl _ ≪⊗≫ slideRFlatC1 X Y Z W ≪⊗≫ whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X)) (whiskerRightIso ((tensorRightComp (braid W Z ⊗ₘ 𝟙 Y) (assoc Z W Y ≫ (𝟙 Z ⊗ₘ braid W Y)) X).symm) (braid (Z ⊗ (Y ⊗ W)) X ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) (whiskerRightIso ((tensorRightComp (assoc Z W Y) (𝟙 Z ⊗ₘ braid W Y) X).symm) (braid (Z ⊗ (Y ⊗ W)) X ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    slideRFlatC4 X Y Z W ≪⊗≫ slideRFlatC5 X Y Z W ≪⊗≫
    slideRFlatC6 X Y Z W ≪⊗≫ slideRFlatC7 X Y Z W ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `slideZMidE_eq_flat` (lower module Region6f4b3). -/
theorem slideZMidEMirror_eq_flat (R R' S S' : B) :
    cyclicShiftMirrorSlideZMidE R R' S S' = slideRHexRMidFlat S R S' R' := by
  rw [slideZMidEMirror_eq_blocks]
  unfold slideRHexRMidBlocks slideRHexRMidFlat
  rw [slideRBlocksC1_eq, slideRBlocksC4_eq, slideRBlocksC5_eq, slideRBlocksC6_eq, slideRBlocksC7_eq]

end BraidedMonoidalBicategory
end Cattrace

