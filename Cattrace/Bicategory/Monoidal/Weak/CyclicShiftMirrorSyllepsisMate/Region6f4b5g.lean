import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4b5f
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickYangBaxterTransportR

/-!
# Region 6f₄b₅g of the MIRROR mate identity: the boundary c1 | c4 of the slide block in normal form

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02): the mirror of SU2's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4b5g` (md5 801aec12; Stage 3 M-half (A), normal form of `Λ_Rᵐ`). The splits `slideRC1Head/Tail`, `slideRC4Head/Yb/Tail` (`slideRFlatC1_split`, `slideRFlatC4_split`), the boundary `slideRBnd14` and its normal form
(`slideRBnd14_eq_NF`, from `bndR14a–f`), and `slideRHexRMidFlat_regroup`.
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

/-- The letterwise mirror of `slideC1Head` (lower module Region6f4b5g). -/
def slideRC1Head (X Y Z W : B) :
    (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ (assocInv Z Y W ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ Y) ⊗ W) X ≅
      (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid W X)) ≫ (𝟙 Z ⊗ₘ assocInv Y X W) ≫ (𝟙 Z ⊗ₘ (braid Y X ⊗ₘ 𝟙 W)) ≫ assocInv Z (X ⊗ Y) W ≫ (assocInv Z X Y ⊗ₘ 𝟙 W) ≫ ((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ (assoc X Z Y ⊗ₘ 𝟙 W) ≫ assoc X (Z ⊗ Y) W :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X)) (whiskerRightIso ((assocUnit Z (Y ⊗ W) X)) ((assocInv Z Y W ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ Y) ⊗ W) X)) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X) (whiskerRightIso ((whiskerLeftEquivCounit Z ((assocUnit Y W X).symm)).symm) (assocInv Z (Y ⊗ W) X ≫ (assocInv Z Y W ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ Y) ⊗ W) X)) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ assocInv Y W X) ≫ assocInv Z (Y ⊗ W) X ≫ (assocInv Z Y W ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ Y) ⊗ W) X) ((assocCounit X (Z ⊗ Y) W).symm) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ assocInv Y W X) ≫ assocInv Z (Y ⊗ W) X ≫ (assocInv Z Y W ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ Y) ⊗ W) X ≫ assocInv X (Z ⊗ Y) W) (whiskerRightIso (whiskerRightEquivUnit ((assocCounit X Z Y).symm) W) (assoc X (Z ⊗ Y) W)) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X)) (whiskerRightIso ((pentRev Z Y W X)) (braid ((Z ⊗ Y) ⊗ W) X ≫ assocInv X (Z ⊗ Y) W ≫ (assocInv X Z Y ⊗ₘ 𝟙 W) ≫ (assoc X Z Y ⊗ₘ 𝟙 W) ≫ assoc X (Z ⊗ Y) W)) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ assocInv Z Y (W ⊗ X)) (whiskerRightIso ((hexS (Z ⊗ Y) W X)) ((assocInv X Z Y ⊗ₘ 𝟙 W) ≫ (assoc X Z Y ⊗ₘ 𝟙 W) ≫ assoc X (Z ⊗ Y) W)) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ assocInv Z Y (W ⊗ X)) (whiskerRightIso ((tensorIdLeft Z Y (braid W X)).symm) (assocInv (Z ⊗ Y) X W ≫ (braid (Z ⊗ Y) X ⊗ₘ 𝟙 W) ≫ (assocInv X Z Y ⊗ₘ 𝟙 W) ≫ (assoc X Z Y ⊗ₘ 𝟙 W) ≫ assoc X (Z ⊗ Y) W)) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X)) (whiskerRightIso ((assocInvNat (𝟙 Z) (𝟙 Y) (braid W X)).symm) (assocInv (Z ⊗ Y) X W ≫ (braid (Z ⊗ Y) X ⊗ₘ 𝟙 W) ≫ (assocInv X Z Y ⊗ₘ 𝟙 W) ≫ (assoc X Z Y ⊗ₘ 𝟙 W) ≫ assoc X (Z ⊗ Y) W)) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid W X))) (whiskerRightIso ((pentRev Z Y X W).symm) ((braid (Z ⊗ Y) X ⊗ₘ 𝟙 W) ≫ (assocInv X Z Y ⊗ₘ 𝟙 W) ≫ (assoc X Z Y ⊗ₘ 𝟙 W) ≫ assoc X (Z ⊗ Y) W)) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid W X)) ≫ (𝟙 Z ⊗ₘ assocInv Y X W) ≫ assocInv Z (Y ⊗ X) W) (whiskerRightIso ((tensorRightIso₃₃ (hexS Z Y X) W)) ((assoc X Z Y ⊗ₘ 𝟙 W) ≫ assoc X (Z ⊗ Y) W)) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid W X)) ≫ (𝟙 Z ⊗ₘ assocInv Y X W)) (whiskerRightIso ((assocInvNat (𝟙 Z) (braid Y X) (𝟙 W)).symm) ((assocInv Z X Y ⊗ₘ 𝟙 W) ≫ ((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ (assoc X Z Y ⊗ₘ 𝟙 W) ≫ assoc X (Z ⊗ Y) W)) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `slideC1Tail` (lower module Region6f4b5g). -/
def slideRC1Tail (X Y Z W : B) :
    (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid W X)) ≫ (𝟙 Z ⊗ₘ assocInv Y X W) ≫ (𝟙 Z ⊗ₘ (braid Y X ⊗ₘ 𝟙 W)) ≫ assocInv Z (X ⊗ Y) W ≫ (assocInv Z X Y ⊗ₘ 𝟙 W) ≫ ((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ (assoc X Z Y ⊗ₘ 𝟙 W) ≫ assoc X (Z ⊗ Y) W ≅
      (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ braid (Z ⊗ (Y ⊗ W)) X ≫ (𝟙 X ⊗ₘ assocInv Z Y W) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X)) (whiskerRightIso ((tensorLeftIso₃₃ Z (hexS Y W X)).symm) (assocInv Z (X ⊗ Y) W ≫ (assocInv Z X Y ⊗ₘ 𝟙 W) ≫ ((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ (assoc X Z Y ⊗ₘ 𝟙 W) ≫ assoc X (Z ⊗ Y) W)) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ assocInv Y W X) ≫ (𝟙 Z ⊗ₘ braid (Y ⊗ W) X)) (whiskerRightIso ((pentRev Z X Y W)) (((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ (assoc X Z Y ⊗ₘ 𝟙 W) ≫ assoc X (Z ⊗ Y) W)) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ assocInv Y W X) ≫ (𝟙 Z ⊗ₘ braid (Y ⊗ W) X) ≫ assocInv Z X (Y ⊗ W)) (whiskerRightIso ((assocInvNat (braid Z X) (𝟙 Y) (𝟙 W)).symm) ((assoc X Z Y ⊗ₘ 𝟙 W) ≫ assoc X (Z ⊗ Y) W)) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ assocInv Y W X) ≫ (𝟙 Z ⊗ₘ braid (Y ⊗ W) X) ≫ assocInv Z X (Y ⊗ W)) (whiskerRightIso ((tensorIdRight (braid Z X) Y W)) (assocInv (X ⊗ Z) Y W ≫ (assoc X Z Y ⊗ₘ 𝟙 W) ≫ assoc X (Z ⊗ Y) W)) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ assocInv Y W X)) (whiskerRightIso ((hexS Z (Y ⊗ W) X).symm) (assocInv (X ⊗ Z) Y W ≫ (assoc X Z Y ⊗ₘ 𝟙 W) ≫ assoc X (Z ⊗ Y) W)) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ assocInv Y W X) ≫ assocInv Z (Y ⊗ W) X ≫ braid (Z ⊗ (Y ⊗ W)) X) (whiskerRightIso ((pentRev X Z Y W).symm) ((assoc X Z Y ⊗ₘ 𝟙 W) ≫ assoc X (Z ⊗ Y) W)) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ assocInv Y W X) ≫ assocInv Z (Y ⊗ W) X ≫ braid (Z ⊗ (Y ⊗ W)) X ≫ (𝟙 X ⊗ₘ assocInv Z Y W) ≫ assocInv X (Z ⊗ Y) W) (whiskerRightIso ((whiskerRightEquivUnit ((assocCounit X Z Y).symm) W).symm) (assoc X (Z ⊗ Y) W)) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ assocInv Y W X) ≫ assocInv Z (Y ⊗ W) X ≫ braid (Z ⊗ (Y ⊗ W)) X ≫ (𝟙 X ⊗ₘ assocInv Z Y W)) ((assocCounit X (Z ⊗ Y) W)) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X) (whiskerRightIso ((whiskerLeftEquivCounit Z ((assocUnit Y W X).symm))) (assocInv Z (Y ⊗ W) X ≫ braid (Z ⊗ (Y ⊗ W)) X ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X)) (whiskerRightIso (((assocUnit Z (Y ⊗ W) X)).symm) (braid (Z ⊗ (Y ⊗ W)) X ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `slideC4Head` (lower module Region6f4b5g). -/
def slideRC4Head (X Y Z W : B) :
    (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid W Y) ⊗ₘ 𝟙 X) ≫ braid (Z ⊗ (Y ⊗ W)) X ≫ (𝟙 X ⊗ₘ assocInv Z Y W) ≅
      (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ (braid W Y ⊗ₘ 𝟙 X)) ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid W X)) ≫ (𝟙 Z ⊗ₘ assocInv Y X W) ≫ (𝟙 Z ⊗ₘ (braid Y X ⊗ₘ 𝟙 W)) ≫ (𝟙 Z ⊗ₘ assoc X Y W) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X)) (whiskerRightIso ((assocUnit Z (W ⊗ Y) X)) (((𝟙 Z ⊗ₘ braid W Y) ⊗ₘ 𝟙 X) ≫ braid (Z ⊗ (Y ⊗ W)) X ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ assocInv Z (W ⊗ Y) X ≫ ((𝟙 Z ⊗ₘ braid W Y) ⊗ₘ 𝟙 X) ≫ braid (Z ⊗ (Y ⊗ W)) X) (whiskerRightIso ((assocCounit X Z (Y ⊗ W)).symm) ((𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X) (whiskerRightIso ((assocInvNat (𝟙 Z) (braid W Y) (𝟙 X)).symm) (braid (Z ⊗ (Y ⊗ W)) X ≫ assocInv X Z (Y ⊗ W) ≫ assoc X Z (Y ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ (braid W Y ⊗ₘ 𝟙 X))) (whiskerRightIso (hexS Z (Y ⊗ W) X) (assoc X Z (Y ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ (braid W Y ⊗ₘ 𝟙 X)) ≫ (𝟙 Z ⊗ₘ braid (Y ⊗ W) X)) (whiskerRightIso (whiskerLeftEquivUnit Z ((assocCounit X Y W).symm)) (assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ (braid W Y ⊗ₘ 𝟙 X))) (whiskerRightIso ((whiskerLeftEquivCounit Z ((assocUnit Y W X).symm)).symm) ((𝟙 Z ⊗ₘ braid (Y ⊗ W) X) ≫ (𝟙 Z ⊗ₘ assocInv X Y W) ≫ (𝟙 Z ⊗ₘ assoc X Y W) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ (braid W Y ⊗ₘ 𝟙 X)) ≫ (𝟙 Z ⊗ₘ assoc Y W X)) (whiskerRightIso (tensorLeftIso₃₃ Z (hexS Y W X)) ((𝟙 Z ⊗ₘ assoc X Y W) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `slideC4Yb` (lower module Region6f4b5g). -/
def slideRC4Yb (X Y Z W : B) :
    (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ (braid W Y ⊗ₘ 𝟙 X)) ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid W X)) ≫ (𝟙 Z ⊗ₘ assocInv Y X W) ≫ (𝟙 Z ⊗ₘ (braid Y X ⊗ₘ 𝟙 W)) ≫ (𝟙 Z ⊗ₘ assoc X Y W) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) ≅
      (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ (𝟙 Z ⊗ₘ (braid W X ⊗ₘ 𝟙 Y)) ≫ (𝟙 Z ⊗ₘ assoc X W Y) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X) (whiskerRightIso (tensorLeftIso₆₆ Z (breenFramedIsoMirrorR W Y X).symm) (assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `slideC4Tail` (lower module Region6f4b5g). -/
def slideRC4Tail (X Y Z W : B) :
    (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ (𝟙 Z ⊗ₘ (braid W X ⊗ₘ 𝟙 Y)) ≫ (𝟙 Z ⊗ₘ assoc X W Y) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) ≅
      (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) (whiskerRightIso ((tensorLeftIso₃₃ Z (hexS W Y X)).symm) ((𝟙 Z ⊗ₘ assoc X W Y) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X) (whiskerRightIso ((whiskerLeftEquivCounit Z ((assocUnit W Y X).symm))) ((𝟙 Z ⊗ₘ braid (W ⊗ Y) X) ≫ (𝟙 Z ⊗ₘ assocInv X W Y) ≫ (𝟙 Z ⊗ₘ assoc X W Y) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X)) (whiskerRightIso ((whiskerLeftEquivUnit Z ((assocCounit X W Y).symm)).symm) ((𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid W Y)) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X)) (whiskerRightIso (assocInvNat (𝟙 Z) (𝟙 X) (braid W Y)) ((braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ braid (W ⊗ Y) X) ≫ assocInv Z X (W ⊗ Y)) (whiskerRightIso (whiskerNatRight (braidNat (𝟙 Z) (𝟙 X)) (braid W Y)) (assoc X Z (Y ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X) (whiskerRightIso ((hexS Z (W ⊗ Y) X).symm) (((𝟙 X ⊗ₘ 𝟙 Z) ⊗ₘ braid W Y) ≫ assoc X Z (Y ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X) (whiskerRightIso ((assocInvNat (𝟙 X) (𝟙 Z) (braid W Y)).symm) (assoc X Z (Y ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ assocInv Z (W ⊗ Y) X ≫ braid (Z ⊗ (W ⊗ Y)) X ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y))) (whiskerRightIso ((assocCounit X Z (Y ⊗ W))) ((𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X)) (whiskerRightIso (((assocUnit Z (W ⊗ Y) X)).symm) (braid (Z ⊗ (W ⊗ Y)) X ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `slideFlatC1_split` (lower module Region6f4b5g). -/
theorem slideRFlatC1_split (X Y Z W : B) :
    slideRFlatC1 X Y Z W = (Iso.refl _ ≪⊗≫ slideRC1Head X Y Z W ≪⊗≫
      slideRC1Tail X Y Z W ≪⊗≫ Iso.refl _ : ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X)) ≫ ((assocInv Z Y W ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ Y) ⊗ W) X) ≅
      ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X)) ≫ (braid (Z ⊗ (Y ⊗ W)) X ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) := by
  unfold slideRFlatC1 slideRAssocInvBlocks slideRC1Head slideRC1Tail
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  bicategory

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `slideFlatC4_split` (lower module Region6f4b5g). -/
theorem slideRFlatC4_split (X Y Z W : B) :
    slideRFlatC4 X Y Z W = (Iso.refl _ ≪⊗≫ slideRC4Head X Y Z W ≪⊗≫
      slideRC4Yb X Y Z W ≪⊗≫ slideRC4Tail X Y Z W ≪⊗≫
      Iso.refl _ : ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X)) ≫ ((((𝟙 Z ⊗ₘ braid W Y) ⊗ₘ 𝟙 X) ≫ braid (Z ⊗ (Y ⊗ W)) X) ≫ ((𝟙 X ⊗ₘ assocInv Z Y W))) ≅
      ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X)) ≫ ((braid (Z ⊗ (W ⊗ Y)) X ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y))) ≫ ((𝟙 X ⊗ₘ assocInv Z Y W)))) := by
  simp only [slideRFlatC4]
  rw [whiskerNatLeft_braidNatFstViaBreenR_eq]
  unfold slideRC4Head slideRC4Yb slideRC4Tail hexSVar₁TensorLeft varSrcLast varSrcFirst
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  bicategory

/-- The letterwise mirror of `slideBnd14` (lower module Region6f4b5g). -/
def slideRBnd14 (X Y Z W : B) :
    (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid W X)) ≫ (𝟙 Z ⊗ₘ assocInv Y X W) ≫ (𝟙 Z ⊗ₘ (braid Y X ⊗ₘ 𝟙 W)) ≫ assocInv Z (X ⊗ Y) W ≫ (assocInv Z X Y ⊗ₘ 𝟙 W) ≫ ((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ (assoc X Z Y ⊗ₘ 𝟙 W) ≫ assoc X (Z ⊗ Y) W ≅
      (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ (braid W Y ⊗ₘ 𝟙 X)) ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid W X)) ≫ (𝟙 Z ⊗ₘ assocInv Y X W) ≫ (𝟙 Z ⊗ₘ (braid Y X ⊗ₘ 𝟙 W)) ≫ (𝟙 Z ⊗ₘ assoc X Y W) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) :=
  Iso.refl _ ≪⊗≫ slideRC1Tail X Y Z W ≪⊗≫ whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X)) (whiskerRightIso ((tensorRightComp ((braid W Z ⊗ₘ 𝟙 Y)) (assoc Z W Y ≫ (𝟙 Z ⊗ₘ braid W Y)) X).symm) (braid (Z ⊗ (Y ⊗ W)) X ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) (whiskerRightIso ((tensorRightComp (assoc Z W Y) ((𝟙 Z ⊗ₘ braid W Y)) X).symm) (braid (Z ⊗ (Y ⊗ W)) X ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    slideRC4Head X Y Z W ≪⊗≫ Iso.refl _

/-- The letterwise mirror of `slideBnd14NF` (lower module Region6f4b5g). -/
def slideRBnd14NF (X Y Z W : B) :
    (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid W X)) ≫ (𝟙 Z ⊗ₘ assocInv Y X W) ≫ (𝟙 Z ⊗ₘ (braid Y X ⊗ₘ 𝟙 W)) ≫ assocInv Z (X ⊗ Y) W ≫ (assocInv Z X Y ⊗ₘ 𝟙 W) ≫ ((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ (assoc X Z Y ⊗ₘ 𝟙 W) ≫ assoc X (Z ⊗ Y) W ≅
      (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ (braid W Y ⊗ₘ 𝟙 X)) ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid W X)) ≫ (𝟙 Z ⊗ₘ assocInv Y X W) ≫ (𝟙 Z ⊗ₘ (braid Y X ⊗ₘ 𝟙 W)) ≫ (𝟙 Z ⊗ₘ assoc X Y W) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid W X)) ≫ (𝟙 Z ⊗ₘ assocInv Y X W) ≫ (𝟙 Z ⊗ₘ (braid Y X ⊗ₘ 𝟙 W))) (whiskerRightIso (varSrcFirst (whiskerLeftEquivCounit Z ((assocUnit X Y W).symm)) (pentRev Z X Y W)) (((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ (assoc X Z Y ⊗ₘ 𝟙 W) ≫ assoc X (Z ⊗ Y) W)) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid W X)) ≫ (𝟙 Z ⊗ₘ assocInv Y X W) ≫ (𝟙 Z ⊗ₘ (braid Y X ⊗ₘ 𝟙 W)) ≫ (𝟙 Z ⊗ₘ assoc X Y W) ≫ assocInv Z X (Y ⊗ W)) (whiskerRightIso ((assocInvNat (braid Z X) (𝟙 Y) (𝟙 W)).symm) ((assoc X Z Y ⊗ₘ 𝟙 W) ≫ assoc X (Z ⊗ Y) W)) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid W X)) ≫ (𝟙 Z ⊗ₘ assocInv Y X W) ≫ (𝟙 Z ⊗ₘ (braid Y X ⊗ₘ 𝟙 W)) ≫ (𝟙 Z ⊗ₘ assoc X Y W) ≫ assocInv Z X (Y ⊗ W)) (whiskerRightIso ((tensorIdRight (braid Z X) Y W)) (assocInv (X ⊗ Z) Y W ≫ (assoc X Z Y ⊗ₘ 𝟙 W) ≫ assoc X (Z ⊗ Y) W)) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid W X)) ≫ (𝟙 Z ⊗ₘ assocInv Y X W) ≫ (𝟙 Z ⊗ₘ (braid Y X ⊗ₘ 𝟙 W)) ≫ (𝟙 Z ⊗ₘ assoc X Y W) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W))) (whiskerRightIso (varSrcFirst ((assocUnit X Z (Y ⊗ W)).symm) ((pentRev X Z Y W).symm)) ((assoc X Z Y ⊗ₘ 𝟙 W) ≫ assoc X (Z ⊗ Y) W)) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid W X)) ≫ (𝟙 Z ⊗ₘ assocInv Y X W) ≫ (𝟙 Z ⊗ₘ (braid Y X ⊗ₘ 𝟙 W)) ≫ (𝟙 Z ⊗ₘ assoc X Y W) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) ≫ assocInv X (Z ⊗ Y) W) (whiskerRightIso ((whiskerRightEquivUnit ((assocCounit X Z Y).symm) W).symm) (assoc X (Z ⊗ Y) W)) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid W X)) ≫ (𝟙 Z ⊗ₘ assocInv Y X W) ≫ (𝟙 Z ⊗ₘ (braid Y X ⊗ₘ 𝟙 W)) ≫ (𝟙 Z ⊗ₘ assoc X Y W) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Z Y W)) ((assocCounit X (Z ⊗ Y) W)) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X)) (whiskerRightIso ((tensorRightComp ((braid W Z ⊗ₘ 𝟙 Y)) (assoc Z W Y ≫ (𝟙 Z ⊗ₘ braid W Y)) X).symm) (assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid W X)) ≫ (𝟙 Z ⊗ₘ assocInv Y X W) ≫ (𝟙 Z ⊗ₘ (braid Y X ⊗ₘ 𝟙 W)) ≫ (𝟙 Z ⊗ₘ assoc X Y W) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) (whiskerRightIso ((tensorRightComp (assoc Z W Y) ((𝟙 Z ⊗ₘ braid W Y)) X).symm) (assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid W X)) ≫ (𝟙 Z ⊗ₘ assocInv Y X W) ≫ (𝟙 Z ⊗ₘ (braid Y X ⊗ₘ 𝟙 W)) ≫ (𝟙 Z ⊗ₘ assoc X Y W) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X)) (whiskerRightIso (assocNat (𝟙 Z) (braid W Y) (𝟙 X)) ((𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid W X)) ≫ (𝟙 Z ⊗ₘ assocInv Y X W) ≫ (𝟙 Z ⊗ₘ (braid Y X ⊗ₘ 𝟙 W)) ≫ (𝟙 Z ⊗ₘ assoc X Y W) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `slideBnd14_eq_NF` (lower module Region6f4b5g). -/
theorem slideRBnd14_eq_NF (X Y Z W : B) :
    slideRBnd14 X Y Z W = slideRBnd14NF X Y Z W := by
  unfold slideRBnd14 slideRBnd14NF slideRC1Tail slideRC4Head
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  calc _ = 𝟙 ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid W X)) ≫ (𝟙 Z ⊗ₘ assocInv Y X W) ≫ (𝟙 Z ⊗ₘ (braid Y X ⊗ₘ 𝟙 W)) ≫ assocInv Z (X ⊗ Y) W ≫ (assocInv Z X Y ⊗ₘ 𝟙 W) ≫ ((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ (assoc X Z Y ⊗ₘ 𝟙 W) ≫ assoc X (Z ⊗ Y) W) ⊗≫
        ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X)) ◁ ((tensorLeftIso₃₃ Z (hexS Y W X)).inv ▷ (assocInv Z (X ⊗ Y) W ≫ (assocInv Z X Y ⊗ₘ 𝟙 W) ≫ ((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ (assoc X Z Y ⊗ₘ 𝟙 W) ≫ assoc X (Z ⊗ Y) W)) ⊗≫
        ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ assocInv Y W X) ≫ (𝟙 Z ⊗ₘ braid (Y ⊗ W) X)) ◁ ((pentRev Z X Y W).hom ▷ (((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ (assoc X Z Y ⊗ₘ 𝟙 W) ≫ assoc X (Z ⊗ Y) W)) ⊗≫
        ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ assocInv Y W X) ≫ (𝟙 Z ⊗ₘ braid (Y ⊗ W) X) ≫ assocInv Z X (Y ⊗ W)) ◁ ((assocInvNat (braid Z X) (𝟙 Y) (𝟙 W)).inv ▷ ((assoc X Z Y ⊗ₘ 𝟙 W) ≫ assoc X (Z ⊗ Y) W)) ⊗≫
        ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ assocInv Y W X) ≫ (𝟙 Z ⊗ₘ braid (Y ⊗ W) X) ≫ assocInv Z X (Y ⊗ W)) ◁ ((tensorIdRight (braid Z X) Y W).hom ▷ (assocInv (X ⊗ Z) Y W ≫ (assoc X Z Y ⊗ₘ 𝟙 W) ≫ assoc X (Z ⊗ Y) W)) ⊗≫
        ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ assocInv Y W X)) ◁ ((hexS Z (Y ⊗ W) X).inv ▷ (assocInv (X ⊗ Z) Y W ≫ (assoc X Z Y ⊗ₘ 𝟙 W) ≫ assoc X (Z ⊗ Y) W)) ⊗≫
        ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ assocInv Y W X) ≫ assocInv Z (Y ⊗ W) X ≫ braid (Z ⊗ (Y ⊗ W)) X) ◁ ((pentRev X Z Y W).inv ▷ ((assoc X Z Y ⊗ₘ 𝟙 W) ≫ assoc X (Z ⊗ Y) W)) ⊗≫
        ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ assocInv Y W X) ≫ assocInv Z (Y ⊗ W) X ≫ braid (Z ⊗ (Y ⊗ W)) X ≫ (𝟙 X ⊗ₘ assocInv Z Y W) ≫ assocInv X (Z ⊗ Y) W) ◁ ((whiskerRightEquivUnit ((assocCounit X Z Y).symm) W).inv ▷ (assoc X (Z ⊗ Y) W)) ⊗≫
        ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ assocInv Y W X) ≫ assocInv Z (Y ⊗ W) X ≫ braid (Z ⊗ (Y ⊗ W)) X ≫ (𝟙 X ⊗ₘ assocInv Z Y W)) ◁ ((assocCounit X (Z ⊗ Y) W).hom) ⊗≫
        ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X) ◁ ((whiskerLeftEquivCounit Z ((assocUnit Y W X).symm)).hom ▷ (assocInv Z (Y ⊗ W) X ≫ braid (Z ⊗ (Y ⊗ W)) X ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ⊗≫
        ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X)) ◁ ((assocUnit Z (Y ⊗ W) X).inv ▷ (braid (Z ⊗ (Y ⊗ W)) X ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ⊗≫
        ((assocInv W Z Y ⊗ₘ 𝟙 X)) ◁ ((tensorRightComp ((braid W Z ⊗ₘ 𝟙 Y)) (assoc Z W Y ≫ (𝟙 Z ⊗ₘ braid W Y)) X).inv ▷ (braid (Z ⊗ (Y ⊗ W)) X ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ⊗≫
        ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ◁ ((tensorRightComp (assoc Z W Y) ((𝟙 Z ⊗ₘ braid W Y)) X).inv ▷ (braid (Z ⊗ (Y ⊗ W)) X ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ⊗≫
        ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X)) ◁ ((assocUnit Z (W ⊗ Y) X).hom ▷ (((𝟙 Z ⊗ₘ braid W Y) ⊗ₘ 𝟙 X) ≫ braid (Z ⊗ (Y ⊗ W)) X ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ⊗≫
        ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ assocInv Z (W ⊗ Y) X ≫ ((𝟙 Z ⊗ₘ braid W Y) ⊗ₘ 𝟙 X) ≫ braid (Z ⊗ (Y ⊗ W)) X) ◁ ((assocCounit X Z (Y ⊗ W)).inv ▷ ((𝟙 X ⊗ₘ assocInv Z Y W))) ⊗≫
        ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X) ◁ ((assocInvNat (𝟙 Z) (braid W Y) (𝟙 X)).inv ▷ (braid (Z ⊗ (Y ⊗ W)) X ≫ assocInv X Z (Y ⊗ W) ≫ assoc X Z (Y ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ⊗≫
        ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ (braid W Y ⊗ₘ 𝟙 X))) ◁ ((hexS Z (Y ⊗ W) X).hom ▷ (assoc X Z (Y ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ⊗≫
        ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ (braid W Y ⊗ₘ 𝟙 X)) ≫ (𝟙 Z ⊗ₘ braid (Y ⊗ W) X)) ◁ ((whiskerLeftEquivUnit Z ((assocCounit X Y W).symm)).hom ▷ (assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ⊗≫
        ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ (braid W Y ⊗ₘ 𝟙 X))) ◁ ((whiskerLeftEquivCounit Z ((assocUnit Y W X).symm)).inv ▷ ((𝟙 Z ⊗ₘ braid (Y ⊗ W) X) ≫ (𝟙 Z ⊗ₘ assocInv X Y W) ≫ (𝟙 Z ⊗ₘ assoc X Y W) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ⊗≫
        ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ (braid W Y ⊗ₘ 𝟙 X)) ≫ (𝟙 Z ⊗ₘ assoc Y W X)) ◁ ((tensorLeftIso₃₃ Z (hexS Y W X)).hom ▷ ((𝟙 Z ⊗ₘ assoc X Y W) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ⊗≫
        𝟙 ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ (braid W Y ⊗ₘ 𝟙 X)) ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid W X)) ≫ (𝟙 Z ⊗ₘ assocInv Y X W) ≫ (𝟙 Z ⊗ₘ (braid Y X ⊗ₘ 𝟙 W)) ≫ (𝟙 Z ⊗ₘ assoc X Y W) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Z Y W)) := by bicategory
    _ = 𝟙 ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid W X)) ≫ (𝟙 Z ⊗ₘ assocInv Y X W) ≫ (𝟙 Z ⊗ₘ (braid Y X ⊗ₘ 𝟙 W)) ≫ assocInv Z (X ⊗ Y) W ≫ (assocInv Z X Y ⊗ₘ 𝟙 W) ≫ ((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ (assoc X Z Y ⊗ₘ 𝟙 W) ≫ assoc X (Z ⊗ Y) W) ⊗≫
          ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid W X)) ≫ (𝟙 Z ⊗ₘ assocInv Y X W) ≫ (𝟙 Z ⊗ₘ (braid Y X ⊗ₘ 𝟙 W))) ◁ ((varSrcFirst (whiskerLeftEquivCounit Z ((assocUnit X Y W).symm)) (pentRev Z X Y W)).hom ▷ (((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ (assoc X Z Y ⊗ₘ 𝟙 W) ≫ assoc X (Z ⊗ Y) W)) ⊗≫
          ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid W X)) ≫ (𝟙 Z ⊗ₘ assocInv Y X W) ≫ (𝟙 Z ⊗ₘ (braid Y X ⊗ₘ 𝟙 W)) ≫ (𝟙 Z ⊗ₘ assoc X Y W) ≫ assocInv Z X (Y ⊗ W)) ◁ ((assocInvNat (braid Z X) (𝟙 Y) (𝟙 W)).inv ▷ ((assoc X Z Y ⊗ₘ 𝟙 W) ≫ assoc X (Z ⊗ Y) W)) ⊗≫
          ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid W X)) ≫ (𝟙 Z ⊗ₘ assocInv Y X W) ≫ (𝟙 Z ⊗ₘ (braid Y X ⊗ₘ 𝟙 W)) ≫ (𝟙 Z ⊗ₘ assoc X Y W) ≫ assocInv Z X (Y ⊗ W)) ◁ ((tensorIdRight (braid Z X) Y W).hom ▷ (assocInv (X ⊗ Z) Y W ≫ (assoc X Z Y ⊗ₘ 𝟙 W) ≫ assoc X (Z ⊗ Y) W)) ⊗≫
          ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid W X)) ≫ (𝟙 Z ⊗ₘ assocInv Y X W) ≫ (𝟙 Z ⊗ₘ (braid Y X ⊗ₘ 𝟙 W)) ≫ (𝟙 Z ⊗ₘ assoc X Y W) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W))) ◁ ((varSrcFirst ((assocUnit X Z (Y ⊗ W)).symm) ((pentRev X Z Y W).symm)).hom ▷ ((assoc X Z Y ⊗ₘ 𝟙 W) ≫ assoc X (Z ⊗ Y) W)) ⊗≫
          ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid W X)) ≫ (𝟙 Z ⊗ₘ assocInv Y X W) ≫ (𝟙 Z ⊗ₘ (braid Y X ⊗ₘ 𝟙 W)) ≫ (𝟙 Z ⊗ₘ assoc X Y W) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) ≫ assocInv X (Z ⊗ Y) W) ◁ ((whiskerRightEquivUnit ((assocCounit X Z Y).symm) W).inv ▷ (assoc X (Z ⊗ Y) W)) ⊗≫
          ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid W X)) ≫ (𝟙 Z ⊗ₘ assocInv Y X W) ≫ (𝟙 Z ⊗ₘ (braid Y X ⊗ₘ 𝟙 W)) ≫ (𝟙 Z ⊗ₘ assoc X Y W) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Z Y W)) ◁ ((assocCounit X (Z ⊗ Y) W).hom) ⊗≫
          ((assocInv W Z Y ⊗ₘ 𝟙 X)) ◁ ((tensorRightComp ((braid W Z ⊗ₘ 𝟙 Y)) (assoc Z W Y ≫ (𝟙 Z ⊗ₘ braid W Y)) X).inv ▷ (assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid W X)) ≫ (𝟙 Z ⊗ₘ assocInv Y X W) ≫ (𝟙 Z ⊗ₘ (braid Y X ⊗ₘ 𝟙 W)) ≫ (𝟙 Z ⊗ₘ assoc X Y W) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ⊗≫
          ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ◁ ((tensorRightComp (assoc Z W Y) ((𝟙 Z ⊗ₘ braid W Y)) X).inv ▷ (assoc Z (Y ⊗ W) X ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid W X)) ≫ (𝟙 Z ⊗ₘ assocInv Y X W) ≫ (𝟙 Z ⊗ₘ (braid Y X ⊗ₘ 𝟙 W)) ≫ (𝟙 Z ⊗ₘ assoc X Y W) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ⊗≫
          ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X)) ◁ ((assocNat (𝟙 Z) (braid W Y) (𝟙 X)).hom ▷ ((𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid W X)) ≫ (𝟙 Z ⊗ₘ assocInv Y X W) ≫ (𝟙 Z ⊗ₘ (braid Y X ⊗ₘ 𝟙 W)) ≫ (𝟙 Z ⊗ₘ assoc X Y W) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ⊗≫
          𝟙 ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ (braid W Y ⊗ₘ 𝟙 X)) ≫ (𝟙 Z ⊗ₘ assoc Y W X) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid W X)) ≫ (𝟙 Z ⊗ₘ assocInv Y X W) ≫ (𝟙 Z ⊗ₘ (braid Y X ⊗ₘ 𝟙 W)) ≫ (𝟙 Z ⊗ₘ assoc X Y W) ≫ assocInv Z X (Y ⊗ W) ≫ (braid Z X ⊗ₘ 𝟙 (Y ⊗ W)) ≫ assoc X Z (Y ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Z Y W)) := (bndR14a X Y Z W).trans ((bndR14b X Y Z W).trans ((bndR14c X Y Z W).trans ((bndR14d X Y Z W).trans ((bndR14e X Y Z W).trans (bndR14f X Y Z W)))))
    _ = _ := by bicategory

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `slideHexSMidFlat_regroup` (lower module Region6f4b5g). -/
theorem slideRHexRMidFlat_regroup (X Y Z W : B) :
    slideRHexRMidFlat X Y Z W = (Iso.refl _ ≪⊗≫ slideRC1Head X Y Z W ≪⊗≫
      slideRBnd14 X Y Z W ≪⊗≫ slideRC4Yb X Y Z W ≪⊗≫
      slideRC4Tail X Y Z W ≪⊗≫ slideRFlatC5 X Y Z W ≪⊗≫
      slideRFlatC6 X Y Z W ≪⊗≫ slideRFlatC7 X Y Z W ≪⊗≫
      Iso.refl _ : ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ (assocInv Z Y W ⊗ₘ 𝟙 X)) ≫ braid ((Z ⊗ Y) ⊗ W) X ≅
      braid (W ⊗ (Z ⊗ Y)) X ≫ ((𝟙 X ⊗ₘ assocInv W Z Y) ≫ ((𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y))) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) := by
  unfold slideRHexRMidFlat
  rw [slideRFlatC1_split, slideRFlatC4_split]
  unfold slideRBnd14
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  bicategory

end BraidedMonoidalBicategory
end Cattrace

