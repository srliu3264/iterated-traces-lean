import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4b6h
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickYangBaxterTransportR

/-!
# Region 6f₄b7g of the MIRROR mate identity: the boundary c5 | c6 of the slide block — its cells in the block's word

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02): the mirror of SU2's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4b7g` (md5 09859356; Stage 3 M-half (A), normal form of `Λ_Rᵐ`). The splits of the flat atoms at the boundary and the boundary cell with its normal form in the block's word (twins `slideRC…`, `slideRBnd…`).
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

/-- The letterwise mirror of `slideC6Head` (lower module Region6f4b7g). -/
def slideRC6Head (X Y Z W : B) :
    (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) ≅
      (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y) ≫ (assoc Z W X ⊗ₘ 𝟙 Y) ≫ ((𝟙 Z ⊗ₘ braid W X) ⊗ₘ 𝟙 Y) ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X)) (whiskerRightIso ((assocUnit (W ⊗ Z) Y X)) (((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X ≫ assocInv (W ⊗ Z) Y X ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X) (whiskerRightIso ((assocCounit X (Z ⊗ W) Y).symm) ((𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X) (whiskerRightIso ((assocInvNat (braid W Z) (𝟙 Y) (𝟙 X)).symm) (braid ((Z ⊗ W) ⊗ Y) X ≫ assocInv X (Z ⊗ W) Y ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X ≫ (braid W Z ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X))) (whiskerRightIso ((hexS (Z ⊗ W) Y X)) (assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X) (whiskerRightIso (whiskerNatLeft (braid W Z) (braidNat (𝟙 Y) (𝟙 X))) (assocInv (Z ⊗ W) X Y ≫ (braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X)) (whiskerRightIso (assocInvNat (braid W Z) (𝟙 X) (𝟙 Y)) ((braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y) ≫ (braid (Z ⊗ W) X ⊗ₘ 𝟙 Y)) (whiskerRightIso (whiskerRightEquivUnit ((assocCounit X Z W).symm) Y) (assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y)) (whiskerRightIso ((whiskerRightEquivCounit ((assocUnit Z W X).symm) Y).symm) ((braid (Z ⊗ W) X ⊗ₘ 𝟙 Y) ≫ (assocInv X Z W ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y) ≫ (assoc Z W X ⊗ₘ 𝟙 Y)) (whiskerRightIso ((tensorRightIso₃₃ (hexS Z W X) Y)) ((assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `slideC6Yb` (lower module Region6f4b7g). -/
def slideRC6Yb (X Y Z W : B) :
    (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y) ≫ (assoc Z W X ⊗ₘ 𝟙 Y) ≫ ((𝟙 Z ⊗ₘ braid W X) ⊗ₘ 𝟙 Y) ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) ≅
      (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ (assoc W Z X ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid Z X) ⊗ₘ 𝟙 Y) ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ ((𝟙 X ⊗ₘ braid W Z) ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y) (whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirrorR W Z X).symm Y) (assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `slideC6Tail` (lower module Region6f4b7g). -/
def slideRC6Tail (X Y Z W : B) :
    (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ (assoc W Z X ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid Z X) ⊗ₘ 𝟙 Y) ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ ((𝟙 X ⊗ₘ braid W Z) ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) ≅
      (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ (assoc W Z X ⊗ₘ 𝟙 Y)) (whiskerRightIso ((tensorRightIso₃₃ (hexS W Z X) Y).symm) ((assoc X W Z ⊗ₘ 𝟙 Y) ≫ ((𝟙 X ⊗ₘ braid W Z) ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y) (whiskerRightIso (whiskerRightEquivCounit ((assocUnit W Z X).symm) Y) ((braid (W ⊗ Z) X ⊗ₘ 𝟙 Y) ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ ((𝟙 X ⊗ₘ braid W Z) ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ (braid (W ⊗ Z) X ⊗ₘ 𝟙 Y)) (whiskerRightIso ((whiskerRightEquivUnit ((assocCounit X W Z).symm) Y).symm) (((𝟙 X ⊗ₘ braid W Z) ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X) (whiskerRightIso ((hexS (W ⊗ Z) Y X).symm) (((𝟙 X ⊗ₘ braid W Z) ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X ≫ assocInv (W ⊗ Z) Y X ≫ braid ((W ⊗ Z) ⊗ Y) X) (whiskerRightIso ((assocInvNat (𝟙 X) (braid W Z) (𝟙 Y)).symm) (assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X ≫ assocInv (W ⊗ Z) Y X ≫ braid ((W ⊗ Z) ⊗ Y) X ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y))) (whiskerRightIso ((assocCounit X (Z ⊗ W) Y)) ((𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X)) (whiskerRightIso (((assocUnit (W ⊗ Z) Y X)).symm) (braid ((W ⊗ Z) ⊗ Y) X ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `slideFlatC6_split` (lower module Region6f4b7g). -/
theorem slideRFlatC6_split (X Y Z W : B) :
    slideRFlatC6 X Y Z W = (Iso.refl _ ≪⊗≫ slideRC6Head X Y Z W ≪⊗≫
      slideRC6Yb X Y Z W ≪⊗≫ slideRC6Tail X Y Z W ≪⊗≫
      Iso.refl _ : ((assocInv W Z Y ⊗ₘ 𝟙 X)) ≫ ((((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ W) ⊗ Y) X) ≫ ((𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≅
      ((assocInv W Z Y ⊗ₘ 𝟙 X)) ≫ ((braid ((W ⊗ Z) ⊗ Y) X ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y))) ≫ ((𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W)))) := by
  simp only [slideRFlatC6]
  rw [whiskerNatRight_braidNatFstViaBreenR_eq]
  unfold slideRC6Head slideRC6Yb slideRC6Tail hexSVar₁TensorRight varSrcLast varSrcFirst
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  bicategory

/-- The letterwise mirror of `slideBnd56` (lower module Region6f4b7g). -/
def slideRBnd56 (X Y Z W : B) :
    (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ (𝟙 Z ⊗ₘ (braid W X ⊗ₘ 𝟙 Y)) ≫ assocInv Z (X ⊗ W) Y ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) ≅
      (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y) ≫ (assoc Z W X ⊗ₘ 𝟙 Y) ≫ ((𝟙 Z ⊗ₘ braid W X) ⊗ₘ 𝟙 Y) ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) :=
  Iso.refl _ ≪⊗≫ slideRC5Tail X Y Z W ≪⊗≫ slideRC6Head X Y Z W ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `slideBnd56NF` (lower module Region6f4b7g). -/
def slideRBnd56NF (X Y Z W : B) :
    (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y) ≫ (𝟙 Z ⊗ₘ (braid W X ⊗ₘ 𝟙 Y)) ≫ assocInv Z (X ⊗ W) Y ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) ≅
      (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ ((braid W Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y) ≫ (assoc Z W X ⊗ₘ 𝟙 Y) ≫ ((𝟙 Z ⊗ₘ braid W X) ⊗ₘ 𝟙 Y) ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X)) ≫ (𝟙 Z ⊗ₘ assocInv W X Y)) (whiskerRightIso (assocInvNat (𝟙 Z) (braid W X) (𝟙 Y)) ((assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid Y X))) (whiskerRightIso (varSrcLast (whiskerRightEquivUnit ((assocCounit Z W X).symm) Y) ((α_ (𝟙 Z ⊗ₘ assocInv W X Y) (assocInv Z (W ⊗ X) Y) (assocInv Z W X ⊗ₘ 𝟙 Y)) ≪≫ pentRev Z W X Y)) (((𝟙 Z ⊗ₘ braid W X) ⊗ₘ 𝟙 Y) ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) (whiskerRightIso (assocInvNat (𝟙 Z) (𝟙 W) (braid Y X)) (assocInv (Z ⊗ W) X Y ≫ (assoc Z W X ⊗ₘ 𝟙 Y) ≫ ((𝟙 Z ⊗ₘ braid W X) ⊗ₘ 𝟙 Y) ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ assocInv Z W (Y ⊗ X)) (whiskerRightIso (tensorIdLeft Z W (braid Y X)) (assocInv (Z ⊗ W) X Y ≫ (assoc Z W X ⊗ₘ 𝟙 Y) ≫ ((𝟙 Z ⊗ₘ braid W X) ⊗ₘ 𝟙 Y) ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X ≫ (𝟙 Z ⊗ₘ assoc W Y X)) (whiskerRightIso (varSrcLast ((assocCounit (Z ⊗ W) Y X).symm) ((pentRev Z W Y X).symm)) ((𝟙 (Z ⊗ W) ⊗ₘ braid Y X) ≫ assocInv (Z ⊗ W) X Y ≫ (assoc Z W X ⊗ₘ 𝟙 Y) ≫ ((𝟙 Z ⊗ₘ braid W X) ⊗ₘ 𝟙 Y) ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X) ≫ assoc Z (W ⊗ Y) X) (whiskerRightIso ((whiskerLeftEquivCounit Z ((assocUnit W Y X).symm))) (assocInv Z (W ⊗ Y) X ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ assoc (Z ⊗ W) Y X ≫ (𝟙 (Z ⊗ W) ⊗ₘ braid Y X) ≫ assocInv (Z ⊗ W) X Y ≫ (assoc Z W X ⊗ₘ 𝟙 Y) ≫ ((𝟙 Z ⊗ₘ braid W X) ⊗ₘ 𝟙 Y) ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc Z W Y ⊗ₘ 𝟙 X)) (whiskerRightIso (((assocUnit Z (W ⊗ Y) X)).symm) ((assocInv Z W Y ⊗ₘ 𝟙 X) ≫ assoc (Z ⊗ W) Y X ≫ (𝟙 (Z ⊗ W) ⊗ₘ braid Y X) ≫ assocInv (Z ⊗ W) X Y ≫ (assoc Z W X ⊗ₘ 𝟙 Y) ≫ ((𝟙 Z ⊗ₘ braid W X) ⊗ₘ 𝟙 Y) ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ ((braid W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) (whiskerRightIso (whiskerRightEquivCounit ((assocUnit Z W Y).symm) X) (assoc (Z ⊗ W) Y X ≫ (𝟙 (Z ⊗ W) ⊗ₘ braid Y X) ≫ assocInv (Z ⊗ W) X Y ≫ (assoc Z W X ⊗ₘ 𝟙 Y) ≫ ((𝟙 Z ⊗ₘ braid W X) ⊗ₘ 𝟙 Y) ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X)) (whiskerRightIso (assocNat (braid W Z) (𝟙 Y) (𝟙 X)) ((𝟙 (Z ⊗ W) ⊗ₘ braid Y X) ≫ assocInv (Z ⊗ W) X Y ≫ (assoc Z W X ⊗ₘ 𝟙 Y) ≫ ((𝟙 Z ⊗ₘ braid W X) ⊗ₘ 𝟙 Y) ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X) (whiskerRightIso (whiskerNatLeft (braid W Z) (braidNat (𝟙 Y) (𝟙 X))) (assocInv (Z ⊗ W) X Y ≫ (assoc Z W X ⊗ₘ 𝟙 Y) ≫ ((𝟙 Z ⊗ₘ braid W X) ⊗ₘ 𝟙 Y) ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X)) (whiskerRightIso (assocInvNat (braid W Z) (𝟙 X) (𝟙 Y)) ((assoc Z W X ⊗ₘ 𝟙 Y) ≫ ((𝟙 Z ⊗ₘ braid W X) ⊗ₘ 𝟙 Y) ≫ (assocInv Z X W ⊗ₘ 𝟙 Y) ≫ ((braid Z X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace

