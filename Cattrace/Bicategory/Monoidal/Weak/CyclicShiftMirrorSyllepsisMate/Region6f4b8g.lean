import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4b7h
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickYangBaxterTransportR

/-!
# Region 6f₄b8g of the MIRROR mate identity: the boundary c6 | c7 of the slide block — its cells in the block's word

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02): the mirror of SU2's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4b8g` (md5 6adb2b74; Stage 3 M-half (A), normal form of `Λ_Rᵐ`). The splits of the flat atoms at the boundary and the boundary cell with its normal form in the block's word (twins `slideRC…`, `slideRBnd…`).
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

/-- The letterwise mirror of `slideC7Head` (lower module Region6f4b8g). -/
def slideRC7Head (X Y Z W : B) :
    (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) ≅
      assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ≫ (𝟙 W ⊗ₘ assocInv Z X Y) ≫ (𝟙 W ⊗ₘ (braid Z X ⊗ₘ 𝟙 Y)) ≫ assocInv W (X ⊗ Z) Y ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso ((assocUnit W (Z ⊗ Y) X)) ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W)) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X) (whiskerRightIso ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).symm) (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) (whiskerRightIso ((assocCounit X (W ⊗ Z) Y).symm) ((𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X ≫ assocInv X (W ⊗ Z) Y) (whiskerRightIso (whiskerRightEquivUnit ((assocCounit X W Z).symm) Y) (assoc X (W ⊗ Z) Y ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X)) (whiskerRightIso ((pentRev W Z Y X)) (braid ((W ⊗ Z) ⊗ Y) X ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ assocInv W Z (Y ⊗ X)) (whiskerRightIso ((hexS (W ⊗ Z) Y X)) ((assocInv X W Z ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ assocInv W Z (Y ⊗ X)) (whiskerRightIso ((tensorIdLeft W Z (braid Y X)).symm) (assocInv (W ⊗ Z) X Y ≫ (braid (W ⊗ Z) X ⊗ₘ 𝟙 Y) ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X)) (whiskerRightIso ((assocInvNat (𝟙 W) (𝟙 Z) (braid Y X)).symm) (assocInv (W ⊗ Z) X Y ≫ (braid (W ⊗ Z) X ⊗ₘ 𝟙 Y) ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X))) (whiskerRightIso ((pentRev W Z X Y).symm) ((braid (W ⊗ Z) X ⊗ₘ 𝟙 Y) ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ≫ (𝟙 W ⊗ₘ assocInv Z X Y) ≫ assocInv W (Z ⊗ X) Y) (whiskerRightIso ((tensorRightIso₃₃ (hexS W Z X) Y)) ((assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ≫ (𝟙 W ⊗ₘ assocInv Z X Y)) (whiskerRightIso ((assocInvNat (𝟙 W) (braid Z X) (𝟙 Y)).symm) ((assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `slideC7Tail` (lower module Region6f4b8g). -/
def slideRC7Tail (X Y Z W : B) :
    assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ≫ (𝟙 W ⊗ₘ assocInv Z X Y) ≫ (𝟙 W ⊗ₘ (braid Z X ⊗ₘ 𝟙 Y)) ≫ assocInv W (X ⊗ Z) Y ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) ≅
      braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X)) (whiskerRightIso ((tensorLeftIso₃₃ W (hexS Z Y X)).symm) (assocInv W (X ⊗ Z) Y ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ (𝟙 W ⊗ₘ braid (Z ⊗ Y) X)) (whiskerRightIso ((pentRev W X Z Y)) (((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ (𝟙 W ⊗ₘ braid (Z ⊗ Y) X) ≫ assocInv W X (Z ⊗ Y)) (whiskerRightIso ((assocInvNat (braid W X) (𝟙 Z) (𝟙 Y)).symm) ((assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ (𝟙 W ⊗ₘ braid (Z ⊗ Y) X) ≫ assocInv W X (Z ⊗ Y)) (whiskerRightIso ((tensorIdRight (braid W X) Z Y)) (assocInv (X ⊗ W) Z Y ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X)) (whiskerRightIso ((hexS W (Z ⊗ Y) X).symm) (assocInv (X ⊗ W) Z Y ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X) (whiskerRightIso ((pentRev X W Z Y).symm) ((assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≫ assocInv X (W ⊗ Z) Y) (whiskerRightIso ((whiskerRightEquivUnit ((assocCounit X W Z).symm) Y).symm) (assoc X (W ⊗ Z) Y ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) (whiskerRightIso ((assocCounit X (W ⊗ Z) Y)) ((𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X) (whiskerRightIso ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm))) (assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerRightIso (((assocUnit W (Z ⊗ Y) X)).symm) (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `slideFlatC7_split` (lower module Region6f4b8g). -/
theorem slideRFlatC7_split (X Y Z W : B) :
    slideRFlatC7 X Y Z W = (Iso.refl _ ≪⊗≫ slideRC7Head X Y Z W ≪⊗≫
      slideRC7Tail X Y Z W ≪⊗≫ Iso.refl _ : (((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ≫ ((𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≅
      ((braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ≫ ((𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W)))) := by
  unfold slideRFlatC7 slideRAssocInvBlocks slideRC7Head slideRC7Tail
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  bicategory

/-- The letterwise mirror of `slideBnd67` (lower module Region6f4b8g). -/
def slideRBnd67 (X Y Z W : B) :
    (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ (assoc W Z X ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid Z X) ⊗ₘ 𝟙 Y) ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ ((𝟙 X ⊗ₘ braid W Z) ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) ≅
      assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ≫ (𝟙 W ⊗ₘ assocInv Z X Y) ≫ (𝟙 W ⊗ₘ (braid Z X ⊗ₘ 𝟙 Y)) ≫ assocInv W (X ⊗ Z) Y ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) :=
  Iso.refl _ ≪⊗≫ slideRC6Tail X Y Z W ≪⊗≫ slideRC7Head X Y Z W ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `slideBnd67NF` (lower module Region6f4b8g). -/
def slideRBnd67NF (X Y Z W : B) :
    (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ (assoc W Z X ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid Z X) ⊗ₘ 𝟙 Y) ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ ((𝟙 X ⊗ₘ braid W Z) ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) ≅
      assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ≫ (𝟙 W ⊗ₘ assocInv Z X Y) ≫ (𝟙 W ⊗ₘ (braid Z X ⊗ₘ 𝟙 Y)) ≫ assocInv W (X ⊗ Z) Y ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso ((assocUnit W (Z ⊗ Y) X)) ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ (assoc W Z X ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid Z X) ⊗ₘ 𝟙 Y) ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ ((𝟙 X ⊗ₘ braid W Z) ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W)) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X) (whiskerRightIso ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).symm) (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ (assoc W Z X ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid Z X) ⊗ₘ 𝟙 Y) ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ ((𝟙 X ⊗ₘ braid W Z) ⊗ₘ 𝟙 Y) ≫ assoc X (Z ⊗ W) Y ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ (assoc W Z X ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid Z X) ⊗ₘ 𝟙 Y) ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y)) (whiskerRightIso (assocNat (𝟙 X) (braid W Z) (𝟙 Y)) ((𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X)) (whiskerRightIso ((varSrcLast ((assocCounit (W ⊗ Z) Y X).symm) ((pentRev W Z Y X).symm)).symm) ((𝟙 (W ⊗ Z) ⊗ₘ braid Y X) ≫ assocInv (W ⊗ Z) X Y ≫ (assoc W Z X ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid Z X) ⊗ₘ 𝟙 Y) ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ assocInv W Z (Y ⊗ X)) (whiskerRightIso ((tensorIdLeft W Z (braid Y X)).symm) (assocInv (W ⊗ Z) X Y ≫ (assoc W Z X ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid Z X) ⊗ₘ 𝟙 Y) ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X)) (whiskerRightIso ((assocInvNat (𝟙 W) (𝟙 Z) (braid Y X)).symm) (assocInv (W ⊗ Z) X Y ≫ (assoc W Z X ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid Z X) ⊗ₘ 𝟙 Y) ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X))) (whiskerRightIso ((varSrcLast (whiskerRightEquivUnit ((assocCounit W Z X).symm) Y) ((α_ (𝟙 W ⊗ₘ assocInv Z X Y) (assocInv W (Z ⊗ X) Y) (assocInv W Z X ⊗ₘ 𝟙 Y)) ≪≫ pentRev W Z X Y)).symm) (((𝟙 W ⊗ₘ braid Z X) ⊗ₘ 𝟙 Y) ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ≫ (𝟙 W ⊗ₘ assocInv Z X Y)) (whiskerRightIso ((assocInvNat (𝟙 W) (braid Z X) (𝟙 Y)).symm) ((assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace

