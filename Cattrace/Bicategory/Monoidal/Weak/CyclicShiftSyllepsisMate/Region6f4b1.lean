import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideAssoc
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideAssocInv

/-!
# Region 6f₄b₁: BRK-A as an isomorphism, and the slide across an associator in its blocks normal form

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand SU2, 2026-11-18; Stage 3 M-half (A), CS's `P0_M_A_REGIONS.md`, Region6f4b).
LA's brick BRK-A (`braid_slide_assoc_eq_blocks X Y Z W`, hom level) says: the slide `braidNat (𝟙 X) (assoc Y Z W)`, inverted and framed by the
context letters `(a_{X,Y,Z} ⊗ W) ⊙ a_{X,Y⊗Z,W}` and `a_{Y,Z⊗W,X} ⊙ (Y ⊗ a_{Z,W,X})`, is the eleven faces of Stay's (1,3). Here:

* `slideAssocBlocks X Y Z W`: the eleven faces as one isomorphism; `braidNat_assoc_framed_eq_blocks`: the framed inverted slide is it;
* `slideAssocNF X Y Z W`: the slide itself written with the brick — the four unit pairs that create the context letters
  (`ε⁻¹_{X,Y⊗Z,W}`, `(ε⁻¹_{X,Y,Z} ⊗ W)`, `η_{Y,Z⊗W,X}`, `Y ⊗ η_{Z,W,X}`), `slideAssocBlocks⁻¹` in that context, the four pairs removed;
  `braidNat_assoc_eq_NF`: the slide equals it (the unit pairs pass the slide by `whisker_exchange` and cancel: `slideAssocConj`, eight moves);
* `slideAssocInvNF X Y Z W`, `braidNat_assocInv_eq_NF`: the same for the slide across `a•_{Y,Z,W}`, through LA's BRK-A′
  (`braid_slide_assocInv_eq_mate`: the inverse slide is `braidNat (𝟙 X) (assoc Y Z W)⁻¹` dressed by `η_{a ⊗ X}` behind and `ε_{X ⊗ a}` in front).

The three associator slides of `cyclicShiftSlideZMidE` (T20b) are the instances `(S, R', R, S')`, `(S, R, R', S')` (inverse), `(S, R, S', R')`.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- BRK-A's right side as an isomorphism: the eleven faces of Stay's (1,3) at the letters, framed by `(a_{X,Y,Z} ⊗ W) ⊙ a_{X,Y⊗Z,W}` and
`a_{Y,Z⊗W,X} ⊙ (Y ⊗ a_{Z,W,X})`. -/
def slideAssocBlocks (X Y Z W : B) :
    (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≅
      (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W)) (pentagonator Y Z W X) ≪⊗≫
    whiskerLeftIso (assoc X Y Z ⊗ₘ 𝟙 W) (whiskerRightIso (hexR X (Y ⊗ Z) W) (assoc Y Z (W ⊗ X))) ≪⊗≫
    whiskerLeftIso ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ assoc (Y ⊗ Z) X W)
      (whiskerRightIso (tensorIdLeft Y Z (braid X W)).symm (assoc Y Z (W ⊗ X)) ≪≫ assocNat (𝟙 Y) (𝟙 Z) (braid X W)) ≪⊗≫
    whiskerLeftIso ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 W))
      (whiskerRightIso (pentagonator Y Z X W).symm (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W))) ≪⊗≫
    whiskerRightIso (tensorRightIso₃₃ (hexR X Y Z) W) (assoc Y (Z ⊗ X) W ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W))) ≪⊗≫
    whiskerLeftIso (((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W))
      (whiskerRightIso (assocNat (𝟙 Y) (braid X Z) (𝟙 W)) ((𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)))) ≪⊗≫
    whiskerLeftIso (((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W) ≫ assoc Y (X ⊗ Z) W) (tensorLeftIso₃₃ Y (hexR X Z W)).symm ≪⊗≫
    whiskerLeftIso ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W)
      (whiskerRightIso (pentagonator Y X Z W) ((𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X))) ≪⊗≫
    whiskerRightIso (assocNat (braid X Y) (𝟙 Z) (𝟙 W) ≪≫ whiskerLeftIso (assoc (X ⊗ Y) Z W) (tensorIdRight (braid X Y) Z W))
      (assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ≪⊗≫
    whiskerLeftIso (assoc (X ⊗ Y) Z W) (whiskerRightIso (hexR X Y (Z ⊗ W)).symm (𝟙 Y ⊗ₘ assoc Z W X)) ≪⊗≫
    whiskerRightIso (pentagonator X Y Z W).symm (braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ≪⊗≫
    Iso.refl _

/-- **BRK-A as an iso identity**: the framed inverted slide is `slideAssocBlocks`. -/
theorem braidNat_assoc_framed_eq_blocks (X Y Z W : B) :
    (Iso.refl _ ≪⊗≫
      whiskerLeftIso (assoc X Y Z ⊗ₘ 𝟙 W) (whiskerLeftIso (assoc X (Y ⊗ Z) W)
        (whiskerRightIso (braidNat (𝟙 X) (assoc Y Z W)).symm (assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)))) ≪⊗≫
      Iso.refl _ :
      (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≅
        (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) =
      slideAssocBlocks X Y Z W := by
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  calc _ = (𝟙 _ ⊗≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁ assoc X (Y ⊗ Z) W ◁ ((braidNat (𝟙 X) (assoc Y Z W)).inv ▷ (assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X))) ⊗≫
        𝟙 _ :
        (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ⟶
          (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) := by
        bicategory
    _ = _ := braid_slide_assoc_eq_blocks X Y Z W
    _ = _ := by
        simp only [slideAssocBlocks, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
          BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
        bicategory

/-! ### The slide conjugated by the four unit pairs of its context letters: eight moves -/

theorem slideAssocConj_m1 (X Y Z W : B) :
    𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ◁ ((assocUnit Y (Z ⊗ W) X).hom) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X) ◁ ((whiskerLeftEquivUnit Y (assocUnit Z W X)).hom ▷ (assocInv Y (Z ⊗ W) X)) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ◁ ((braidNat (𝟙 X) (assoc Y Z W)).hom ▷ (assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X)) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X) ◁ ((whiskerLeftEquivUnit Y (assocUnit Z W X)).inv ▷ (assocInv Y (Z ⊗ W) X)) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ◁ ((assocUnit Y (Z ⊗ W) X).inv) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).hom ▷ (assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).hom ▷ (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ⊗≫
        𝟙 (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) =
    𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ◁ ((assocUnit Y (Z ⊗ W) X).hom) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ◁ ((braidNat (𝟙 X) (assoc Y Z W)).hom ▷ (assoc Y (Z ⊗ W) X ≫ assocInv Y (Z ⊗ W) X)) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X) ◁ ((whiskerLeftEquivUnit Y (assocUnit Z W X)).hom ▷ (assocInv Y (Z ⊗ W) X)) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X) ◁ ((whiskerLeftEquivUnit Y (assocUnit Z W X)).inv ▷ (assocInv Y (Z ⊗ W) X)) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ◁ ((assocUnit Y (Z ⊗ W) X).inv) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).hom ▷ (assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).hom ▷ (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ⊗≫
        𝟙 (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) := by
  calc _ = 𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ◁ ((assocUnit Y (Z ⊗ W) X).hom) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ◁ ((_ ◁ (whiskerLeftEquivUnit Y (assocUnit Z W X)).hom ≫ (braidNat (𝟙 X) (assoc Y Z W)).hom ▷ (assoc Y (Z ⊗ W) X) ▷ _) ▷ (assocInv Y (Z ⊗ W) X)) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X) ◁ ((whiskerLeftEquivUnit Y (assocUnit Z W X)).inv ▷ (assocInv Y (Z ⊗ W) X)) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ◁ ((assocUnit Y (Z ⊗ W) X).inv) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).hom ▷ (assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).hom ▷ (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ⊗≫
        𝟙 (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) := by bicategory
    _ = 𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ◁ ((assocUnit Y (Z ⊗ W) X).hom) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ◁ (((braidNat (𝟙 X) (assoc Y Z W)).hom ▷ (assoc Y (Z ⊗ W) X) ▷ _ ≫ _ ◁ (whiskerLeftEquivUnit Y (assocUnit Z W X)).hom) ▷ (assocInv Y (Z ⊗ W) X)) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X) ◁ ((whiskerLeftEquivUnit Y (assocUnit Z W X)).inv ▷ (assocInv Y (Z ⊗ W) X)) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ◁ ((assocUnit Y (Z ⊗ W) X).inv) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).hom ▷ (assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).hom ▷ (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ⊗≫
        𝟙 (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) := by rw [whisker_exchange]
    _ = _ := by bicategory

theorem slideAssocConj_m2 (X Y Z W : B) :
    𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ◁ ((assocUnit Y (Z ⊗ W) X).hom) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ◁ ((braidNat (𝟙 X) (assoc Y Z W)).hom ▷ (assoc Y (Z ⊗ W) X ≫ assocInv Y (Z ⊗ W) X)) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X) ◁ ((whiskerLeftEquivUnit Y (assocUnit Z W X)).hom ▷ (assocInv Y (Z ⊗ W) X)) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X) ◁ ((whiskerLeftEquivUnit Y (assocUnit Z W X)).inv ▷ (assocInv Y (Z ⊗ W) X)) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ◁ ((assocUnit Y (Z ⊗ W) X).inv) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).hom ▷ (assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).hom ▷ (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ⊗≫
        𝟙 (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) =
    𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ◁ ((assocUnit Y (Z ⊗ W) X).hom) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ◁ ((braidNat (𝟙 X) (assoc Y Z W)).hom ▷ (assoc Y (Z ⊗ W) X ≫ assocInv Y (Z ⊗ W) X)) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ◁ ((assocUnit Y (Z ⊗ W) X).inv) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).hom ▷ (assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).hom ▷ (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ⊗≫
        𝟙 (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) := by
  calc _ = 𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ◁ ((assocUnit Y (Z ⊗ W) X).hom) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ◁ ((braidNat (𝟙 X) (assoc Y Z W)).hom ▷ (assoc Y (Z ⊗ W) X ≫ assocInv Y (Z ⊗ W) X)) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X) ◁ (((whiskerLeftEquivUnit Y (assocUnit Z W X)).hom ≫ (whiskerLeftEquivUnit Y (assocUnit Z W X)).inv) ▷ (assocInv Y (Z ⊗ W) X)) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ◁ ((assocUnit Y (Z ⊗ W) X).inv) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).hom ▷ (assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).hom ▷ (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ⊗≫
        𝟙 (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) := by bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

theorem slideAssocConj_m3 (X Y Z W : B) :
    𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ◁ ((assocUnit Y (Z ⊗ W) X).hom) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ◁ ((braidNat (𝟙 X) (assoc Y Z W)).hom ▷ (assoc Y (Z ⊗ W) X ≫ assocInv Y (Z ⊗ W) X)) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ◁ ((assocUnit Y (Z ⊗ W) X).inv) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).hom ▷ (assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).hom ▷ (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ⊗≫
        𝟙 (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) =
    𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ◁ ((braidNat (𝟙 X) (assoc Y Z W)).hom) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ◁ ((assocUnit Y (Z ⊗ W) X).hom) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ◁ ((assocUnit Y (Z ⊗ W) X).inv) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).hom ▷ (assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).hom ▷ (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ⊗≫
        𝟙 (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) := by
  calc _ = 𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ◁ ((_ ◁ (assocUnit Y (Z ⊗ W) X).hom ≫ (braidNat (𝟙 X) (assoc Y Z W)).hom ▷ _)) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ◁ ((assocUnit Y (Z ⊗ W) X).inv) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).hom ▷ (assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).hom ▷ (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ⊗≫
        𝟙 (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) := by bicategory
    _ = 𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ◁ (((braidNat (𝟙 X) (assoc Y Z W)).hom ▷ _ ≫ _ ◁ (assocUnit Y (Z ⊗ W) X).hom)) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ◁ ((assocUnit Y (Z ⊗ W) X).inv) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).hom ▷ (assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).hom ▷ (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ⊗≫
        𝟙 (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) := by rw [whisker_exchange]
    _ = _ := by bicategory

theorem slideAssocConj_m4 (X Y Z W : B) :
    𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ◁ ((braidNat (𝟙 X) (assoc Y Z W)).hom) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ◁ ((assocUnit Y (Z ⊗ W) X).hom) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ◁ ((assocUnit Y (Z ⊗ W) X).inv) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).hom ▷ (assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).hom ▷ (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ⊗≫
        𝟙 (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) =
    𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ◁ ((braidNat (𝟙 X) (assoc Y Z W)).hom) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).hom ▷ (assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).hom ▷ (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ⊗≫
        𝟙 (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) := by
  calc _ = 𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ◁ ((braidNat (𝟙 X) (assoc Y Z W)).hom) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ◁ (((assocUnit Y (Z ⊗ W) X).hom ≫ (assocUnit Y (Z ⊗ W) X).inv)) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).hom ▷ (assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).hom ▷ (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ⊗≫
        𝟙 (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) := by bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

theorem slideAssocConj_m5 (X Y Z W : B) :
    𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ◁ ((braidNat (𝟙 X) (assoc Y Z W)).hom) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).hom ▷ (assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).hom ▷ (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ⊗≫
        𝟙 (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) =
    𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ assoc X (Y ⊗ Z) W) ◁ ((braidNat (𝟙 X) (assoc Y Z W)).hom) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).hom ▷ (assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).hom ▷ (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ⊗≫
        𝟙 (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) := by
  calc _ = 𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ (((whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assoc X (Y ⊗ Z) W) ▷ _ ≫ _ ◁ (braidNat (𝟙 X) (assoc Y Z W)).hom)) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).hom ▷ (assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).hom ▷ (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ⊗≫
        𝟙 (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) := by bicategory
    _ = 𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((_ ◁ (braidNat (𝟙 X) (assoc Y Z W)).hom ≫ (whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assoc X (Y ⊗ Z) W) ▷ _)) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).hom ▷ (assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).hom ▷ (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ⊗≫
        𝟙 (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) := by rw [← whisker_exchange]
    _ = _ := by bicategory

theorem slideAssocConj_m6 (X Y Z W : B) :
    𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ assoc X (Y ⊗ Z) W) ◁ ((braidNat (𝟙 X) (assoc Y Z W)).hom) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).hom ▷ (assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).hom ▷ (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ⊗≫
        𝟙 (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) =
    𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ assoc X (Y ⊗ Z) W) ◁ ((braidNat (𝟙 X) (assoc Y Z W)).hom) ⊗≫
        (assocCounit X (Y ⊗ Z) W).hom ▷ (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ⊗≫
        𝟙 (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) := by
  calc _ = 𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ assoc X (Y ⊗ Z) W) ◁ ((braidNat (𝟙 X) (assoc Y Z W)).hom) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ (((whiskerRightEquivCounit (assocCounit X Y Z) W).inv ≫ (whiskerRightEquivCounit (assocCounit X Y Z) W).hom) ▷ (assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).hom ▷ (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ⊗≫
        𝟙 (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) := by bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

theorem slideAssocConj_m7 (X Y Z W : B) :
    𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ assoc X (Y ⊗ Z) W) ◁ ((braidNat (𝟙 X) (assoc Y Z W)).hom) ⊗≫
        (assocCounit X (Y ⊗ Z) W).hom ▷ (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ⊗≫
        𝟙 (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) =
    𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (braidNat (𝟙 X) (assoc Y Z W)).hom ⊗≫
        (assocCounit X (Y ⊗ Z) W).inv ▷ (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ⊗≫
        (assocCounit X (Y ⊗ Z) W).hom ▷ (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ⊗≫
        𝟙 (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) := by
  calc _ = 𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        ((assocCounit X (Y ⊗ Z) W).inv ▷ _ ≫ _ ◁ (braidNat (𝟙 X) (assoc Y Z W)).hom) ⊗≫
        (assocCounit X (Y ⊗ Z) W).hom ▷ (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ⊗≫
        𝟙 (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) := by bicategory
    _ = 𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (_ ◁ (braidNat (𝟙 X) (assoc Y Z W)).hom ≫ (assocCounit X (Y ⊗ Z) W).inv ▷ _) ⊗≫
        (assocCounit X (Y ⊗ Z) W).hom ▷ (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ⊗≫
        𝟙 (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) := by rw [← whisker_exchange]
    _ = _ := by bicategory

theorem slideAssocConj_m8 (X Y Z W : B) :
    𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (braidNat (𝟙 X) (assoc Y Z W)).hom ⊗≫
        (assocCounit X (Y ⊗ Z) W).inv ▷ (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ⊗≫
        (assocCounit X (Y ⊗ Z) W).hom ▷ (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ⊗≫
        𝟙 (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) =
    𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (braidNat (𝟙 X) (assoc Y Z W)).hom ⊗≫
        𝟙 (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) := by
  calc _ = 𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (braidNat (𝟙 X) (assoc Y Z W)).hom ⊗≫
        ((assocCounit X (Y ⊗ Z) W).inv ≫ (assocCounit X (Y ⊗ Z) W).hom) ▷ (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ⊗≫
        𝟙 (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) := by bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

theorem slideAssocConj (X Y Z W : B) :
    𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ◁ ((assocUnit Y (Z ⊗ W) X).hom) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X) ◁ ((whiskerLeftEquivUnit Y (assocUnit Z W X)).hom ▷ (assocInv Y (Z ⊗ W) X)) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ◁ ((braidNat (𝟙 X) (assoc Y Z W)).hom ▷ (assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X)) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X) ◁ ((whiskerLeftEquivUnit Y (assocUnit Z W X)).inv ▷ (assocInv Y (Z ⊗ W) X)) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ◁ ((assocUnit Y (Z ⊗ W) X).inv) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).hom ▷ (assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).hom ▷ (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ⊗≫
        𝟙 (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) =
    𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (braidNat (𝟙 X) (assoc Y Z W)).hom ⊗≫
        𝟙 (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) :=
  (slideAssocConj_m1 X Y Z W) |>.trans (slideAssocConj_m2 X Y Z W) |>.trans (slideAssocConj_m3 X Y Z W) |>.trans (slideAssocConj_m4 X Y Z W) |>.trans (slideAssocConj_m5 X Y Z W) |>.trans (slideAssocConj_m6 X Y Z W) |>.trans (slideAssocConj_m7 X Y Z W) |>.trans (slideAssocConj_m8 X Y Z W)

/-- The slide across `a_{Y,Z,W}` in its **blocks normal form**: the four unit pairs that create the brick's context letters, `slideAssocBlocks⁻¹`
in that context, the four pairs removed. -/
def slideAssocNF (X Y Z W : B) :
    (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≅ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocCounit X (Y ⊗ Z) W).symm) ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit X Y Z) W).symm) (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)))) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) (assocUnit Y (Z ⊗ W) X) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X) (whiskerRightIso (whiskerLeftEquivUnit Y (assocUnit Z W X)) (assocInv Y (Z ⊗ W) X)) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)) (whiskerRightIso ((slideAssocBlocks X Y Z W).symm) ((𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X)) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X) (whiskerRightIso ((whiskerLeftEquivUnit Y (assocUnit Z W X)).symm) (assocInv Y (Z ⊗ W) X)) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ((assocUnit Y (Z ⊗ W) X).symm) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W) (whiskerRightIso (((whiskerRightEquivCounit (assocCounit X Y Z) W).symm).symm) (assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerRightIso (((assocCounit X (Y ⊗ Z) W).symm).symm) (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ≪⊗≫
    Iso.refl _

/-- **The slide across an associator is its blocks normal form** (BRK-A read as an iso, the unit pairs passed through by `slideAssocConj`). -/
theorem braidNat_assoc_eq_NF (X Y Z W : B) : braidNat (𝟙 X) (assoc Y Z W) = slideAssocNF X Y Z W := by
  unfold slideAssocNF
  rw [← braidNat_assoc_framed_eq_blocks]
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.trans_inv,
    Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv,
    Category.assoc]
  symm
  calc _ = 𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)))) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ◁ ((assocUnit Y (Z ⊗ W) X).hom) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X) ◁ ((whiskerLeftEquivUnit Y (assocUnit Z W X)).hom ▷ (assocInv Y (Z ⊗ W) X)) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ◁ ((braidNat (𝟙 X) (assoc Y Z W)).hom ▷ (assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X)) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X) ◁ ((whiskerLeftEquivUnit Y (assocUnit Z W X)).inv ▷ (assocInv Y (Z ⊗ W) X)) ⊗≫
        (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ◁ ((assocUnit Y (Z ⊗ W) X).inv) ⊗≫
        (assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).hom ▷ (assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X))) ⊗≫
        (assocCounit X (Y ⊗ Z) W).hom ▷ (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ⊗≫
        𝟙 (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) := by bicategory
    _ = 𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ⊗≫
        (braidNat (𝟙 X) (assoc Y Z W)).hom ⊗≫
        𝟙 (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) := slideAssocConj X Y Z W
    _ = _ := by bicategory

end BraidedMonoidalBicategory
end Cattrace
