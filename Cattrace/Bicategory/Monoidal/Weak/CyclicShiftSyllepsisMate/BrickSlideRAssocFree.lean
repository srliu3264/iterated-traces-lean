import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideRAssocInv
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideRAssoc
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotMateKit2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20a

/-!
# BRK-Aᵐ / BRK-A′ᵐ as isomorphisms, framed and frame-free (right strand)

Generic brick for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02; CS's fit of 2026-12-02: the
unrenamed twins at LA's argument lists, beside BrickSlideRightStrand). The right-strand twin of LA's BrickSlideAssocFree (md5 04232144), declaration for
declaration at the same argument list `X Y Z W` (the slid 1-cell is `a•_{W,Z,Y}`, resp. `a_{W,Z,Y}`; the strand `X` passes from the right):
(i) BRK-Aᵐ's two sides as isomorphisms (`slideRAssocInvHexS`) with the brick as an equality of isomorphisms (`slideRAssocInv_framed_eq`);
(ii) the FRAME-FREE form of the inverse slide, `(braidNat (assocInv W Z Y) (𝟙 X)).symm = slideRAssocInvFree X Y Z W` — the two-letter frames created and
removed by the generic conjugation lemmas `whiskerLeft_conj_counit_eq` (ThreeBlockCells/SlotMateKit2) and `whiskerRight_conj_unit_eq` (CR's Region6fT20a),
twice each, at the mirrored unit cells; (iii) the slide across `a_{W,Z,Y}` frame-free, `braidNat (assoc W Z Y) (𝟙 X) = slideRAssocFree X Y Z W`: the mate
chain of BRK-A′ᵐ (`braid_slideR_assoc_eq_mate`) with the inverse `a•`-slide inside replaced by `slideRAssocInvFree`. Statements and proofs are LA's,
mirrored letterwise (BB's `cs/s3/gm.py`); one added line: `simp only [Iso.symm_hom, Iso.symm_inv]` after the four conjugations (they are instantiated at
`(…).symm` cells, which `bicategory` does not read). Binder `[BraidedMonoidalBicategoryWeak B]`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- BRK-Aᵐ's right-hand side as an isomorphism: the eleven faces of Stay's (3,1) axiom at `(W, Z, Y, X)` other than the slide (the letterwise mirror of
LA's `slideAssocHexR X Y Z W`, at the same arguments). -/
def slideRAssocInvHexS (X Y Z W : B) :
    (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ≅
      (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X) (pentRev X W Z Y) ≪⊗≫
    whiskerLeftIso (𝟙 W ⊗ₘ assocInv Z Y X) (whiskerRightIso (hexS W (Z ⊗ Y) X) (assocInv (X ⊗ W) Z Y)) ≪⊗≫
    whiskerLeftIso ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ (𝟙 W ⊗ₘ braid (Z ⊗ Y) X) ≫ assocInv W X (Z ⊗ Y)) (whiskerRightIso (tensorIdRight (braid W X) Z Y).symm (assocInv (X ⊗ W) Z Y) ≪≫ assocInvNat (braid W X) (𝟙 Z) (𝟙 Y)) ≪⊗≫
    whiskerLeftIso ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ (𝟙 W ⊗ₘ braid (Z ⊗ Y) X)) (whiskerRightIso (pentRev W X Z Y).symm ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y)) ≪⊗≫
    whiskerRightIso (tensorLeftIso₃₃ W (hexS Z Y X)) (assocInv W (X ⊗ Z) Y ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y)) ≪⊗≫
    whiskerLeftIso ((𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ≫ (𝟙 W ⊗ₘ assocInv Z X Y)) (whiskerRightIso (assocInvNat (𝟙 W) (braid Z X) (𝟙 Y)) ((assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y))) ≪⊗≫
    whiskerLeftIso ((𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ≫ (𝟙 W ⊗ₘ assocInv Z X Y) ≫ assocInv W (Z ⊗ X) Y) (tensorRightIso₃₃ (hexS W Z X) Y).symm ≪⊗≫
    whiskerLeftIso (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) (whiskerRightIso (pentRev W Z X Y) ((braid (W ⊗ Z) X ⊗ₘ 𝟙 Y) ≫ (assocInv X W Z ⊗ₘ 𝟙 Y))) ≪⊗≫
    whiskerRightIso (assocInvNat (𝟙 W) (𝟙 Z) (braid Y X) ≪≫ whiskerLeftIso (assocInv W Z (Y ⊗ X)) (tensorIdLeft W Z (braid Y X))) (assocInv (W ⊗ Z) X Y ≫ (braid (W ⊗ Z) X ⊗ₘ 𝟙 Y) ≫ (assocInv X W Z ⊗ₘ 𝟙 Y)) ≪⊗≫
    whiskerLeftIso (assocInv W Z (Y ⊗ X)) (whiskerRightIso (hexS (W ⊗ Z) Y X).symm (assocInv X W Z ⊗ₘ 𝟙 Y)) ≪⊗≫
    whiskerRightIso (pentRev W Z Y X).symm (braid ((W ⊗ Z) ⊗ Y) X ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y)) ≪⊗≫
    Iso.refl _

/-- BRK-Aᵐ as an equality of isomorphisms: the inverse slide `(braidNat (assocInv W Z Y) (𝟙 X)).symm` in the brick's frame is `slideRAssocInvHexS`
(mirror of `slideAssoc_framed_eq`). -/
theorem slideRAssocInv_framed_eq (X Y Z W : B) :
    (Iso.refl _ ≪⊗≫ whiskerLeftIso ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X) (whiskerRightIso (braidNat (assocInv W Z Y) (𝟙 X)).symm (assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y))) ≪⊗≫
      Iso.refl _ : (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ≅
      (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y)) =
      slideRAssocInvHexS X Y Z W := by
  ext
  calc _ = (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ assocInv Z Y X) ◁ assocInv W (Z ⊗ Y) X ◁ ((braidNat (assocInv W Z Y) (𝟙 X)).inv ▷ (assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y))) ⊗≫
        𝟙 _ : (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ⟶
        (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y)) := by
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ assocInv Z Y X) ◁ assocInv W (Z ⊗ Y) X ◁ braid (W ⊗ (Z ⊗ Y)) X ◁ (pentRev X W Z Y).hom ⊗≫
          (𝟙 W ⊗ₘ assocInv Z Y X) ◁ ((hexS W (Z ⊗ Y) X).hom ▷ assocInv (X ⊗ W) Z Y) ⊗≫
          (𝟙 W ⊗ₘ assocInv Z Y X) ◁ (𝟙 W ⊗ₘ braid (Z ⊗ Y) X) ◁ assocInv W X (Z ⊗ Y) ◁ ((tensorIdRight (braid W X) Z Y).inv ▷ assocInv (X ⊗ W) Z Y ≫ (assocInvNat (braid W X) (𝟙 Z) (𝟙 Y)).hom) ⊗≫
          (𝟙 W ⊗ₘ assocInv Z Y X) ◁ (𝟙 W ⊗ₘ braid (Z ⊗ Y) X) ◁ ((pentRev W X Z Y).inv ▷ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y)) ⊗≫
          (tensorLeftIso₃₃ W (hexS Z Y X)).hom ▷ (assocInv W (X ⊗ Z) Y ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y)) ⊗≫
          (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ◁ (𝟙 W ⊗ₘ assocInv Z X Y) ◁ ((assocInvNat (𝟙 W) (braid Z X) (𝟙 Y)).hom ▷ ((assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y))) ⊗≫
          (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ◁ (𝟙 W ⊗ₘ assocInv Z X Y) ◁ assocInv W (Z ⊗ X) Y ◁ (tensorRightIso₃₃ (hexS W Z X) Y).inv ⊗≫
          (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ◁ ((pentRev W Z X Y).hom ▷ ((braid (W ⊗ Z) X ⊗ₘ 𝟙 Y) ≫ (assocInv X W Z ⊗ₘ 𝟙 Y))) ⊗≫
          ((assocInvNat (𝟙 W) (𝟙 Z) (braid Y X)).hom ≫ assocInv W Z (Y ⊗ X) ◁ (tensorIdLeft W Z (braid Y X)).hom) ▷ (assocInv (W ⊗ Z) X Y ≫ (braid (W ⊗ Z) X ⊗ₘ 𝟙 Y) ≫ (assocInv X W Z ⊗ₘ 𝟙 Y)) ⊗≫
          assocInv W Z (Y ⊗ X) ◁ ((hexS (W ⊗ Z) Y X).inv ▷ (assocInv X W Z ⊗ₘ 𝟙 Y)) ⊗≫
          (pentRev W Z Y X).inv ▷ (braid ((W ⊗ Z) ⊗ Y) X ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y)) ⊗≫
          𝟙 _ : (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ⟶
          (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y)) := braid_slideR_assocInv_eq_blocks X Y Z W
    _ = _ := by
        simp only [slideRAssocInvHexS, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory

/-- The frame-free elementarised INVERSE slide of the right strand `X` across `a•_{W,Z,Y}`: the cells `(assocUnit W (Z⊗Y) X).symm`,
`whiskerLeftEquivCounit W (assocUnit Z Y X).symm` and `(assocCounit X (W⊗Z) Y).symm`, `whiskerRightEquivUnit (assocCounit X W Z).symm Y` create the brick's
two-letter frames, `slideRAssocInvHexS` acts, the frames are removed (mirror of `slideAssocFree X Y Z W`). -/
def slideRAssocInvFree (X Y Z W : B) :
    braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≅
      (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (assocUnit W (Z ⊗ Y) X) (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X) (whiskerRightIso (whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).symm (assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y))) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ((assocCounit X (W ⊗ Z) Y).symm) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≫ assocInv X (W ⊗ Z) Y) (whiskerRightIso (whiskerRightEquivUnit ((assocCounit X W Z).symm) Y) (assoc X (W ⊗ Z) Y)) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X)) (whiskerRightIso (slideRAssocInvHexS X Y Z W) ((assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y)) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X ≫ assocInv X (W ⊗ Z) Y) (whiskerRightIso (whiskerRightEquivUnit ((assocCounit X W Z).symm) Y).symm (assoc X (W ⊗ Z) Y)) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) (assocCounit X (W ⊗ Z) Y) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X) (whiskerRightIso (whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)) (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X)) ≪⊗≫
    whiskerRightIso ((assocUnit W (Z ⊗ Y) X).symm) ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ≪⊗≫
    Iso.refl _

/-- **BRK-Aᵐ, frame-free**: `(braidNat (assocInv W Z Y) (𝟙 X)).symm = slideRAssocInvFree X Y Z W` (mirror of `braidNat_assoc_symm_eq_free`). -/
theorem braidNatR_assocInv_symm_eq_free (X Y Z W : B) :
    (braidNat (assocInv W Z Y) (𝟙 X)).symm = slideRAssocInvFree X Y Z W := by
  unfold slideRAssocInvFree
  rw [← slideRAssocInv_framed_eq]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  have h1 := whiskerLeft_conj_counit_eq ((assocUnit W (Z ⊗ Y) X).symm) (braidNat (assocInv W Z Y) (𝟙 X)).inv
  have h2 := whiskerLeft_conj_counit_eq (whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)) (assocInv W (Z ⊗ Y) X ◁ (braidNat (assocInv W Z Y) (𝟙 X)).inv)
  have h3 := whiskerRight_conj_unit_eq ((assocCounit X (W ⊗ Z) Y).symm) (braidNat (assocInv W Z Y) (𝟙 X)).inv
  have h4 := whiskerRight_conj_unit_eq (whiskerRightEquivUnit ((assocCounit X W Z).symm) Y) ((braidNat (assocInv W Z Y) (𝟙 X)).inv ▷ assocInv X (W ⊗ Z) Y)
  conv_lhs => rw [h1, Bicategory.comp_whiskerLeft (assoc W (Z ⊗ Y) X) (assocInv W (Z ⊗ Y) X), h2, h3, Bicategory.whiskerRight_comp (braidNat (assocInv W Z Y) (𝟙 X)).inv (assocInv X (W ⊗ Z) Y) (assoc X (W ⊗ Z) Y), h4]
  simp only [Iso.symm_hom, Iso.symm_inv]
  bicategory

/-- The frame-free elementarised slide of the right strand `X` across `a_{W,Z,Y}`: BRK-A′ᵐ's mate chain with `slideRAssocInvFree` inside (mirror of
`slideAssocInvFree X Y Z W`). -/
def slideRAssocFree (X Y Z W : B) :
    (assoc W Z Y ⊗ₘ 𝟙 X) ≫ braid (W ⊗ (Z ⊗ Y)) X ≅
      braid ((W ⊗ Z) ⊗ Y) X ≫ (𝟙 X ⊗ₘ assoc W Z Y) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ braid (W ⊗ (Z ⊗ Y)) X) (whiskerLeftEquivUnit X ((assocCounit W Z Y).symm)) ≪⊗≫
    whiskerLeftIso (assoc W Z Y ⊗ₘ 𝟙 X) (whiskerRightIso (slideRAssocInvFree X Y Z W) (𝟙 X ⊗ₘ assoc W Z Y)) ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit ((assocUnit W Z Y).symm) X) (braid ((W ⊗ Z) ⊗ Y) X ≫ (𝟙 X ⊗ₘ assoc W Z Y)) ≪⊗≫
    Iso.refl _

/-- **BRK-A′ᵐ, frame-free**: `braidNat (assoc W Z Y) (𝟙 X) = slideRAssocFree X Y Z W` (mirror of `braidNat_assocInv_eq_free`). -/
theorem braidNatR_assoc_eq_free (X Y Z W : B) :
    braidNat (assoc W Z Y) (𝟙 X) = slideRAssocFree X Y Z W := by
  ext
  rw [braid_slideR_assoc_eq_mate]
  simp only [slideRAssocFree, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, ← braidNatR_assocInv_symm_eq_free, Iso.symm_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
