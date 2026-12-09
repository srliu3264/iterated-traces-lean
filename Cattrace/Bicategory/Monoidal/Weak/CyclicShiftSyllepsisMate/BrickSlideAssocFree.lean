import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideAssoc
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideAssocInv
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotMateKit2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20a

/-!
# BRK-A / BRK-A′ as isomorphisms, framed and frame-free

Brick for Stage 3 of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand LA, 2026-11-18; the step "the associator slides expanded by BRK-A/A′" of
`BrickTetrahedronOpen`, also wanted by 6f5a's `cyclicShiftSlideWMidE`). The twin of CR's Region6fT20a for the associator letters: LA's brick
`braid_slide_assoc_eq_blocks` (BRK-A) elementarises the slide of `X` across `a_{Y,Z,W}` — the eleven faces of Stay's (1,3) axiom: the openings of
`b_{X,(Y⊗Z)⊗W}` / `b_{X,Y⊗(Z⊗W)}` into `X`'s three crossings by `hexR` cells in the two bracketings, the pentagonators and the associator naturalities
between — in the frame `(a_{X,Y,Z} ⊗ W) ◁ a_{X,Y⊗Z,W} ◁ − ▷ (a_{Y,Z⊗W,X} ⊙ (Y ⊗ a_{Z,W,X}))`. Here: (i) the brick's two sides as isomorphisms `P₁ ≅ P₂`
(`slideAssocHexR`) with the brick as an equality of isomorphisms (`slideAssoc_framed_eq`); (ii) the FRAME-FREE form of the inverse slide,
`(braidNat (𝟙 X) (assoc Y Z W)).symm = slideAssocFree X Y Z W` — the two-letter frames created by the counits `assocCounit X (Y⊗Z) W`,
`whiskerRightEquivCounit (assocCounit X Y Z) W` and the units `assocUnit Y (Z⊗W) X`, `whiskerLeftEquivUnit Y (assocUnit Z W X)` around the brick and
removed again (`whiskerLeft_conj_counit_eq`, `whiskerRight_conj_unit_eq`, twice each); (iii) the slide across `a•_{Y,Z,W}` frame-free,
`braidNat (𝟙 X) (assocInv Y Z W) = slideAssocInvFree X Y Z W`: the mate chain of BRK-A′ (`braid_slide_assocInv_eq_mate`) with the inverse `a`-slide inside
replaced by `slideAssocFree`. Binder `[BraidedMonoidalBicategoryWeak B]` (BRK-A's).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- BRK-A's right-hand side as an isomorphism: the eleven faces of Stay's (1,3) axiom other than the slide, `P₁ ≅ P₂`. -/
def slideAssocHexR (X Y Z W : B) :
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

/-- BRK-A as an equality of isomorphisms: the inverse slide in the brick's frame is `slideAssocHexR`. -/
theorem slideAssoc_framed_eq (X Y Z W : B) :
    (Iso.refl _ ≪⊗≫
        whiskerLeftIso ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W)
          (whiskerRightIso (braidNat (𝟙 X) (assoc Y Z W)).symm (assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X))) ≪⊗≫
        Iso.refl _ :
        (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≅
          (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) =
      slideAssocHexR X Y Z W := by
  ext
  calc _ = (𝟙 _ ⊗≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁ assoc X (Y ⊗ Z) W ◁ ((braidNat (𝟙 X) (assoc Y Z W)).inv ▷ (assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X))) ⊗≫
        𝟙 _ :
        (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ⟶
          (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) := by
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = (𝟙 _ ⊗≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁ assoc X (Y ⊗ Z) W ◁ braid X ((Y ⊗ Z) ⊗ W) ◁ (pentagonator Y Z W X).hom ⊗≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁ ((hexR X (Y ⊗ Z) W).hom ▷ assoc Y Z (W ⊗ X)) ⊗≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ◁ assoc (Y ⊗ Z) X W ◁ ((tensorIdLeft Y Z (braid X W)).inv ▷ assoc Y Z (W ⊗ X) ≫ (assocNat (𝟙 Y) (𝟙 Z) (braid X W)).hom) ⊗≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ◁ ((pentagonator Y Z X W).inv ▷ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W))) ⊗≫
        (tensorRightIso₃₃ (hexR X Y Z) W).hom ▷ (assoc Y (Z ⊗ X) W ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W))) ⊗≫
        ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ◁ (assoc Y X Z ⊗ₘ 𝟙 W) ◁ ((assocNat (𝟙 Y) (braid X Z) (𝟙 W)).hom ▷ ((𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)))) ⊗≫
        ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ◁ (assoc Y X Z ⊗ₘ 𝟙 W) ◁ assoc Y (X ⊗ Z) W ◁ (tensorLeftIso₃₃ Y (hexR X Z W)).inv ⊗≫
        ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ◁ ((pentagonator Y X Z W).hom ▷ ((𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X))) ⊗≫
        ((assocNat (braid X Y) (𝟙 Z) (𝟙 W)).hom ≫ assoc (X ⊗ Y) Z W ◁ (tensorIdRight (braid X Y) Z W).hom) ▷ (assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
        assoc (X ⊗ Y) Z W ◁ ((hexR X Y (Z ⊗ W)).inv ▷ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
        (pentagonator X Y Z W).inv ▷ (braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
        𝟙 _ :
        (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ⟶
          (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) := braid_slide_assoc_eq_blocks X Y Z W
    _ = _ := by
        simp only [slideAssocHexR, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
          whiskerRightIso_hom]
        bicategory

/-- The frame-free elementarised INVERSE slide of `X` across `a_{Y,Z,W}`: the counits `assocCounit X (Y⊗Z) W`, `whiskerRightEquivCounit (assocCounit X Y Z) W`
and the units `assocUnit Y (Z⊗W) X`, `whiskerLeftEquivUnit Y (assocUnit Z W X)` create the brick's two-letter frames, `slideAssocHexR` acts, the frames are removed. -/
def slideAssocFree (X Y Z W : B) :
    braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) ≅ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocCounit X (Y ⊗ Z) W).symm (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W)
      (whiskerRightIso (whiskerRightEquivCounit (assocCounit X Y Z) W).symm (assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) (assocUnit Y (Z ⊗ W) X) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X)
      (whiskerRightIso (whiskerLeftEquivUnit Y (assocUnit Z W X)) (assocInv Y (Z ⊗ W) X)) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W))
      (whiskerRightIso (slideAssocHexR X Y Z W) ((𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X)) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X)
      (whiskerRightIso (whiskerLeftEquivUnit Y (assocUnit Z W X)).symm (assocInv Y (Z ⊗ W) X)) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) (assocUnit Y (Z ⊗ W) X).symm ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W)
      (whiskerRightIso (whiskerRightEquivCounit (assocCounit X Y Z) W) (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)))) ≪⊗≫
    whiskerRightIso (assocCounit X (Y ⊗ Z) W) ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ≪⊗≫
    Iso.refl _

/-- **BRK-A, frame-free.** -/
theorem braidNat_assoc_symm_eq_free (X Y Z W : B) :
    (braidNat (𝟙 X) (assoc Y Z W)).symm = slideAssocFree X Y Z W := by
  unfold slideAssocFree
  rw [← slideAssoc_framed_eq]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  have h1 := whiskerLeft_conj_counit_eq (assocCounit X (Y ⊗ Z) W) (braidNat (𝟙 X) (assoc Y Z W)).inv
  have h2 := whiskerLeft_conj_counit_eq (whiskerRightEquivCounit (assocCounit X Y Z) W)
    (assoc X (Y ⊗ Z) W ◁ (braidNat (𝟙 X) (assoc Y Z W)).inv)
  have h3 := whiskerRight_conj_unit_eq (assocUnit Y (Z ⊗ W) X) (braidNat (𝟙 X) (assoc Y Z W)).inv
  have h4 := whiskerRight_conj_unit_eq (whiskerLeftEquivUnit Y (assocUnit Z W X))
    ((braidNat (𝟙 X) (assoc Y Z W)).inv ▷ assoc Y (Z ⊗ W) X)
  conv_lhs => rw [h1, Bicategory.comp_whiskerLeft (assocInv X (Y ⊗ Z) W) (assoc X (Y ⊗ Z) W), h2, h3,
    Bicategory.whiskerRight_comp (braidNat (𝟙 X) (assoc Y Z W)).inv (assoc Y (Z ⊗ W) X) (assocInv Y (Z ⊗ W) X), h4]
  bicategory

/-- The frame-free elementarised slide of `X` across `a•_{Y,Z,W}`: BRK-A′'s mate chain with `slideAssocFree` inside. -/
def slideAssocInvFree (X Y Z W : B) :
    (𝟙 X ⊗ₘ assocInv Y Z W) ≫ braid X ((Y ⊗ Z) ⊗ W) ≅ braid X (Y ⊗ (Z ⊗ W)) ≫ (assocInv Y Z W ⊗ₘ 𝟙 X) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ braid X ((Y ⊗ Z) ⊗ W)) (whiskerRightEquivUnit (assocUnit Y Z W) X) ≪⊗≫
    whiskerLeftIso (𝟙 X ⊗ₘ assocInv Y Z W) (whiskerRightIso (slideAssocFree X Y Z W) (assocInv Y Z W ⊗ₘ 𝟙 X)) ≪⊗≫
    whiskerRightIso (whiskerLeftEquivCounit X (assocCounit Y Z W)) (braid X (Y ⊗ (Z ⊗ W)) ≫ (assocInv Y Z W ⊗ₘ 𝟙 X)) ≪⊗≫
    Iso.refl _

/-- **BRK-A′, frame-free.** -/
theorem braidNat_assocInv_eq_free (X Y Z W : B) :
    braidNat (𝟙 X) (assocInv Y Z W) = slideAssocInvFree X Y Z W := by
  ext
  rw [braid_slide_assocInv_eq_mate]
  simp only [slideAssocInvFree, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    ← braidNat_assoc_symm_eq_free, Iso.symm_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
