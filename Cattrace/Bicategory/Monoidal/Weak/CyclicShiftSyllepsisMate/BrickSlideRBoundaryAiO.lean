import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideRBoundaryAiOM3

/-!
# BRK-Bᵐ(AiO), right strand — the boundary in normal form

Brick for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02; CS's fit of 2026-12-02: the twin at the
lower argument lists, beside the lower brick). The right-strand twin of SU2's `BrickSlideBoundaryAO` (md5 23670343), generic in the letters: the boundary of
a right strand passing the slide across `a•` and then the opening of the block. Every declaration is the letterwise mirror (BB's `cs/s3/gm.py`: objects reversed, `assoc ↔ assocInv`, `hexR ↔ hexS` and their variations `hexSVarFirst/Last ↔ hexRVarFirst/Last`, `hexRVar₁ ↔ hexSVar₁`, `braidNat f g ↦ braidNat gᵐ fᵐ`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`)
of SU2's declaration of the same place, statement and proof, at the same argument list (`slideBoundaryAO… ↦ slideRBoundaryAiO…`; the slides are the twins `slideRAssocInvNF`/`slideRAssocNF` of Region6f4b1ᵐ/b2ᵐ and
`slideRWhisker…FreeBreen` of Region6fT20bᵐ).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- The letterwise mirror of `slideBoundaryAO` (BrickSlideBoundaryAO), at the same arguments. -/
def slideRBoundaryAiO (X P Q T : B) :
    assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ assocInv T (X ⊗ Q) P ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P ≅
      assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) (whiskerRightIso ((tensorLeftIso₃₃ T (hexS Q P X)).symm) (assocInv T (X ⊗ Q) P ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) (whiskerRightIso ((pentRev T X Q P)) (((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ assocInv T X (Q ⊗ P)) (whiskerRightIso ((assocInvNat (braid T X) (𝟙 Q) (𝟙 P)).symm) ((assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ assocInv T X (Q ⊗ P)) (whiskerRightIso ((tensorIdRight (braid T X) Q P)) (assocInv (X ⊗ T) Q P ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X)) (whiskerRightIso ((hexS T (Q ⊗ P) X).symm) (assocInv (X ⊗ T) Q P ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X) (whiskerRightIso ((pentRev X T Q P).symm) ((assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ assocInv T Q P) ≫ assocInv X (T ⊗ Q) P) (whiskerRightIso ((whiskerRightEquivUnit ((assocCounit X T Q).symm) P).symm) (assoc X (T ⊗ Q) P)) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ assocInv T Q P)) ((assocCounit X (T ⊗ Q) P)) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X) (whiskerRightIso ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm))) (assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ assocInv T Q P))) ≪⊗≫
    whiskerRightIso (((assocUnit T (Q ⊗ P) X)).symm) (braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ assocInv T Q P)) ≪⊗≫
    whiskerRightIso (hexSVar₁ T (Q ⊗ P) X) ((𝟙 X ⊗ₘ assocInv T Q P)) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X) (whiskerRightIso (hexSVar₁TensorLeft X P Q T) (assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P))) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `slideBoundaryAONF` (BrickSlideBoundaryAO), at the same arguments. -/
def slideRBoundaryAiONF (X P Q T : B) :
    assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ assocInv T (X ⊗ Q) P ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P ≅
      assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P))) (whiskerRightIso (varSrcFirst (whiskerLeftEquivCounit T ((assocUnit X Q P).symm)) (pentRev T X Q P)) (((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P)) (whiskerRightIso ((assocInvNat (braid T X) (𝟙 Q) (𝟙 P)).symm) ((assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P)) (whiskerRightIso ((tensorIdRight (braid T X) Q P)) (assocInv (X ⊗ T) Q P ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P))) (whiskerRightIso ((varSrcFirst ((assocUnit X T (Q ⊗ P)).symm) (pentRev X T Q P).symm)) ((assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P) ≫ assocInv X (T ⊗ Q) P) (whiskerRightIso ((whiskerRightEquivUnit ((assocCounit X T Q).symm) P).symm) (assoc X (T ⊗ Q) P)) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P)) ((assocCounit X (T ⊗ Q) P)) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `slideBoundaryAO_hom_eq_NF` (BrickSlideBoundaryAO), at the same arguments. -/
theorem slideRBoundaryAiO_hom_eq_NF (X P Q T : B) :
    𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ assocInv T (X ⊗ Q) P ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((tensorLeftIso₃₃ T (hexS Q P X)).inv ▷ (assocInv T (X ⊗ Q) P ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((pentRev T X Q P).hom ▷ (((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ assocInv T X (Q ⊗ P)) ◁ ((assocInvNat (braid T X) (𝟙 Q) (𝟙 P)).inv ▷ ((assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ assocInv T X (Q ⊗ P)) ◁ ((tensorIdRight (braid T X) Q P).hom ▷ (assocInv (X ⊗ T) Q P ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X)) ◁ ((hexS T (Q ⊗ P) X).inv ▷ (assocInv (X ⊗ T) Q P ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X) ◁ ((pentRev X T Q P).inv ▷ ((assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ assocInv T Q P) ≫ assocInv X (T ⊗ Q) P) ◁ ((whiskerRightEquivUnit ((assocCounit X T Q).symm) P).inv ▷ (assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ assocInv T Q P)) ◁ ((assocCounit X (T ⊗ Q) P).hom) ⊗≫
      (assoc T (Q ⊗ P) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).hom ▷ (assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ assocInv T Q P))) ⊗≫
      (assocUnit T (Q ⊗ P) X).inv ▷ (braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ assocInv T Q P)) ⊗≫
      (hexSVar₁ T (Q ⊗ P) X).hom ▷ ((𝟙 X ⊗ₘ assocInv T Q P)) ⊗≫
      (assoc T (Q ⊗ P) X) ◁ ((hexSVar₁TensorLeft X P Q T).hom ▷ (assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P))) ⊗≫
      𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P)) =
      𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ assocInv T (X ⊗ Q) P ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P))) ◁ ((varSrcFirst (whiskerLeftEquivCounit T ((assocUnit X Q P).symm)) (pentRev T X Q P)).hom ▷ (((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P)) ◁ ((assocInvNat (braid T X) (𝟙 Q) (𝟙 P)).inv ▷ ((assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P)) ◁ ((tensorIdRight (braid T X) Q P).hom ▷ (assocInv (X ⊗ T) Q P ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P))) ◁ (((varSrcFirst ((assocUnit X T (Q ⊗ P)).symm) (pentRev X T Q P).symm)).hom ▷ ((assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P) ≫ assocInv X (T ⊗ Q) P) ◁ ((whiskerRightEquivUnit ((assocCounit X T Q).symm) P).inv ▷ (assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P)) ◁ ((assocCounit X (T ⊗ Q) P).hom) ⊗≫
      𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P)) :=
  (slideRBoundaryAiO_moves₁ X P Q T).trans ((slideRBoundaryAiO_moves₂ X P Q T).trans ((slideRBoundaryAiO_moves₃ X P Q T).trans ((slideRBoundaryAiO_moves₄ X P Q T).trans ((slideRBoundaryAiO_moves₅ X P Q T)))))

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `slideBoundaryAO_eq_NF` (BrickSlideBoundaryAO), at the same arguments. -/
theorem slideRBoundaryAiO_eq_NF (X P Q T : B) :
    slideRBoundaryAiO X P Q T = slideRBoundaryAiONF X P Q T := by
  unfold slideRBoundaryAiO slideRBoundaryAiONF
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  calc _ = 𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ assocInv T (X ⊗ Q) P ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((tensorLeftIso₃₃ T (hexS Q P X)).inv ▷ (assocInv T (X ⊗ Q) P ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((pentRev T X Q P).hom ▷ (((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ assocInv T X (Q ⊗ P)) ◁ ((assocInvNat (braid T X) (𝟙 Q) (𝟙 P)).inv ▷ ((assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ assocInv T X (Q ⊗ P)) ◁ ((tensorIdRight (braid T X) Q P).hom ▷ (assocInv (X ⊗ T) Q P ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X)) ◁ ((hexS T (Q ⊗ P) X).inv ▷ (assocInv (X ⊗ T) Q P ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X) ◁ ((pentRev X T Q P).inv ▷ ((assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ assocInv T Q P) ≫ assocInv X (T ⊗ Q) P) ◁ ((whiskerRightEquivUnit ((assocCounit X T Q).symm) P).inv ▷ (assoc X (T ⊗ Q) P)) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ assocInv T Q P)) ◁ ((assocCounit X (T ⊗ Q) P).hom) ⊗≫
        (assoc T (Q ⊗ P) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).hom ▷ (assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ assocInv T Q P))) ⊗≫
        (assocUnit T (Q ⊗ P) X).inv ▷ (braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ assocInv T Q P)) ⊗≫
        (hexSVar₁ T (Q ⊗ P) X).hom ▷ ((𝟙 X ⊗ₘ assocInv T Q P)) ⊗≫
        (assoc T (Q ⊗ P) X) ◁ ((hexSVar₁TensorLeft X P Q T).hom ▷ (assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P))) ⊗≫
        𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P)) := by bicategory
    _ = 𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ assocInv T (X ⊗ Q) P ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P))) ◁ ((varSrcFirst (whiskerLeftEquivCounit T ((assocUnit X Q P).symm)) (pentRev T X Q P)).hom ▷ (((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P)) ◁ ((assocInvNat (braid T X) (𝟙 Q) (𝟙 P)).inv ▷ ((assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P)) ◁ ((tensorIdRight (braid T X) Q P).hom ▷ (assocInv (X ⊗ T) Q P ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P))) ◁ (((varSrcFirst ((assocUnit X T (Q ⊗ P)).symm) (pentRev X T Q P).symm)).hom ▷ ((assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P) ≫ assocInv X (T ⊗ Q) P) ◁ ((whiskerRightEquivUnit ((assocCounit X T Q).symm) P).inv ▷ (assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P)) ◁ ((assocCounit X (T ⊗ Q) P).hom) ⊗≫
          𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P)) := slideRBoundaryAiO_hom_eq_NF X P Q T
    _ = _ := by bicategory

end BraidedMonoidalBicategory
end Cattrace

