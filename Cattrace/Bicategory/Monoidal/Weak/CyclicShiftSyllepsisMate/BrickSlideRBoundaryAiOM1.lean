import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4b1
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickYangBaxterTransportR
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4b5k

/-!
# BRK-Bᵐ(AiO), right strand — moves (part 1)

Brick for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02; CS's fit of 2026-12-02: the twin at the
lower argument lists, beside the lower brick). The right-strand twin of SU2's `BrickSlideBoundaryAOM1` (md5 fd887636), generic in the letters: the boundary of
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

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `slideBoundaryAO_open₁` (BrickSlideBoundaryAOM1), at the same arguments. -/
theorem slideRBoundaryAiO_open₁ (X P Q T : B) :
    𝟙 (braid (T ⊗ (Q ⊗ P)) X) ⊗≫ (hexSVar₁ T (Q ⊗ P) X).hom ⊗≫
      𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P)) =
      𝟙 (braid (T ⊗ (Q ⊗ P)) X) ⊗≫ (braid (T ⊗ (Q ⊗ P)) X) ◁ ((assocCounit X T (Q ⊗ P)).inv) ⊗≫
      (assocUnit T (Q ⊗ P) X).hom ▷ (braid (T ⊗ (Q ⊗ P)) X ≫ assocInv X T (Q ⊗ P) ≫ assoc X T (Q ⊗ P)) ⊗≫
      (assoc T (Q ⊗ P) X) ◁ ((hexS T (Q ⊗ P) X).hom ▷ (assoc X T (Q ⊗ P))) ⊗≫
      𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P)) := by
  simp only [hexSVar₁, hexSVarFirst, varSrcLast, varSrcFirst, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `slideBoundaryAO_open₂` (BrickSlideBoundaryAOM1), at the same arguments. -/
theorem slideRBoundaryAiO_open₂ (X P Q T : B) :
    𝟙 ((𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ⊗≫ (hexSVar₁TensorLeft X P Q T).hom ⊗≫
      𝟙 ((𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P)) =
      𝟙 ((𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ⊗≫ ((𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X Q P).symm)).hom) ⊗≫
      (whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).inv ▷ ((𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ assoc X Q P)) ⊗≫
      ((𝟙 T ⊗ₘ assoc Q P X)) ◁ ((tensorLeftIso₃₃ T (hexS Q P X)).hom ▷ ((𝟙 T ⊗ₘ assoc X Q P))) ⊗≫
      𝟙 ((𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P)) := by
  simp only [hexSVar₁TensorLeft, varSrcLast, varSrcFirst, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The letterwise mirror of `slideBoundaryAO_moves₁` (BrickSlideBoundaryAOM1), at the same arguments. -/
theorem slideRBoundaryAiO_moves₁ (X P Q T : B) :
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
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((tensorLeftIso₃₃ T (hexS Q P X)).inv ▷ (assocInv T (X ⊗ Q) P ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((pentRev T X Q P).hom ▷ (((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ assocInv T X (Q ⊗ P)) ◁ ((assocInvNat (braid T X) (𝟙 Q) (𝟙 P)).inv ▷ ((assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ assocInv T X (Q ⊗ P)) ◁ ((tensorIdRight (braid T X) Q P).hom ▷ (assocInv (X ⊗ T) Q P ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X)) ◁ ((hexS T (Q ⊗ P) X).inv ▷ (assocInv (X ⊗ T) Q P ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X) ◁ ((pentRev X T Q P).inv ▷ ((assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ assocInv T Q P) ≫ assocInv X (T ⊗ Q) P) ◁ ((whiskerRightEquivUnit ((assocCounit X T Q).symm) P).inv ▷ (assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ assocInv T Q P)) ◁ ((assocCounit X (T ⊗ Q) P).hom) ⊗≫
      (assoc T (Q ⊗ P) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).hom ▷ (assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ assocInv T Q P))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X) ◁ ((assocCounit X T (Q ⊗ P)).inv ▷ ((𝟙 X ⊗ₘ assocInv T Q P))) ⊗≫
      (assocUnit T (Q ⊗ P) X).inv ▷ (braid (T ⊗ (Q ⊗ P)) X ≫ assocInv X T (Q ⊗ P) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P)) ⊗≫
      (assocUnit T (Q ⊗ P) X).hom ▷ (braid (T ⊗ (Q ⊗ P)) X ≫ assocInv X T (Q ⊗ P) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P)) ⊗≫
      (assoc T (Q ⊗ P) X) ◁ ((hexS T (Q ⊗ P) X).hom ▷ (assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X Q P).symm)).hom ▷ (assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P))) ⊗≫
      (assoc T (Q ⊗ P) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).inv ▷ ((𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((tensorLeftIso₃₃ T (hexS Q P X)).hom ▷ ((𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P))) ⊗≫
      𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P)) := by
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
        (𝟙 (braid (T ⊗ (Q ⊗ P)) X) ⊗≫ (hexSVar₁ T (Q ⊗ P) X).hom ⊗≫
        𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P))) ▷ ((𝟙 X ⊗ₘ assocInv T Q P)) ⊗≫
        (assoc T (Q ⊗ P) X) ◁ ((hexSVar₁TensorLeft X P Q T).hom ▷ (assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P))) ⊗≫
        𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P)) := by bicategory
    _ = 𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ assocInv T (X ⊗ Q) P ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P) ⊗≫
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
          (braid (T ⊗ (Q ⊗ P)) X) ◁ ((assocCounit X T (Q ⊗ P)).inv ▷ ((𝟙 X ⊗ₘ assocInv T Q P))) ⊗≫
          (assocUnit T (Q ⊗ P) X).hom ▷ (braid (T ⊗ (Q ⊗ P)) X ≫ assocInv X T (Q ⊗ P) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P)) ⊗≫
          (assoc T (Q ⊗ P) X) ◁ ((hexS T (Q ⊗ P) X).hom ▷ (assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P))) ⊗≫
          (assoc T (Q ⊗ P) X) ◁ ((𝟙 ((𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ⊗≫ (hexSVar₁TensorLeft X P Q T).hom ⊗≫ 𝟙 ((𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P))) ▷ (assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P))) ⊗≫
          𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P)) := by
      conv_lhs => rw [slideRBoundaryAiO_open₁ X P Q T]
      bicategory
    _ = 𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ assocInv T (X ⊗ Q) P ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((tensorLeftIso₃₃ T (hexS Q P X)).inv ▷ (assocInv T (X ⊗ Q) P ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((pentRev T X Q P).hom ▷ (((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ assocInv T X (Q ⊗ P)) ◁ ((assocInvNat (braid T X) (𝟙 Q) (𝟙 P)).inv ▷ ((assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ assocInv T X (Q ⊗ P)) ◁ ((tensorIdRight (braid T X) Q P).hom ▷ (assocInv (X ⊗ T) Q P ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X)) ◁ ((hexS T (Q ⊗ P) X).inv ▷ (assocInv (X ⊗ T) Q P ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X) ◁ ((pentRev X T Q P).inv ▷ ((assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ assocInv T Q P) ≫ assocInv X (T ⊗ Q) P) ◁ ((whiskerRightEquivUnit ((assocCounit X T Q).symm) P).inv ▷ (assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ assocInv T Q P)) ◁ ((assocCounit X (T ⊗ Q) P).hom) ⊗≫
          (assoc T (Q ⊗ P) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).hom ▷ (assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ assocInv T Q P))) ⊗≫
          ((assocUnit T (Q ⊗ P) X).inv ▷ (braid (T ⊗ (Q ⊗ P)) X) ▷ _ ≫ _ ◁ (assocCounit X T (Q ⊗ P)).inv) ▷ ((𝟙 X ⊗ₘ assocInv T Q P)) ⊗≫
          (assocUnit T (Q ⊗ P) X).hom ▷ (braid (T ⊗ (Q ⊗ P)) X ≫ assocInv X T (Q ⊗ P) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P)) ⊗≫
          (assoc T (Q ⊗ P) X) ◁ ((hexS T (Q ⊗ P) X).hom ▷ (assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X Q P).symm)).hom ▷ (assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P))) ⊗≫
          (assoc T (Q ⊗ P) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).inv ▷ ((𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((tensorLeftIso₃₃ T (hexS Q P X)).hom ▷ ((𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P))) ⊗≫
          𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P)) := by
      conv_lhs => rw [slideRBoundaryAiO_open₂ X P Q T]
      bicategory
    _ = _ := by
      conv_lhs => rw [← whisker_exchange]
      bicategory

/-- The letterwise mirror of `slideBoundaryAO_moves₂` (BrickSlideBoundaryAOM1), at the same arguments. -/
theorem slideRBoundaryAiO_moves₂ (X P Q T : B) :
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
      (assoc T (Q ⊗ P) X ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X) ◁ ((assocCounit X T (Q ⊗ P)).inv ▷ ((𝟙 X ⊗ₘ assocInv T Q P))) ⊗≫
      (assocUnit T (Q ⊗ P) X).inv ▷ (braid (T ⊗ (Q ⊗ P)) X ≫ assocInv X T (Q ⊗ P) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P)) ⊗≫
      (assocUnit T (Q ⊗ P) X).hom ▷ (braid (T ⊗ (Q ⊗ P)) X ≫ assocInv X T (Q ⊗ P) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P)) ⊗≫
      (assoc T (Q ⊗ P) X) ◁ ((hexS T (Q ⊗ P) X).hom ▷ (assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X Q P).symm)).hom ▷ (assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P))) ⊗≫
      (assoc T (Q ⊗ P) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).inv ▷ ((𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((tensorLeftIso₃₃ T (hexS Q P X)).hom ▷ ((𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P))) ⊗≫
      𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P)) =
      𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ assocInv T (X ⊗ Q) P ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((tensorLeftIso₃₃ T (hexS Q P X)).inv ▷ (assocInv T (X ⊗ Q) P ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((pentRev T X Q P).hom ▷ (((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ assocInv T X (Q ⊗ P)) ◁ ((assocInvNat (braid T X) (𝟙 Q) (𝟙 P)).inv ▷ ((assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ assocInv T X (Q ⊗ P)) ◁ ((tensorIdRight (braid T X) Q P).hom ▷ (assocInv (X ⊗ T) Q P ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X)) ◁ ((hexS T (Q ⊗ P) X).inv ▷ (assocInv (X ⊗ T) Q P ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X) ◁ ((pentRev X T Q P).inv ▷ ((assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ assocInv T Q P) ≫ assocInv X (T ⊗ Q) P) ◁ ((whiskerRightEquivUnit ((assocCounit X T Q).symm) P).inv ▷ (assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ assocInv T Q P)) ◁ ((assocCounit X (T ⊗ Q) P).hom) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X) ◁ ((assocCounit X T (Q ⊗ P)).inv ▷ ((𝟙 X ⊗ₘ assocInv T Q P))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X)) ◁ ((hexS T (Q ⊗ P) X).hom ▷ (assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X Q P).symm)).hom ▷ (assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((tensorLeftIso₃₃ T (hexS Q P X)).hom ▷ ((𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P))) ⊗≫
      𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P)) := by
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
        (assoc T (Q ⊗ P) X ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X) ◁ ((assocCounit X T (Q ⊗ P)).inv ▷ ((𝟙 X ⊗ₘ assocInv T Q P))) ⊗≫
        ((assocUnit T (Q ⊗ P) X).inv ≫ (assocUnit T (Q ⊗ P) X).hom) ▷ (braid (T ⊗ (Q ⊗ P)) X ≫ assocInv X T (Q ⊗ P) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P)) ⊗≫
        (assoc T (Q ⊗ P) X) ◁ ((hexS T (Q ⊗ P) X).hom ▷ (assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P))) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X Q P).symm)).hom ▷ (assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P))) ⊗≫
        (assoc T (Q ⊗ P) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).inv ▷ ((𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P))) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((tensorLeftIso₃₃ T (hexS Q P X)).hom ▷ ((𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P))) ⊗≫
        𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P)) := by bicategory
    _ = 𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ assocInv T (X ⊗ Q) P ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((tensorLeftIso₃₃ T (hexS Q P X)).inv ▷ (assocInv T (X ⊗ Q) P ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((pentRev T X Q P).hom ▷ (((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ assocInv T X (Q ⊗ P)) ◁ ((assocInvNat (braid T X) (𝟙 Q) (𝟙 P)).inv ▷ ((assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ assocInv T X (Q ⊗ P)) ◁ ((tensorIdRight (braid T X) Q P).hom ▷ (assocInv (X ⊗ T) Q P ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X)) ◁ ((hexS T (Q ⊗ P) X).inv ▷ (assocInv (X ⊗ T) Q P ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X) ◁ ((pentRev X T Q P).inv ▷ ((assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ assocInv T Q P) ≫ assocInv X (T ⊗ Q) P) ◁ ((whiskerRightEquivUnit ((assocCounit X T Q).symm) P).inv ▷ (assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ assocInv T Q P)) ◁ ((assocCounit X (T ⊗ Q) P).hom) ⊗≫
          (assoc T (Q ⊗ P) X) ◁ (((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).hom ▷ _ ≫ _ ◁ (𝟙 (assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X) ⊗≫ (assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X) ◁ ((assocCounit X T (Q ⊗ P)).inv) ⊗≫ (hexS T (Q ⊗ P) X).hom ▷ (assoc X T (Q ⊗ P)) ⊗≫ ((𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X Q P).symm)).hom ▷ (assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P))) ⊗≫ 𝟙 ((𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P)))) ▷ ((𝟙 X ⊗ₘ assocInv T Q P))) ⊗≫
          (assoc T (Q ⊗ P) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).inv ▷ ((𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((tensorLeftIso₃₃ T (hexS Q P X)).hom ▷ ((𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P))) ⊗≫
          𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P)) := by
      conv_lhs => rw [Iso.inv_hom_id]
      bicategory
    _ = 𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ assocInv T (X ⊗ Q) P ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((tensorLeftIso₃₃ T (hexS Q P X)).inv ▷ (assocInv T (X ⊗ Q) P ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((pentRev T X Q P).hom ▷ (((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ assocInv T X (Q ⊗ P)) ◁ ((assocInvNat (braid T X) (𝟙 Q) (𝟙 P)).inv ▷ ((assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ assocInv T X (Q ⊗ P)) ◁ ((tensorIdRight (braid T X) Q P).hom ▷ (assocInv (X ⊗ T) Q P ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X)) ◁ ((hexS T (Q ⊗ P) X).inv ▷ (assocInv (X ⊗ T) Q P ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X) ◁ ((pentRev X T Q P).inv ▷ ((assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ assocInv T Q P) ≫ assocInv X (T ⊗ Q) P) ◁ ((whiskerRightEquivUnit ((assocCounit X T Q).symm) P).inv ▷ (assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ assocInv T Q P)) ◁ ((assocCounit X (T ⊗ Q) P).hom) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X) ◁ ((assocCounit X T (Q ⊗ P)).inv ▷ ((𝟙 X ⊗ₘ assocInv T Q P))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X)) ◁ ((hexS T (Q ⊗ P) X).hom ▷ (assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X Q P).symm)).hom ▷ (assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P))) ⊗≫
          (assoc T (Q ⊗ P) X) ◁ (((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).hom ≫ (whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).inv) ▷ ((𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((tensorLeftIso₃₃ T (hexS Q P X)).hom ▷ ((𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P))) ⊗≫
          𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P)) := by
      conv_lhs => rw [← whisker_exchange]
      bicategory
    _ = _ := by
      conv_lhs => rw [Iso.hom_inv_id]
      bicategory

end BraidedMonoidalBicategory
end Cattrace

