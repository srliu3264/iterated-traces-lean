import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4b1
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickYangBaxterTransportR
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideRBoundaryRAiK

/-!
# BRK-Bᵐ(EAi), right strand — moves (part 1)

Brick for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02; CS's fit of 2026-12-02: the twin at the
lower argument lists, beside the lower brick). The right-strand twin of SU2's `BrickSlideBoundaryEAM1` (md5 f82ad1c4), generic in the letters: the boundary of
a right strand at the closing of an open block and then the slide across `a•`. Every declaration is the letterwise mirror (BB's `cs/s3/gm.py`: objects reversed, `assoc ↔ assocInv`, `hexR ↔ hexS` and their variations `hexSVarFirst/Last ↔ hexRVarFirst/Last`, `hexRVar₁ ↔ hexSVar₁`, `braidNat f g ↦ braidNat gᵐ fᵐ`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`)
of SU2's declaration of the same place, statement and proof, at the same argument list (`slideBoundaryEA… ↦ slideRBoundaryEAi…`; the slides are the twins `slideRAssocInvNF`/`slideRAssocNF` of Region6f4b1ᵐ/b2ᵐ and
`slideRWhisker…FreeBreen` of Region6fT20bᵐ).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `slideBoundaryEA_open₁` (BrickSlideBoundaryEAM1), at the same arguments. -/
theorem slideRBoundaryEAi_open₁ (X P Q T : B) :
    𝟙 ((assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P)) ⊗≫
      (hexSVar₁TensorRight P X Q T).inv ⊗≫ 𝟙 ((braid (T ⊗ Q) X ⊗ₘ 𝟙 P)) =
      𝟙 ((assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P)) ⊗≫
      ((assoc T Q X ⊗ₘ 𝟙 P)) ◁ ((tensorRightIso₃₃ (hexS T Q X) P).inv ▷ ((assoc X T Q ⊗ₘ 𝟙 P))) ⊗≫
      (whiskerRightEquivCounit ((assocUnit T Q X).symm) P).hom ▷ ((braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P)) ⊗≫
      ((braid (T ⊗ Q) X ⊗ₘ 𝟙 P)) ◁ ((whiskerRightEquivUnit ((assocCounit X T Q).symm) P).inv) ⊗≫
      𝟙 ((braid (T ⊗ Q) X ⊗ₘ 𝟙 P)) := by
  simp only [hexSVar₁TensorRight, varSrcLast, varSrcFirst, bicategoricalIsoComp, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `slideBoundaryEA_open₂` (BrickSlideBoundaryEAM1), at the same arguments. -/
theorem slideRBoundaryEAi_open₂ (X P Q T : B) :
    𝟙 (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P) ⊗≫
      (hexSVar₁ (T ⊗ Q) P X).inv ⊗≫ 𝟙 (braid ((T ⊗ Q) ⊗ P) X) =
      𝟙 (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P) ⊗≫
      (assoc (T ⊗ Q) P X) ◁ ((hexS (T ⊗ Q) P X).inv ▷ (assoc X (T ⊗ Q) P)) ⊗≫
      (assocUnit (T ⊗ Q) P X).inv ▷ (braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P ≫ assoc X (T ⊗ Q) P) ⊗≫
      (braid ((T ⊗ Q) ⊗ P) X) ◁ ((assocCounit X (T ⊗ Q) P).hom) ⊗≫
      𝟙 (braid ((T ⊗ Q) ⊗ P) X) := by
  simp only [hexSVar₁, hexSVarFirst, varSrcLast, varSrcFirst, bicategoricalIsoComp, Iso.trans_inv, Iso.symm_inv, Iso.symm_hom, Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The letterwise mirror of `slideBoundaryEA_moves₁` (BrickSlideBoundaryEAM1), at the same arguments. -/
theorem slideRBoundaryEAi_moves₁ (X P Q T : B) :
    𝟙 ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P) ⊗≫
      ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P) ◁ ((hexSVar₁TensorRight P X Q T).inv ▷ (assoc X (T ⊗ Q) P)) ⊗≫
      ((assocInv T Q P ⊗ₘ 𝟙 X)) ◁ ((hexSVar₁ (T ⊗ Q) P X).inv) ⊗≫
      (assocUnit T (Q ⊗ P) X).hom ▷ ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ braid ((T ⊗ Q) ⊗ P) X) ⊗≫
      (assoc T (Q ⊗ P) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).inv ▷ (assocInv T (Q ⊗ P) X ≫ (assocInv T Q P ⊗ₘ 𝟙 X) ≫ braid ((T ⊗ Q) ⊗ P) X)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ (assocInv T Q P ⊗ₘ 𝟙 X) ≫ braid ((T ⊗ Q) ⊗ P) X) ◁ ((assocCounit X (T ⊗ Q) P).inv) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ (assocInv T Q P ⊗ₘ 𝟙 X) ≫ braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P) ◁ ((whiskerRightEquivUnit ((assocCounit X T Q).symm) P).hom ▷ (assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((pentRev T Q P X).hom ▷ (braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ assocInv T Q (P ⊗ X)) ◁ ((hexS (T ⊗ Q) P X).hom ▷ ((assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ assocInv T Q (P ⊗ X)) ◁ ((tensorIdLeft T Q (braid P X)).inv ▷ (assocInv (T ⊗ Q) X P ≫ (braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((assocInvNat (𝟙 T) (𝟙 Q) (braid P X)).inv ▷ (assocInv (T ⊗ Q) X P ≫ (braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X))) ◁ ((pentRev T Q X P).inv ▷ ((braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ assocInv T (Q ⊗ X) P) ◁ ((tensorRightIso₃₃ (hexS T Q X) P).hom ▷ ((assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P)) ◁ ((assocInvNat (𝟙 T) (braid Q X) (𝟙 P)).inv ▷ ((assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ assocInv T (X ⊗ Q) P ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P) =
      𝟙 ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P) ⊗≫
      ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P)) ◁ ((tensorRightIso₃₃ (hexS T Q X) P).inv ▷ ((assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P) ◁ ((whiskerRightEquivCounit ((assocUnit T Q X).symm) P).hom ▷ ((braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (braid (T ⊗ Q) X ⊗ₘ 𝟙 P)) ◁ ((whiskerRightEquivUnit ((assocCounit X T Q).symm) P).inv ▷ (assoc X (T ⊗ Q) P)) ⊗≫
      ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X) ◁ ((hexS (T ⊗ Q) P X).inv ▷ (assoc X (T ⊗ Q) P)) ⊗≫
      ((assocInv T Q P ⊗ₘ 𝟙 X)) ◁ ((assocUnit (T ⊗ Q) P X).inv ▷ (braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assocUnit T (Q ⊗ P) X).hom ▷ ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P ≫ assoc X (T ⊗ Q) P) ⊗≫
      (assoc T (Q ⊗ P) X ≫ assocInv T (Q ⊗ P) X ≫ (assocInv T Q P ⊗ₘ 𝟙 X) ≫ braid ((T ⊗ Q) ⊗ P) X) ◁ ((assocCounit X (T ⊗ Q) P).hom) ⊗≫
      (assoc T (Q ⊗ P) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).inv ▷ (assocInv T (Q ⊗ P) X ≫ (assocInv T Q P ⊗ₘ 𝟙 X) ≫ braid ((T ⊗ Q) ⊗ P) X)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ (assocInv T Q P ⊗ₘ 𝟙 X) ≫ braid ((T ⊗ Q) ⊗ P) X) ◁ ((assocCounit X (T ⊗ Q) P).inv) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ (assocInv T Q P ⊗ₘ 𝟙 X) ≫ braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P) ◁ ((whiskerRightEquivUnit ((assocCounit X T Q).symm) P).hom ▷ (assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((pentRev T Q P X).hom ▷ (braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ assocInv T Q (P ⊗ X)) ◁ ((hexS (T ⊗ Q) P X).hom ▷ ((assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ assocInv T Q (P ⊗ X)) ◁ ((tensorIdLeft T Q (braid P X)).inv ▷ (assocInv (T ⊗ Q) X P ≫ (braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((assocInvNat (𝟙 T) (𝟙 Q) (braid P X)).inv ▷ (assocInv (T ⊗ Q) X P ≫ (braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X))) ◁ ((pentRev T Q X P).inv ▷ ((braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ assocInv T (Q ⊗ X) P) ◁ ((tensorRightIso₃₃ (hexS T Q X) P).hom ▷ ((assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P)) ◁ ((assocInvNat (𝟙 T) (braid Q X) (𝟙 P)).inv ▷ ((assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ assocInv T (X ⊗ Q) P ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P) := by
  calc _ = 𝟙 ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P) ⊗≫
        ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P) ◁ ((𝟙 ((assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P)) ⊗≫ (hexSVar₁TensorRight P X Q T).inv ⊗≫ 𝟙 ((braid (T ⊗ Q) X ⊗ₘ 𝟙 P))) ▷ (assoc X (T ⊗ Q) P)) ⊗≫
        ((assocInv T Q P ⊗ₘ 𝟙 X)) ◁ ((hexSVar₁ (T ⊗ Q) P X).inv) ⊗≫
        (assocUnit T (Q ⊗ P) X).hom ▷ ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ braid ((T ⊗ Q) ⊗ P) X) ⊗≫
        (assoc T (Q ⊗ P) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).inv ▷ (assocInv T (Q ⊗ P) X ≫ (assocInv T Q P ⊗ₘ 𝟙 X) ≫ braid ((T ⊗ Q) ⊗ P) X)) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ (assocInv T Q P ⊗ₘ 𝟙 X) ≫ braid ((T ⊗ Q) ⊗ P) X) ◁ ((assocCounit X (T ⊗ Q) P).inv) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ (assocInv T Q P ⊗ₘ 𝟙 X) ≫ braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P) ◁ ((whiskerRightEquivUnit ((assocCounit X T Q).symm) P).hom ▷ (assoc X (T ⊗ Q) P)) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((pentRev T Q P X).hom ▷ (braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ assocInv T Q (P ⊗ X)) ◁ ((hexS (T ⊗ Q) P X).hom ▷ ((assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ assocInv T Q (P ⊗ X)) ◁ ((tensorIdLeft T Q (braid P X)).inv ▷ (assocInv (T ⊗ Q) X P ≫ (braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((assocInvNat (𝟙 T) (𝟙 Q) (braid P X)).inv ▷ (assocInv (T ⊗ Q) X P ≫ (braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X))) ◁ ((pentRev T Q X P).inv ▷ ((braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ assocInv T (Q ⊗ X) P) ◁ ((tensorRightIso₃₃ (hexS T Q X) P).hom ▷ ((assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P)) ◁ ((assocInvNat (𝟙 T) (braid Q X) (𝟙 P)).inv ▷ ((assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
        𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ assocInv T (X ⊗ Q) P ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P) := by bicategory
    _ = 𝟙 ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P) ⊗≫
          ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P)) ◁ ((tensorRightIso₃₃ (hexS T Q X) P).inv ▷ ((assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P) ◁ ((whiskerRightEquivCounit ((assocUnit T Q X).symm) P).hom ▷ ((braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (braid (T ⊗ Q) X ⊗ₘ 𝟙 P)) ◁ ((whiskerRightEquivUnit ((assocCounit X T Q).symm) P).inv ▷ (assoc X (T ⊗ Q) P)) ⊗≫
          ((assocInv T Q P ⊗ₘ 𝟙 X)) ◁ ((𝟙 (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P) ⊗≫ (hexSVar₁ (T ⊗ Q) P X).inv ⊗≫ 𝟙 (braid ((T ⊗ Q) ⊗ P) X))) ⊗≫
          (assocUnit T (Q ⊗ P) X).hom ▷ ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ braid ((T ⊗ Q) ⊗ P) X) ⊗≫
          (assoc T (Q ⊗ P) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).inv ▷ (assocInv T (Q ⊗ P) X ≫ (assocInv T Q P ⊗ₘ 𝟙 X) ≫ braid ((T ⊗ Q) ⊗ P) X)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ (assocInv T Q P ⊗ₘ 𝟙 X) ≫ braid ((T ⊗ Q) ⊗ P) X) ◁ ((assocCounit X (T ⊗ Q) P).inv) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ (assocInv T Q P ⊗ₘ 𝟙 X) ≫ braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P) ◁ ((whiskerRightEquivUnit ((assocCounit X T Q).symm) P).hom ▷ (assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((pentRev T Q P X).hom ▷ (braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ assocInv T Q (P ⊗ X)) ◁ ((hexS (T ⊗ Q) P X).hom ▷ ((assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ assocInv T Q (P ⊗ X)) ◁ ((tensorIdLeft T Q (braid P X)).inv ▷ (assocInv (T ⊗ Q) X P ≫ (braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((assocInvNat (𝟙 T) (𝟙 Q) (braid P X)).inv ▷ (assocInv (T ⊗ Q) X P ≫ (braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X))) ◁ ((pentRev T Q X P).inv ▷ ((braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ assocInv T (Q ⊗ X) P) ◁ ((tensorRightIso₃₃ (hexS T Q X) P).hom ▷ ((assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P)) ◁ ((assocInvNat (𝟙 T) (braid Q X) (𝟙 P)).inv ▷ ((assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ assocInv T (X ⊗ Q) P ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P) := by
      conv_lhs => rw [slideRBoundaryEAi_open₁ X P Q T]
      bicategory
    _ = 𝟙 ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P) ⊗≫
          ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P)) ◁ ((tensorRightIso₃₃ (hexS T Q X) P).inv ▷ ((assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P) ◁ ((whiskerRightEquivCounit ((assocUnit T Q X).symm) P).hom ▷ ((braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (braid (T ⊗ Q) X ⊗ₘ 𝟙 P)) ◁ ((whiskerRightEquivUnit ((assocCounit X T Q).symm) P).inv ▷ (assoc X (T ⊗ Q) P)) ⊗≫
          ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X) ◁ ((hexS (T ⊗ Q) P X).inv ▷ (assoc X (T ⊗ Q) P)) ⊗≫
          ((assocInv T Q P ⊗ₘ 𝟙 X)) ◁ ((assocUnit (T ⊗ Q) P X).inv ▷ (braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (_ ◁ (assocCounit X (T ⊗ Q) P).hom ≫ (assocUnit T (Q ⊗ P) X).hom ▷ ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ braid ((T ⊗ Q) ⊗ P) X) ▷ _) ⊗≫
          (assoc T (Q ⊗ P) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).inv ▷ (assocInv T (Q ⊗ P) X ≫ (assocInv T Q P ⊗ₘ 𝟙 X) ≫ braid ((T ⊗ Q) ⊗ P) X)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ (assocInv T Q P ⊗ₘ 𝟙 X) ≫ braid ((T ⊗ Q) ⊗ P) X) ◁ ((assocCounit X (T ⊗ Q) P).inv) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ (assocInv T Q P ⊗ₘ 𝟙 X) ≫ braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P) ◁ ((whiskerRightEquivUnit ((assocCounit X T Q).symm) P).hom ▷ (assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((pentRev T Q P X).hom ▷ (braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ assocInv T Q (P ⊗ X)) ◁ ((hexS (T ⊗ Q) P X).hom ▷ ((assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ assocInv T Q (P ⊗ X)) ◁ ((tensorIdLeft T Q (braid P X)).inv ▷ (assocInv (T ⊗ Q) X P ≫ (braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((assocInvNat (𝟙 T) (𝟙 Q) (braid P X)).inv ▷ (assocInv (T ⊗ Q) X P ≫ (braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X))) ◁ ((pentRev T Q X P).inv ▷ ((braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ assocInv T (Q ⊗ X) P) ◁ ((tensorRightIso₃₃ (hexS T Q X) P).hom ▷ ((assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P)) ◁ ((assocInvNat (𝟙 T) (braid Q X) (𝟙 P)).inv ▷ ((assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ assocInv T (X ⊗ Q) P ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P) := by
      conv_lhs => rw [slideRBoundaryEAi_open₂ X P Q T]
      bicategory
    _ = _ := by
      conv_lhs => rw [whisker_exchange]
      bicategory

/-- The letterwise mirror of `slideBoundaryEA_moves₂` (BrickSlideBoundaryEAM1), at the same arguments. -/
theorem slideRBoundaryEAi_moves₂ (X P Q T : B) :
    𝟙 ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P) ⊗≫
      ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P)) ◁ ((tensorRightIso₃₃ (hexS T Q X) P).inv ▷ ((assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P) ◁ ((whiskerRightEquivCounit ((assocUnit T Q X).symm) P).hom ▷ ((braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (braid (T ⊗ Q) X ⊗ₘ 𝟙 P)) ◁ ((whiskerRightEquivUnit ((assocCounit X T Q).symm) P).inv ▷ (assoc X (T ⊗ Q) P)) ⊗≫
      ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X) ◁ ((hexS (T ⊗ Q) P X).inv ▷ (assoc X (T ⊗ Q) P)) ⊗≫
      ((assocInv T Q P ⊗ₘ 𝟙 X)) ◁ ((assocUnit (T ⊗ Q) P X).inv ▷ (braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assocUnit T (Q ⊗ P) X).hom ▷ ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P ≫ assoc X (T ⊗ Q) P) ⊗≫
      (assoc T (Q ⊗ P) X ≫ assocInv T (Q ⊗ P) X ≫ (assocInv T Q P ⊗ₘ 𝟙 X) ≫ braid ((T ⊗ Q) ⊗ P) X) ◁ ((assocCounit X (T ⊗ Q) P).hom) ⊗≫
      (assoc T (Q ⊗ P) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).inv ▷ (assocInv T (Q ⊗ P) X ≫ (assocInv T Q P ⊗ₘ 𝟙 X) ≫ braid ((T ⊗ Q) ⊗ P) X)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ (assocInv T Q P ⊗ₘ 𝟙 X) ≫ braid ((T ⊗ Q) ⊗ P) X) ◁ ((assocCounit X (T ⊗ Q) P).inv) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ (assocInv T Q P ⊗ₘ 𝟙 X) ≫ braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P) ◁ ((whiskerRightEquivUnit ((assocCounit X T Q).symm) P).hom ▷ (assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((pentRev T Q P X).hom ▷ (braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ assocInv T Q (P ⊗ X)) ◁ ((hexS (T ⊗ Q) P X).hom ▷ ((assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ assocInv T Q (P ⊗ X)) ◁ ((tensorIdLeft T Q (braid P X)).inv ▷ (assocInv (T ⊗ Q) X P ≫ (braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((assocInvNat (𝟙 T) (𝟙 Q) (braid P X)).inv ▷ (assocInv (T ⊗ Q) X P ≫ (braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X))) ◁ ((pentRev T Q X P).inv ▷ ((braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ assocInv T (Q ⊗ X) P) ◁ ((tensorRightIso₃₃ (hexS T Q X) P).hom ▷ ((assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P)) ◁ ((assocInvNat (𝟙 T) (braid Q X) (𝟙 P)).inv ▷ ((assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ assocInv T (X ⊗ Q) P ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P) =
      𝟙 ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P) ⊗≫
      ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P)) ◁ ((tensorRightIso₃₃ (hexS T Q X) P).inv ▷ ((assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P) ◁ ((whiskerRightEquivCounit ((assocUnit T Q X).symm) P).hom ▷ ((braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X) ◁ ((hexS (T ⊗ Q) P X).inv ▷ ((assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      ((assocInv T Q P ⊗ₘ 𝟙 X)) ◁ ((assocUnit (T ⊗ Q) P X).inv ▷ (braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assocUnit T (Q ⊗ P) X).hom ▷ ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P) ⊗≫
      (assoc T (Q ⊗ P) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).inv ▷ (assocInv T (Q ⊗ P) X ≫ (assocInv T Q P ⊗ₘ 𝟙 X) ≫ braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ (assocInv T Q P ⊗ₘ 𝟙 X) ≫ braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P) ◁ ((whiskerRightEquivUnit ((assocCounit X T Q).symm) P).inv ▷ (assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ (assocInv T Q P ⊗ₘ 𝟙 X) ≫ braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P) ◁ ((whiskerRightEquivUnit ((assocCounit X T Q).symm) P).hom ▷ (assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((pentRev T Q P X).hom ▷ (braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ assocInv T Q (P ⊗ X)) ◁ ((hexS (T ⊗ Q) P X).hom ▷ ((assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ assocInv T Q (P ⊗ X)) ◁ ((tensorIdLeft T Q (braid P X)).inv ▷ (assocInv (T ⊗ Q) X P ≫ (braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((assocInvNat (𝟙 T) (𝟙 Q) (braid P X)).inv ▷ (assocInv (T ⊗ Q) X P ≫ (braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X))) ◁ ((pentRev T Q X P).inv ▷ ((braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ assocInv T (Q ⊗ X) P) ◁ ((tensorRightIso₃₃ (hexS T Q X) P).hom ▷ ((assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P)) ◁ ((assocInvNat (𝟙 T) (braid Q X) (𝟙 P)).inv ▷ ((assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
      𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ assocInv T (X ⊗ Q) P ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P) := by
  calc _ = 𝟙 ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P) ⊗≫
        ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P)) ◁ ((tensorRightIso₃₃ (hexS T Q X) P).inv ▷ ((assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
        ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P) ◁ ((whiskerRightEquivCounit ((assocUnit T Q X).symm) P).hom ▷ ((braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
        ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (braid (T ⊗ Q) X ⊗ₘ 𝟙 P)) ◁ ((whiskerRightEquivUnit ((assocCounit X T Q).symm) P).inv ▷ (assoc X (T ⊗ Q) P)) ⊗≫
        ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X) ◁ ((hexS (T ⊗ Q) P X).inv ▷ (assoc X (T ⊗ Q) P)) ⊗≫
        ((assocInv T Q P ⊗ₘ 𝟙 X)) ◁ ((assocUnit (T ⊗ Q) P X).inv ▷ (braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P ≫ assoc X (T ⊗ Q) P)) ⊗≫
        (assocUnit T (Q ⊗ P) X).hom ▷ ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P ≫ assoc X (T ⊗ Q) P) ⊗≫
        (assoc T (Q ⊗ P) X) ◁ ((_ ◁ (assocCounit X (T ⊗ Q) P).hom ≫ (whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).inv ▷ (assocInv T (Q ⊗ P) X ≫ (assocInv T Q P ⊗ₘ 𝟙 X) ≫ braid ((T ⊗ Q) ⊗ P) X) ▷ _)) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ (assocInv T Q P ⊗ₘ 𝟙 X) ≫ braid ((T ⊗ Q) ⊗ P) X) ◁ ((assocCounit X (T ⊗ Q) P).inv) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ (assocInv T Q P ⊗ₘ 𝟙 X) ≫ braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P) ◁ ((whiskerRightEquivUnit ((assocCounit X T Q).symm) P).hom ▷ (assoc X (T ⊗ Q) P)) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((pentRev T Q P X).hom ▷ (braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ assocInv T Q (P ⊗ X)) ◁ ((hexS (T ⊗ Q) P X).hom ▷ ((assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ assocInv T Q (P ⊗ X)) ◁ ((tensorIdLeft T Q (braid P X)).inv ▷ (assocInv (T ⊗ Q) X P ≫ (braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((assocInvNat (𝟙 T) (𝟙 Q) (braid P X)).inv ▷ (assocInv (T ⊗ Q) X P ≫ (braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X))) ◁ ((pentRev T Q X P).inv ▷ ((braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ assocInv T (Q ⊗ X) P) ◁ ((tensorRightIso₃₃ (hexS T Q X) P).hom ▷ ((assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P)) ◁ ((assocInvNat (𝟙 T) (braid Q X) (𝟙 P)).inv ▷ ((assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
        𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ assocInv T (X ⊗ Q) P ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P) := by bicategory
    _ = 𝟙 ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P) ⊗≫
          ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P)) ◁ ((tensorRightIso₃₃ (hexS T Q X) P).inv ▷ ((assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P) ◁ ((whiskerRightEquivCounit ((assocUnit T Q X).symm) P).hom ▷ ((braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (braid (T ⊗ Q) X ⊗ₘ 𝟙 P)) ◁ ((whiskerRightEquivUnit ((assocCounit X T Q).symm) P).inv ▷ (assoc X (T ⊗ Q) P)) ⊗≫
          ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X) ◁ ((hexS (T ⊗ Q) P X).inv ▷ (assoc X (T ⊗ Q) P)) ⊗≫
          ((assocInv T Q P ⊗ₘ 𝟙 X)) ◁ ((assocUnit (T ⊗ Q) P X).inv ▷ (braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assocUnit T (Q ⊗ P) X).hom ▷ ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P ≫ assoc X (T ⊗ Q) P) ⊗≫
          (assoc T (Q ⊗ P) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).inv ▷ (assocInv T (Q ⊗ P) X ≫ (assocInv T Q P ⊗ₘ 𝟙 X) ≫ braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ (assocInv T Q P ⊗ₘ 𝟙 X) ≫ braid ((T ⊗ Q) ⊗ P) X) ◁ (((assocCounit X (T ⊗ Q) P).hom ≫ (assocCounit X (T ⊗ Q) P).inv)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ (assocInv T Q P ⊗ₘ 𝟙 X) ≫ braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P) ◁ ((whiskerRightEquivUnit ((assocCounit X T Q).symm) P).hom ▷ (assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((pentRev T Q P X).hom ▷ (braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ assocInv T Q (P ⊗ X)) ◁ ((hexS (T ⊗ Q) P X).hom ▷ ((assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ assocInv T Q (P ⊗ X)) ◁ ((tensorIdLeft T Q (braid P X)).inv ▷ (assocInv (T ⊗ Q) X P ≫ (braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((assocInvNat (𝟙 T) (𝟙 Q) (braid P X)).inv ▷ (assocInv (T ⊗ Q) X P ≫ (braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X))) ◁ ((pentRev T Q X P).inv ▷ ((braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ assocInv T (Q ⊗ X) P) ◁ ((tensorRightIso₃₃ (hexS T Q X) P).hom ▷ ((assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P)) ◁ ((assocInvNat (𝟙 T) (braid Q X) (𝟙 P)).inv ▷ ((assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ assocInv T (X ⊗ Q) P ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P) := by
      conv_lhs => rw [whisker_exchange]
      bicategory
    _ = 𝟙 ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P) ⊗≫
          ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P)) ◁ ((tensorRightIso₃₃ (hexS T Q X) P).inv ▷ ((assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P) ◁ ((whiskerRightEquivCounit ((assocUnit T Q X).symm) P).hom ▷ ((braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (_ ◁ (whiskerRightEquivUnit ((assocCounit X T Q).symm) P).inv ≫ (𝟙 ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (braid (T ⊗ Q) X ⊗ₘ 𝟙 P)) ⊗≫ ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X) ◁ ((hexS (T ⊗ Q) P X).inv) ⊗≫ ((assocInv T Q P ⊗ₘ 𝟙 X)) ◁ ((assocUnit (T ⊗ Q) P X).inv ▷ (braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P)) ⊗≫ (assocUnit T (Q ⊗ P) X).hom ▷ ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P) ⊗≫ (assoc T (Q ⊗ P) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).inv ▷ (assocInv T (Q ⊗ P) X ≫ (assocInv T Q P ⊗ₘ 𝟙 X) ≫ braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P)) ⊗≫ 𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ (assocInv T Q P ⊗ₘ 𝟙 X) ≫ braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P)) ▷ _) ▷ (assoc X (T ⊗ Q) P) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≫ (assocInv T Q P ⊗ₘ 𝟙 X) ≫ braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P) ◁ ((whiskerRightEquivUnit ((assocCounit X T Q).symm) P).hom ▷ (assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((pentRev T Q P X).hom ▷ (braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ assocInv T Q (P ⊗ X)) ◁ ((hexS (T ⊗ Q) P X).hom ▷ ((assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ assocInv T Q (P ⊗ X)) ◁ ((tensorIdLeft T Q (braid P X)).inv ▷ (assocInv (T ⊗ Q) X P ≫ (braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((assocInvNat (𝟙 T) (𝟙 Q) (braid P X)).inv ▷ (assocInv (T ⊗ Q) X P ≫ (braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X))) ◁ ((pentRev T Q X P).inv ▷ ((braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ assocInv T (Q ⊗ X) P) ◁ ((tensorRightIso₃₃ (hexS T Q X) P).hom ▷ ((assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P)) ◁ ((assocInvNat (𝟙 T) (braid Q X) (𝟙 P)).inv ▷ ((assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ⊗≫
          𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ assocInv T (X ⊗ Q) P ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P) := by
      conv_lhs => rw [Iso.hom_inv_id]
      bicategory
    _ = _ := by
      conv_lhs => rw [whisker_exchange]
      bicategory

end BraidedMonoidalBicategory
end Cattrace

