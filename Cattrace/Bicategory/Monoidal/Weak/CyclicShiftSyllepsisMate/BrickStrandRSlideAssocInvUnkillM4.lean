import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandRSlideAssocInvUnkillM3
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickFrameZigzagWindows

/-!
# The un-kill through the type-A′ slide of a right strand — moves (part 4 of 4)

Brick for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02; CS's fit of 2026-12-02 for the
right-strand twins: at the lower argument lists, beside the lower brick). The right-strand twin of RB2's `BrickStrandSlideAssocUnkillM4` (md5 7cc47f5d): A right strand `X` crosses two letters; its crossing with the third is created by an un-kill, and `X` then slides across `a•_{T,Q,P}` (the
type-A′ cell `strandRSlideAssocInv X P Q T` of BrickStrandRSlideCells). The un-kill comes in nested form
`(whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis T X) Q) P)⁻¹`; by SL-Raᵐ in block form the same 2-cell is the head of the slide
`strandRSlideAssocInvHead X P Q T` (its first ten cells), the un-kill in BLOCK form `(whiskerRightEquivCounit (syllepsis T X) (Q ⊗ P))⁻¹`, the
second letter of the pair carried across the associator, and one variation of the pentagon cell `pentRev`. This module: `strandRSlideAssocInvUnkill_moves₄` (hom-level move chain on the bare window).
Every declaration is the letterwise mirror (hand BB's generic mirror `gm.py`, run from `BB3/s3/`: objects reversed, `assoc ↔ assocInv`, `assocNat ↔ assocInvNat`, `hexR ↔ hexS` with their variations, `pentagonator ↔ pentRev`, `pentVar₁/₂ X Y Z W ↦ pentVar₁/₂Mirror W Z Y X`, `tensorIdLeft ↔ tensorIdRight`, `tensorLeftIso… X e ↔ tensorRightIso… eᵐ X`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `braidNat f g ↦ braidNat gᵐ fᵐ`, `braidInterchange X Y Z W ↦ (braidInterchange W Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`)
of the lower declaration of the same place, statement and proof, at the same argument list (`strandSlide… ↦ strandRSlide…` with the letter types exchanged: `WhiskerRight ↔ WhiskerLeft`, `AssocInv ↔ Assoc`, `strandBlockOpenL/R ↦ strandRBlockOpenR/L`; `strandSlideAssocHead ↦ strandRSlideAssocInvHead`, `strandSlideAssocUnkill… ↦ strandRSlideAssocInvUnkill…` (the right strand passes `a•`); SL-La ↦ SL-Raᵐ (`whiskerRightEquivCounit_block_assocInv_eq`, mirror Region6f5cSL)).
The zigzag of `a ⊣ a•` on a one-letter window is cited from LA2's kit (`assocInv_unit_counit_window`, BrickFrameZigzagWindows), not from BrickStrandRSlideAiK
(the same rewrite rule; lead's word of 2026-12-02 11:41Z).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letterwise mirror of `strandSlideAssocUnkill_moves₄` (BrickStrandSlideAssocUnkillM4), at the same arguments. -/
theorem strandRSlideAssocInvUnkill_moves₄ (X P Q T : B) :
    𝟙 ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P)) ⊗≫
      (strandRSlideAssocInvHead X P Q T).hom ⊗≫ (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P)) ◁ ((whiskerRightEquivCounit (syllepsis T X) (Q ⊗ P)).inv ▷ (assocInv (T ⊗ X) Q P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P))) ◁ ((tensorIdRight (braid X T) Q P).inv ▷ (assocInv (T ⊗ X) Q P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P))) ◁ ((assocInvNat (braid X T) (𝟙 Q) (𝟙 P)).hom) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P))) ◁ (((varSrcFirst ((assocUnit X T (Q ⊗ P)).symm) (pentRev X T Q P).symm)).hom ▷ (((braid X T ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P) ≫ assocInv X (T ⊗ Q) P) ◁ ((assocUnit X (T ⊗ Q) P).hom ▷ ((assocInv X T Q ⊗ₘ 𝟙 P) ≫ ((braid X T ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P)) ◁ ((assocCounit X (T ⊗ Q) P).hom ▷ (assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ ((braid X T ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P))) ⊗≫
      𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P) ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ ((braid X T ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P)) =
      𝟙 ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P)) ⊗≫
      (strandRSlideAssocInvHead X P Q T).hom ⊗≫ (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P)) ◁ ((whiskerRightEquivCounit (syllepsis T X) (Q ⊗ P)).inv ▷ (assocInv (T ⊗ X) Q P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P))) ◁ ((tensorIdRight (braid X T) Q P).inv ▷ (assocInv (T ⊗ X) Q P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P))) ◁ ((assocInvNat (braid X T) (𝟙 Q) (𝟙 P)).hom) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P))) ◁ (((varSrcFirst ((assocUnit X T (Q ⊗ P)).symm) (pentRev X T Q P).symm)).hom ▷ (((braid X T ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P))) ⊗≫
      𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P) ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ ((braid X T ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P)) := by
  calc _ = 𝟙 ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P)) ⊗≫
        (strandRSlideAssocInvHead X P Q T).hom ⊗≫ (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P)) ◁ ((whiskerRightEquivCounit (syllepsis T X) (Q ⊗ P)).inv ▷ (assocInv (T ⊗ X) Q P)) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P))) ◁ ((tensorIdRight (braid X T) Q P).inv ▷ (assocInv (T ⊗ X) Q P)) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P))) ◁ ((assocInvNat (braid X T) (𝟙 Q) (𝟙 P)).hom) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P))) ◁ (((varSrcFirst ((assocUnit X T (Q ⊗ P)).symm) (pentRev X T Q P).symm)).hom ▷ (((braid X T ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P))) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P)) ◁ ((𝟙 (assocInv X (T ⊗ Q) P) ⊗≫ (assocInv X (T ⊗ Q) P) ◁ ((assocUnit X (T ⊗ Q) P).hom) ⊗≫ (assocCounit X (T ⊗ Q) P).hom ▷ (assocInv X (T ⊗ Q) P) ⊗≫ 𝟙 (assocInv X (T ⊗ Q) P)) ▷ ((assocInv X T Q ⊗ₘ 𝟙 P) ≫ ((braid X T ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P))) ⊗≫
        𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P) ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ ((braid X T ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P)) := by bicategory
    _ = _ := by
      conv_lhs => rw [Cattrace.MonoidalBicategory.assocInv_unit_counit_window X (T ⊗ Q) P]
      bicategory

end BraidedMonoidalBicategory
end Cattrace

