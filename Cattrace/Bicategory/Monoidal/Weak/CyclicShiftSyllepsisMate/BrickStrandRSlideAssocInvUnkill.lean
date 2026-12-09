import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandRSlideAssocInvUnkillM4

/-!
# The un-kill through the type-A′ slide of a right strand: the nested form is the block form

Brick for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02; CS's fit of 2026-12-02 for the
right-strand twins: at the lower argument lists, beside the lower brick). The right-strand twin of RB2's `BrickStrandSlideAssocUnkill` (md5 60133ab1): A right strand `X` crosses two letters; its crossing with the third is created by an un-kill, and `X` then slides across `a•_{T,Q,P}` (the
type-A′ cell `strandRSlideAssocInv X P Q T` of BrickStrandRSlideCells). The un-kill comes in nested form
`(whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis T X) Q) P)⁻¹`; by SL-Raᵐ in block form the same 2-cell is the head of the slide
`strandRSlideAssocInvHead X P Q T` (its first ten cells), the un-kill in BLOCK form `(whiskerRightEquivCounit (syllepsis T X) (Q ⊗ P))⁻¹`, the
second letter of the pair carried across the associator, and one variation of the pentagon cell `pentRev`. `strandRSlideAssocInvUnkill X P Q T` (nested form), `strandRSlideAssocInvUnkillBlock X P Q T` (block form),
`strandRSlideAssocInvUnkill_hom_eq_Block` (the equation of 2-cells on the bare window) and `strandRSlideAssocInvUnkill_eq_Block`.
Every declaration is the letterwise mirror (hand BB's generic mirror `gm.py`, run from `BB3/s3/`: objects reversed, `assoc ↔ assocInv`, `assocNat ↔ assocInvNat`, `hexR ↔ hexS` with their variations, `pentagonator ↔ pentRev`, `pentVar₁/₂ X Y Z W ↦ pentVar₁/₂Mirror W Z Y X`, `tensorIdLeft ↔ tensorIdRight`, `tensorLeftIso… X e ↔ tensorRightIso… eᵐ X`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `braidNat f g ↦ braidNat gᵐ fᵐ`, `braidInterchange X Y Z W ↦ (braidInterchange W Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`)
of the lower declaration of the same place, statement and proof, at the same argument list (`strandSlide… ↦ strandRSlide…` with the letter types exchanged: `WhiskerRight ↔ WhiskerLeft`, `AssocInv ↔ Assoc`, `strandBlockOpenL/R ↦ strandRBlockOpenR/L`; `strandSlideAssocHead ↦ strandRSlideAssocInvHead`, `strandSlideAssocUnkill… ↦ strandRSlideAssocInvUnkill…` (the right strand passes `a•`); SL-La ↦ SL-Raᵐ (`whiskerRightEquivCounit_block_assocInv_eq`, mirror Region6f5cSL)).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letterwise mirror of `strandSlideAssocUnkill` (BrickStrandSlideAssocUnkill), at the same arguments. -/
def strandRSlideAssocInvUnkill (X P Q T : B) :
    (assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≅
      assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P) ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ ((braid X T ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P)) ((whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis T X) Q) P).symm) ≪⊗≫
    whiskerLeftIso ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P)) (whiskerRightIso ((whiskerRightEquivCounit ((assocUnit X T Q).symm) P).symm) (((braid X T ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P))) ≪⊗≫
    whiskerLeftIso ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P)) (whiskerRightIso ((assocUnit X (T ⊗ Q) P)) ((assocInv X T Q ⊗ₘ 𝟙 P) ≫ ((braid X T ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P))) ≪⊗≫
    whiskerRightIso (strandRSlideAssocInv X P Q T) (assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ ((braid X T ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P)) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `strandSlideAssocUnkillBlock` (BrickStrandSlideAssocUnkill), at the same arguments. -/
def strandRSlideAssocInvUnkillBlock (X P Q T : B) :
    (assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≅
      assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P) ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ ((braid X T ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) :=
  Iso.refl _ ≪⊗≫ strandRSlideAssocInvHead X P Q T ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P)) (whiskerRightIso ((whiskerRightEquivCounit (syllepsis T X) (Q ⊗ P)).symm) (assocInv (T ⊗ X) Q P)) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P))) (whiskerRightIso ((tensorIdRight (braid X T) Q P).symm) (assocInv (T ⊗ X) Q P)) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P))) (assocInvNat (braid X T) (𝟙 Q) (𝟙 P)) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P))) (whiskerRightIso ((varSrcFirst ((assocUnit X T (Q ⊗ P)).symm) (pentRev X T Q P).symm)) (((braid X T ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P))) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `strandSlideAssocUnkill_hom_eq_Block` (BrickStrandSlideAssocUnkill), at the same arguments. -/
theorem strandRSlideAssocInvUnkill_hom_eq_Block (X P Q T : B) :
    𝟙 ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P)) ⊗≫
      ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P)) ◁ ((whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis T X) Q) P).inv) ⊗≫
      ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P)) ◁ ((whiskerRightEquivCounit ((assocUnit X T Q).symm) P).inv ▷ (((braid X T ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P))) ⊗≫
      ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P)) ◁ ((assocUnit X (T ⊗ Q) P).hom ▷ ((assocInv X T Q ⊗ₘ 𝟙 P) ≫ ((braid X T ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P))) ⊗≫
      (strandRSlideAssocInv X P Q T).hom ▷ (assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ ((braid X T ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P)) ⊗≫
      𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P) ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ ((braid X T ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P)) =
      𝟙 ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P)) ⊗≫
      (strandRSlideAssocInvHead X P Q T).hom ⊗≫ (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P)) ◁ ((whiskerRightEquivCounit (syllepsis T X) (Q ⊗ P)).inv ▷ (assocInv (T ⊗ X) Q P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P))) ◁ ((tensorIdRight (braid X T) Q P).inv ▷ (assocInv (T ⊗ X) Q P)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P))) ◁ ((assocInvNat (braid X T) (𝟙 Q) (𝟙 P)).hom) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P))) ◁ (((varSrcFirst ((assocUnit X T (Q ⊗ P)).symm) (pentRev X T Q P).symm)).hom ▷ (((braid X T ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P))) ⊗≫
      𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P) ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ ((braid X T ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P)) :=
  (strandRSlideAssocInvUnkill_moves₁ X P Q T).trans ((strandRSlideAssocInvUnkill_moves₂ X P Q T).trans ((strandRSlideAssocInvUnkill_moves₃ X P Q T).trans ((strandRSlideAssocInvUnkill_moves₄ X P Q T))))

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `strandSlideAssocUnkill_eq_Block` (BrickStrandSlideAssocUnkill), at the same arguments. -/
theorem strandRSlideAssocInvUnkill_eq_Block (X P Q T : B) :
    strandRSlideAssocInvUnkill X P Q T = strandRSlideAssocInvUnkillBlock X P Q T := by
  unfold strandRSlideAssocInvUnkill strandRSlideAssocInvUnkillBlock
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  calc _ = 𝟙 ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P)) ⊗≫
        ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P)) ◁ ((whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis T X) Q) P).inv) ⊗≫
        ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P)) ◁ ((whiskerRightEquivCounit ((assocUnit X T Q).symm) P).inv ▷ (((braid X T ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P))) ⊗≫
        ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P)) ◁ ((assocUnit X (T ⊗ Q) P).hom ▷ ((assocInv X T Q ⊗ₘ 𝟙 P) ≫ ((braid X T ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P))) ⊗≫
        (strandRSlideAssocInv X P Q T).hom ▷ (assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ ((braid X T ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P)) ⊗≫
        𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P) ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ ((braid X T ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P)) := by bicategory
    _ = 𝟙 ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P)) ⊗≫
          (strandRSlideAssocInvHead X P Q T).hom ⊗≫ (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P)) ◁ ((whiskerRightEquivCounit (syllepsis T X) (Q ⊗ P)).inv ▷ (assocInv (T ⊗ X) Q P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P))) ◁ ((tensorIdRight (braid X T) Q P).inv ▷ (assocInv (T ⊗ X) Q P)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P))) ◁ ((assocInvNat (braid X T) (𝟙 Q) (𝟙 P)).hom) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P))) ◁ (((varSrcFirst ((assocUnit X T (Q ⊗ P)).symm) (pentRev X T Q P).symm)).hom ▷ (((braid X T ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P))) ⊗≫
          𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P) ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ ((braid X T ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P)) := strandRSlideAssocInvUnkill_hom_eq_Block X P Q T
    _ = _ := by bicategory

end BraidedMonoidalBicategory
end Cattrace

