import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandRBlockCloseM1

/-!
# The closing of an L-open block of a right strand in path form — moves 4–6 of 6

Brick for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02; CS's fit of 2026-12-02 for the
right-strand twins: at the lower argument lists, beside the lower brick). The right-strand twin of RB2's `BrickStrandBlockCloseM2` (md5 f87aae8a): A right strand `X` crosses three letters one by one, in the bracketing of `strandRBlockOpenL` without its last two letters. The path form
closes the three crossings into the block crossing by the path's own cells (the hexagon `S` twice — `(tensorRightIso₃₃ (hexS T Q X) P)⁻¹`,
`(hexS (T ⊗ Q) P X)⁻¹` — with the units and counits of the associator pairs); the strand form inserts the two missing letters with their
partners and closes by `(strandRBlockOpenL X P Q T)⁻¹`. This module: `strandRBlockCloseL_moves₂` (two exchanges and one zigzag).
Every declaration is the letterwise mirror (hand BB's generic mirror `gm.py`, run from `BB3/s3/`: objects reversed, `assoc ↔ assocInv`, `assocNat ↔ assocInvNat`, `hexR ↔ hexS` with their variations, `pentagonator ↔ pentRev`, `pentVar₁/₂ X Y Z W ↦ pentVar₁/₂Mirror W Z Y X`, `tensorIdLeft ↔ tensorIdRight`, `tensorLeftIso… X e ↔ tensorRightIso… eᵐ X`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `braidNat f g ↦ braidNat gᵐ fᵐ`, `braidInterchange X Y Z W ↦ (braidInterchange W Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`)
of the lower declaration of the same place, statement and proof, at the same argument list (`strandSlide… ↦ strandRSlide…` with the letter types exchanged: `WhiskerRight ↔ WhiskerLeft`, `AssocInv ↔ Assoc`, `strandBlockOpenL/R ↦ strandRBlockOpenR/L`; `strandBlockCloseR… ↦ strandRBlockCloseL…`; the zigzag window is `whiskerRight_assocInv_unitHom_counitHom_window` (BrickStrandRSlideAiK)).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- The letterwise mirror of `strandBlockCloseR_moves₂` (BrickStrandBlockCloseM2), at the same arguments. -/
theorem strandRBlockCloseL_moves₂ (X P Q T : B) :
    𝟙 (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P)) ⊗≫
      (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P)) ◁ ((whiskerRightEquivCounit ((assocUnit X T Q).symm) P).inv) ⊗≫
      (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P)) ◁ ((assocUnit X (T ⊗ Q) P).hom ▷ ((assocInv X T Q ⊗ₘ 𝟙 P))) ⊗≫
      (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P)) ◁ ((tensorRightIso₃₃ (hexS T Q X) P).inv ▷ ((assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P))) ⊗≫
      (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P) ◁ ((whiskerRightEquivCounit ((assocUnit T Q X).symm) P).hom ▷ ((braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P))) ⊗≫
      (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (braid (T ⊗ Q) X ⊗ₘ 𝟙 P)) ◁ ((whiskerRightEquivUnit ((assocCounit X T Q).symm) P).inv ▷ (assoc X (T ⊗ Q) P ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P))) ⊗≫
      (assoc (T ⊗ Q) P X) ◁ ((hexS (T ⊗ Q) P X).inv ▷ (assoc X (T ⊗ Q) P ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P))) ⊗≫
      (assocUnit (T ⊗ Q) P X).inv ▷ (braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P ≫ assoc X (T ⊗ Q) P ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P)) ⊗≫
      (braid ((T ⊗ Q) ⊗ P) X) ◁ ((assocCounit X (T ⊗ Q) P).hom ▷ (assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P))) ⊗≫
      𝟙 (braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P)) =
      𝟙 (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P)) ⊗≫
      (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P)) ◁ ((tensorRightIso₃₃ (hexS T Q X) P).inv) ⊗≫
      (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P) ◁ ((whiskerRightEquivCounit ((assocUnit T Q X).symm) P).hom ▷ ((braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P))) ⊗≫
      (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (braid (T ⊗ Q) X ⊗ₘ 𝟙 P)) ◁ ((assocUnit X (T ⊗ Q) P).hom ▷ ((assocInv X T Q ⊗ₘ 𝟙 P))) ⊗≫
      (assoc (T ⊗ Q) P X) ◁ ((hexS (T ⊗ Q) P X).inv ▷ (assoc X (T ⊗ Q) P ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P))) ⊗≫
      (assocUnit (T ⊗ Q) P X).inv ▷ (braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P ≫ assoc X (T ⊗ Q) P ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P)) ⊗≫
      (braid ((T ⊗ Q) ⊗ P) X) ◁ ((assocCounit X (T ⊗ Q) P).hom ▷ (assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P))) ⊗≫
      𝟙 (braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P)) := by
  calc _ = 𝟙 (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P)) ⊗≫
        (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P)) ◁ ((whiskerRightEquivCounit ((assocUnit X T Q).symm) P).inv) ⊗≫
        (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P) ◁ ((_ ◁ (assocUnit X (T ⊗ Q) P).hom ≫ (𝟙 ((assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P)) ⊗≫ ((assoc T Q X ⊗ₘ 𝟙 P)) ◁ ((tensorRightIso₃₃ (hexS T Q X) P).inv ▷ ((assoc X T Q ⊗ₘ 𝟙 P))) ⊗≫ (whiskerRightEquivCounit ((assocUnit T Q X).symm) P).hom ▷ ((braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P)) ⊗≫ ((braid (T ⊗ Q) X ⊗ₘ 𝟙 P)) ◁ ((whiskerRightEquivUnit ((assocCounit X T Q).symm) P).inv) ⊗≫ 𝟙 ((braid (T ⊗ Q) X ⊗ₘ 𝟙 P))) ▷ _) ▷ ((assocInv X T Q ⊗ₘ 𝟙 P))) ⊗≫
        (assoc (T ⊗ Q) P X) ◁ ((hexS (T ⊗ Q) P X).inv ▷ (assoc X (T ⊗ Q) P ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P))) ⊗≫
        (assocUnit (T ⊗ Q) P X).inv ▷ (braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P ≫ assoc X (T ⊗ Q) P ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P)) ⊗≫
        (braid ((T ⊗ Q) ⊗ P) X) ◁ ((assocCounit X (T ⊗ Q) P).hom ▷ (assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P))) ⊗≫
        𝟙 (braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P)) := by bicategory
    _ = 𝟙 (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P)) ⊗≫
          (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P) ◁ ((_ ◁ (whiskerRightEquivCounit ((assocUnit X T Q).symm) P).inv ≫ (𝟙 ((assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P)) ⊗≫ ((assoc T Q X ⊗ₘ 𝟙 P)) ◁ ((tensorRightIso₃₃ (hexS T Q X) P).inv) ⊗≫ (whiskerRightEquivCounit ((assocUnit T Q X).symm) P).hom ▷ ((braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P)) ⊗≫ 𝟙 ((braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P))) ▷ _)) ⊗≫
          (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (braid (T ⊗ Q) X ⊗ₘ 𝟙 P)) ◁ ((whiskerRightEquivUnit ((assocCounit X T Q).symm) P).inv ▷ ((assocInv X T Q ⊗ₘ 𝟙 P))) ⊗≫
          (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (braid (T ⊗ Q) X ⊗ₘ 𝟙 P)) ◁ ((assocUnit X (T ⊗ Q) P).hom ▷ ((assocInv X T Q ⊗ₘ 𝟙 P))) ⊗≫
          (assoc (T ⊗ Q) P X) ◁ ((hexS (T ⊗ Q) P X).inv ▷ (assoc X (T ⊗ Q) P ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P))) ⊗≫
          (assocUnit (T ⊗ Q) P X).inv ▷ (braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P ≫ assoc X (T ⊗ Q) P ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P)) ⊗≫
          (braid ((T ⊗ Q) ⊗ P) X) ◁ ((assocCounit X (T ⊗ Q) P).hom ▷ (assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P))) ⊗≫
          𝟙 (braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P)) := by
      conv_lhs => rw [whisker_exchange]
      bicategory
    _ = 𝟙 (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P)) ⊗≫
          (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P)) ◁ ((tensorRightIso₃₃ (hexS T Q X) P).inv) ⊗≫
          (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P) ◁ ((whiskerRightEquivCounit ((assocUnit T Q X).symm) P).hom ▷ ((braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P))) ⊗≫
          (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (braid (T ⊗ Q) X ⊗ₘ 𝟙 P)) ◁ ((𝟙 ((assocInv X T Q ⊗ₘ 𝟙 P)) ⊗≫ ((assocInv X T Q ⊗ₘ 𝟙 P)) ◁ ((whiskerRightEquivCounit ((assocUnit X T Q).symm) P).inv) ⊗≫ (whiskerRightEquivUnit ((assocCounit X T Q).symm) P).inv ▷ ((assocInv X T Q ⊗ₘ 𝟙 P)) ⊗≫ 𝟙 ((assocInv X T Q ⊗ₘ 𝟙 P)))) ⊗≫
          (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (braid (T ⊗ Q) X ⊗ₘ 𝟙 P)) ◁ ((assocUnit X (T ⊗ Q) P).hom ▷ ((assocInv X T Q ⊗ₘ 𝟙 P))) ⊗≫
          (assoc (T ⊗ Q) P X) ◁ ((hexS (T ⊗ Q) P X).inv ▷ (assoc X (T ⊗ Q) P ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P))) ⊗≫
          (assocUnit (T ⊗ Q) P X).inv ▷ (braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P ≫ assoc X (T ⊗ Q) P ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P)) ⊗≫
          (braid ((T ⊗ Q) ⊗ P) X) ◁ ((assocCounit X (T ⊗ Q) P).hom ▷ (assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P))) ⊗≫
          𝟙 (braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P)) := by
      conv_lhs => rw [whisker_exchange]
      bicategory
    _ = _ := by
      conv_lhs => rw [Cattrace.MonoidalBicategory.whiskerRight_assocInv_unitHom_counitHom_window P Q T X]
      bicategory

end BraidedMonoidalBicategory
end Cattrace

