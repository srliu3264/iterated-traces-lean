import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4b5k
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20c
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandRSlideCells
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideRBoundaryLAK

/-!
# The slide identity of type L of a right strand (a strand with open block passes `T ⊗ b_{Q,P}`) — moves (part 1 of 4)

Brick for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02; CS's fit of 2026-12-02 for the
right-strand twins: at the lower argument lists, beside the lower brick). The right-strand twin of LA's `BrickStrandSlideRM1` (md5 499f5624): hom-level move chain on the ten-letter window (one theorem per group of moves: pin by `bicategory`, `rw`, unpin), part of
`strandRSlideLFlat_eq`.
Every declaration is the letterwise mirror (hand BB's generic mirror `gm.py`, run from `BB3/s3/`: objects reversed, `assoc ↔ assocInv`, `assocNat ↔ assocInvNat`, `hexR ↔ hexS` with their variations, `pentagonator ↔ pentRev`, `pentVar₁/₂ X Y Z W ↦ pentVar₁/₂Mirror W Z Y X`, `tensorIdLeft ↔ tensorIdRight`, `tensorLeftIso… X e ↔ tensorRightIso… eᵐ X`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `braidNat f g ↦ braidNat gᵐ fᵐ`, `braidInterchange X Y Z W ↦ (braidInterchange W Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`)
of the lower declaration of the same place, statement and proof, at the same argument list (`strandSlide… ↦ strandRSlide…` with the letter types exchanged: `WhiskerRight ↔ WhiskerLeft`, `AssocInv ↔ Assoc`, `strandBlockOpenL/R ↦ strandRBlockOpenR/L`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letterwise mirror of `strandSlideRFlat_moves₁` (BrickStrandSlideRM1), at the same arguments. -/
theorem strandRSlideLFlat_moves₁ (X P Q T : B) :
    𝟙 (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid Q X)) ≫ (𝟙 T ⊗ₘ assocInv P X Q) ≫ (𝟙 T ⊗ₘ (braid P X ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q)) ⊗≫
      (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X)) ◁ ((tensorLeftIso₃₃ T (hexS P Q X)).inv ▷ ((𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit P Q X).symm)).hom ▷ ((𝟙 T ⊗ₘ braid (P ⊗ Q) X) ≫ (𝟙 T ⊗ₘ assocInv X P Q) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ braid (P ⊗ Q) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X P Q).symm)).inv ▷ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X) ◁ ((hexS T (P ⊗ Q) X).inv ▷ (assoc X T (P ⊗ Q))) ⊗≫
      (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X)) ◁ ((assocUnit T (P ⊗ Q) X).inv ▷ (braid (T ⊗ (P ⊗ Q)) X ≫ assocInv X T (P ⊗ Q) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ braid (T ⊗ (P ⊗ Q)) X) ◁ ((assocCounit X T (P ⊗ Q)).hom) ⊗≫
      (assocUnit T (Q ⊗ P) X).hom ▷ (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ braid (T ⊗ (P ⊗ Q)) X) ⊗≫
      (assoc T (Q ⊗ P) X ≫ assocInv T (Q ⊗ P) X ≫ ((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ braid (T ⊗ (P ⊗ Q)) X) ◁ ((assocCounit X T (P ⊗ Q)).inv) ⊗≫
      (assoc T (Q ⊗ P) X) ◁ ((assocInvNat (𝟙 T) (braid Q P) (𝟙 X)).inv ▷ (braid (T ⊗ (P ⊗ Q)) X ≫ assocInv X T (P ⊗ Q) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X))) ◁ ((hexS T (P ⊗ Q) X).hom ▷ (assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X)) ≫ (𝟙 T ⊗ₘ braid (P ⊗ Q) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X P Q).symm)).hom ▷ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X))) ◁ ((whiskerLeftEquivCounit T ((assocUnit P Q X).symm)).inv ▷ ((𝟙 T ⊗ₘ braid (P ⊗ Q) X) ≫ (𝟙 T ⊗ₘ assocInv X P Q) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X)) ≫ (𝟙 T ⊗ₘ assoc P Q X)) ◁ ((tensorLeftIso₃₃ T (hexS P Q X)).hom ▷ ((𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X) ◁ ((tensorLeftIso₆₆ T (breenFramedIsoMirrorR Q P X).symm).hom ▷ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((tensorLeftIso₃₃ T (hexS Q P X)).inv ▷ ((𝟙 T ⊗ₘ assoc X Q P) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).hom ▷ ((𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X Q P).symm)).inv ▷ ((𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((assocInvNat (𝟙 T) (𝟙 X) (braid Q P)).hom ▷ ((braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ assocInv T X (Q ⊗ P)) ◁ ((whiskerNatRight (braidNat (𝟙 T) (𝟙 X)) (braid Q P)).hom ▷ (assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X) ◁ ((hexS T (Q ⊗ P) X).inv ▷ (((𝟙 X ⊗ₘ 𝟙 T) ⊗ₘ braid Q P) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X) ◁ ((assocInvNat (𝟙 X) (𝟙 T) (braid Q P)).inv ▷ (assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) ◁ ((assocCounit X T (P ⊗ Q)).hom) ⊗≫
      (assocUnit T (Q ⊗ P) X).inv ▷ (braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) ⊗≫
      (braid (T ⊗ (Q ⊗ P)) X) ◁ ((assocCounit X T (Q ⊗ P)).inv ▷ ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
      (assocUnit T (Q ⊗ P) X).hom ▷ (braid (T ⊗ (Q ⊗ P)) X ≫ assocInv X T (Q ⊗ P) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) ⊗≫
      (assoc T (Q ⊗ P) X) ◁ ((hexS T (Q ⊗ P) X).hom ▷ (assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X Q P).symm)).hom ▷ (assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
      (assoc T (Q ⊗ P) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).inv ▷ ((𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((tensorLeftIso₃₃ T (hexS Q P X)).hom ▷ ((𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
      𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) =
      𝟙 (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid Q X)) ≫ (𝟙 T ⊗ₘ assocInv P X Q) ≫ (𝟙 T ⊗ₘ (braid P X ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q)) ⊗≫
      (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X)) ◁ ((tensorLeftIso₃₃ T (hexS P Q X)).inv ▷ ((𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit P Q X).symm)).hom ▷ ((𝟙 T ⊗ₘ braid (P ⊗ Q) X) ≫ (𝟙 T ⊗ₘ assocInv X P Q) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ braid (P ⊗ Q) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X P Q).symm)).inv ▷ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X) ◁ ((hexS T (P ⊗ Q) X).inv ▷ (assoc X T (P ⊗ Q))) ⊗≫
      (assocNat (𝟙 T) (braid Q P) (𝟙 X)).hom ▷ (assocInv T (P ⊗ Q) X ≫ braid (T ⊗ (P ⊗ Q)) X ≫ assocInv X T (P ⊗ Q) ≫ assoc X T (P ⊗ Q)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X))) ◁ ((hexS T (P ⊗ Q) X).hom ▷ (assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X)) ≫ (𝟙 T ⊗ₘ braid (P ⊗ Q) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X P Q).symm)).hom ▷ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X))) ◁ ((whiskerLeftEquivCounit T ((assocUnit P Q X).symm)).inv ▷ ((𝟙 T ⊗ₘ braid (P ⊗ Q) X) ≫ (𝟙 T ⊗ₘ assocInv X P Q) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X)) ≫ (𝟙 T ⊗ₘ assoc P Q X)) ◁ ((tensorLeftIso₃₃ T (hexS P Q X)).hom ▷ ((𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X) ◁ ((tensorLeftIso₆₆ T (breenFramedIsoMirrorR Q P X).symm).hom ▷ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((tensorLeftIso₃₃ T (hexS Q P X)).inv ▷ ((𝟙 T ⊗ₘ assoc X Q P) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).hom ▷ ((𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X Q P).symm)).inv ▷ ((𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((assocInvNat (𝟙 T) (𝟙 X) (braid Q P)).hom ▷ ((braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ assocInv T X (Q ⊗ P)) ◁ ((whiskerNatRight (braidNat (𝟙 T) (𝟙 X)) (braid Q P)).hom ▷ (assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X) ◁ ((hexS T (Q ⊗ P) X).inv ▷ (((𝟙 X ⊗ₘ 𝟙 T) ⊗ₘ braid Q P) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X) ◁ ((assocInvNat (𝟙 X) (𝟙 T) (braid Q P)).inv ▷ (assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) ◁ ((assocCounit X T (P ⊗ Q)).hom) ⊗≫
      (assocUnit T (Q ⊗ P) X).inv ▷ (braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) ⊗≫
      (braid (T ⊗ (Q ⊗ P)) X) ◁ ((assocCounit X T (Q ⊗ P)).inv ▷ ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
      (assocUnit T (Q ⊗ P) X).hom ▷ (braid (T ⊗ (Q ⊗ P)) X ≫ assocInv X T (Q ⊗ P) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) ⊗≫
      (assoc T (Q ⊗ P) X) ◁ ((hexS T (Q ⊗ P) X).hom ▷ (assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X Q P).symm)).hom ▷ (assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
      (assoc T (Q ⊗ P) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).inv ▷ ((𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((tensorLeftIso₃₃ T (hexS Q P X)).hom ▷ ((𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
      𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) := by
  calc _ = 𝟙 (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid Q X)) ≫ (𝟙 T ⊗ₘ assocInv P X Q) ≫ (𝟙 T ⊗ₘ (braid P X ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q)) ⊗≫
        (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X)) ◁ ((tensorLeftIso₃₃ T (hexS P Q X)).inv ▷ ((𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
        (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit P Q X).symm)).hom ▷ ((𝟙 T ⊗ₘ braid (P ⊗ Q) X) ≫ (𝟙 T ⊗ₘ assocInv X P Q) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
        (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ braid (P ⊗ Q) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X P Q).symm)).inv ▷ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
        (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X) ◁ ((hexS T (P ⊗ Q) X).inv ▷ (assoc X T (P ⊗ Q))) ⊗≫
        (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X)) ◁ ((assocUnit T (P ⊗ Q) X).inv ▷ (braid (T ⊗ (P ⊗ Q)) X ≫ assocInv X T (P ⊗ Q) ≫ assoc X T (P ⊗ Q))) ⊗≫
        (_ ◁ (assocCounit X T (P ⊗ Q)).hom ≫ (assocUnit T (Q ⊗ P) X).hom ▷ (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ braid (T ⊗ (P ⊗ Q)) X) ▷ _) ⊗≫
        (assoc T (Q ⊗ P) X ≫ assocInv T (Q ⊗ P) X ≫ ((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ braid (T ⊗ (P ⊗ Q)) X) ◁ ((assocCounit X T (P ⊗ Q)).inv) ⊗≫
        (assoc T (Q ⊗ P) X) ◁ ((assocInvNat (𝟙 T) (braid Q P) (𝟙 X)).inv ▷ (braid (T ⊗ (P ⊗ Q)) X ≫ assocInv X T (P ⊗ Q) ≫ assoc X T (P ⊗ Q))) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X))) ◁ ((hexS T (P ⊗ Q) X).hom ▷ (assoc X T (P ⊗ Q))) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X)) ≫ (𝟙 T ⊗ₘ braid (P ⊗ Q) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X P Q).symm)).hom ▷ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X))) ◁ ((whiskerLeftEquivCounit T ((assocUnit P Q X).symm)).inv ▷ ((𝟙 T ⊗ₘ braid (P ⊗ Q) X) ≫ (𝟙 T ⊗ₘ assocInv X P Q) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X)) ≫ (𝟙 T ⊗ₘ assoc P Q X)) ◁ ((tensorLeftIso₃₃ T (hexS P Q X)).hom ▷ ((𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
        (assoc T (Q ⊗ P) X) ◁ ((tensorLeftIso₆₆ T (breenFramedIsoMirrorR Q P X).symm).hom ▷ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((tensorLeftIso₃₃ T (hexS Q P X)).inv ▷ ((𝟙 T ⊗ₘ assoc X Q P) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
        (assoc T (Q ⊗ P) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).hom ▷ ((𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X Q P).symm)).inv ▷ ((𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((assocInvNat (𝟙 T) (𝟙 X) (braid Q P)).hom ▷ ((braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ assocInv T X (Q ⊗ P)) ◁ ((whiskerNatRight (braidNat (𝟙 T) (𝟙 X)) (braid Q P)).hom ▷ (assoc X T (P ⊗ Q))) ⊗≫
        (assoc T (Q ⊗ P) X) ◁ ((hexS T (Q ⊗ P) X).inv ▷ (((𝟙 X ⊗ₘ 𝟙 T) ⊗ₘ braid Q P) ≫ assoc X T (P ⊗ Q))) ⊗≫
        (assoc T (Q ⊗ P) X ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X) ◁ ((assocInvNat (𝟙 X) (𝟙 T) (braid Q P)).inv ▷ (assoc X T (P ⊗ Q))) ⊗≫
        (assoc T (Q ⊗ P) X ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) ◁ ((assocCounit X T (P ⊗ Q)).hom) ⊗≫
        (assocUnit T (Q ⊗ P) X).inv ▷ (braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) ⊗≫
        (braid (T ⊗ (Q ⊗ P)) X) ◁ ((assocCounit X T (Q ⊗ P)).inv ▷ ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
        (assocUnit T (Q ⊗ P) X).hom ▷ (braid (T ⊗ (Q ⊗ P)) X ≫ assocInv X T (Q ⊗ P) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) ⊗≫
        (assoc T (Q ⊗ P) X) ◁ ((hexS T (Q ⊗ P) X).hom ▷ (assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X Q P).symm)).hom ▷ (assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
        (assoc T (Q ⊗ P) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).inv ▷ ((𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((tensorLeftIso₃₃ T (hexS Q P X)).hom ▷ ((𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
        𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) := by bicategory
    _ = 𝟙 (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid Q X)) ≫ (𝟙 T ⊗ₘ assocInv P X Q) ≫ (𝟙 T ⊗ₘ (braid P X ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q)) ⊗≫
          (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X)) ◁ ((tensorLeftIso₃₃ T (hexS P Q X)).inv ▷ ((𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit P Q X).symm)).hom ▷ ((𝟙 T ⊗ₘ braid (P ⊗ Q) X) ≫ (𝟙 T ⊗ₘ assocInv X P Q) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ braid (P ⊗ Q) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X P Q).symm)).inv ▷ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X) ◁ ((hexS T (P ⊗ Q) X).inv ▷ (assoc X T (P ⊗ Q))) ⊗≫
          (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X)) ◁ ((assocUnit T (P ⊗ Q) X).inv ▷ (braid (T ⊗ (P ⊗ Q)) X ≫ assocInv X T (P ⊗ Q) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (assocUnit T (Q ⊗ P) X).hom ▷ (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ braid (T ⊗ (P ⊗ Q)) X ≫ assocInv X T (P ⊗ Q) ≫ assoc X T (P ⊗ Q)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ assocInv T (Q ⊗ P) X ≫ ((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ braid (T ⊗ (P ⊗ Q)) X) ◁ (((assocCounit X T (P ⊗ Q)).hom ≫ (assocCounit X T (P ⊗ Q)).inv)) ⊗≫
          (assoc T (Q ⊗ P) X) ◁ ((assocInvNat (𝟙 T) (braid Q P) (𝟙 X)).inv ▷ (braid (T ⊗ (P ⊗ Q)) X ≫ assocInv X T (P ⊗ Q) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X))) ◁ ((hexS T (P ⊗ Q) X).hom ▷ (assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X)) ≫ (𝟙 T ⊗ₘ braid (P ⊗ Q) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X P Q).symm)).hom ▷ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X))) ◁ ((whiskerLeftEquivCounit T ((assocUnit P Q X).symm)).inv ▷ ((𝟙 T ⊗ₘ braid (P ⊗ Q) X) ≫ (𝟙 T ⊗ₘ assocInv X P Q) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X)) ≫ (𝟙 T ⊗ₘ assoc P Q X)) ◁ ((tensorLeftIso₃₃ T (hexS P Q X)).hom ▷ ((𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X) ◁ ((tensorLeftIso₆₆ T (breenFramedIsoMirrorR Q P X).symm).hom ▷ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((tensorLeftIso₃₃ T (hexS Q P X)).inv ▷ ((𝟙 T ⊗ₘ assoc X Q P) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).hom ▷ ((𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X Q P).symm)).inv ▷ ((𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((assocInvNat (𝟙 T) (𝟙 X) (braid Q P)).hom ▷ ((braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ assocInv T X (Q ⊗ P)) ◁ ((whiskerNatRight (braidNat (𝟙 T) (𝟙 X)) (braid Q P)).hom ▷ (assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X) ◁ ((hexS T (Q ⊗ P) X).inv ▷ (((𝟙 X ⊗ₘ 𝟙 T) ⊗ₘ braid Q P) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X) ◁ ((assocInvNat (𝟙 X) (𝟙 T) (braid Q P)).inv ▷ (assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) ◁ ((assocCounit X T (P ⊗ Q)).hom) ⊗≫
          (assocUnit T (Q ⊗ P) X).inv ▷ (braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) ⊗≫
          (braid (T ⊗ (Q ⊗ P)) X) ◁ ((assocCounit X T (Q ⊗ P)).inv ▷ ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
          (assocUnit T (Q ⊗ P) X).hom ▷ (braid (T ⊗ (Q ⊗ P)) X ≫ assocInv X T (Q ⊗ P) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) ⊗≫
          (assoc T (Q ⊗ P) X) ◁ ((hexS T (Q ⊗ P) X).hom ▷ (assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X Q P).symm)).hom ▷ (assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
          (assoc T (Q ⊗ P) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).inv ▷ ((𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((tensorLeftIso₃₃ T (hexS Q P X)).hom ▷ ((𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
          𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) := by
      conv_lhs => rw [whisker_exchange]
      bicategory
    _ = 𝟙 (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid Q X)) ≫ (𝟙 T ⊗ₘ assocInv P X Q) ≫ (𝟙 T ⊗ₘ (braid P X ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q)) ⊗≫
          (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X)) ◁ ((tensorLeftIso₃₃ T (hexS P Q X)).inv ▷ ((𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit P Q X).symm)).hom ▷ ((𝟙 T ⊗ₘ braid (P ⊗ Q) X) ≫ (𝟙 T ⊗ₘ assocInv X P Q) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ braid (P ⊗ Q) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X P Q).symm)).inv ▷ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X) ◁ ((hexS T (P ⊗ Q) X).inv ▷ (assoc X T (P ⊗ Q))) ⊗≫
          (𝟙 (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ assocInv T (P ⊗ Q) X) ⊗≫
          (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X)) ◁ ((assocUnit T (P ⊗ Q) X).inv) ⊗≫
          (assocUnit T (Q ⊗ P) X).hom ▷ (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X)) ⊗≫
          (assoc T (Q ⊗ P) X) ◁ ((assocInvNat (𝟙 T) (braid Q P) (𝟙 X)).inv) ⊗≫
          𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X)) ≫ assocInv T (P ⊗ Q) X)) ▷ (braid (T ⊗ (P ⊗ Q)) X ≫ assocInv X T (P ⊗ Q) ≫ assoc X T (P ⊗ Q)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X))) ◁ ((hexS T (P ⊗ Q) X).hom ▷ (assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X)) ≫ (𝟙 T ⊗ₘ braid (P ⊗ Q) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X P Q).symm)).hom ▷ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X))) ◁ ((whiskerLeftEquivCounit T ((assocUnit P Q X).symm)).inv ▷ ((𝟙 T ⊗ₘ braid (P ⊗ Q) X) ≫ (𝟙 T ⊗ₘ assocInv X P Q) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X)) ≫ (𝟙 T ⊗ₘ assoc P Q X)) ◁ ((tensorLeftIso₃₃ T (hexS P Q X)).hom ▷ ((𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X) ◁ ((tensorLeftIso₆₆ T (breenFramedIsoMirrorR Q P X).symm).hom ▷ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((tensorLeftIso₃₃ T (hexS Q P X)).inv ▷ ((𝟙 T ⊗ₘ assoc X Q P) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).hom ▷ ((𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X Q P).symm)).inv ▷ ((𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((assocInvNat (𝟙 T) (𝟙 X) (braid Q P)).hom ▷ ((braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ assocInv T X (Q ⊗ P)) ◁ ((whiskerNatRight (braidNat (𝟙 T) (𝟙 X)) (braid Q P)).hom ▷ (assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X) ◁ ((hexS T (Q ⊗ P) X).inv ▷ (((𝟙 X ⊗ₘ 𝟙 T) ⊗ₘ braid Q P) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X) ◁ ((assocInvNat (𝟙 X) (𝟙 T) (braid Q P)).inv ▷ (assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) ◁ ((assocCounit X T (P ⊗ Q)).hom) ⊗≫
          (assocUnit T (Q ⊗ P) X).inv ▷ (braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) ⊗≫
          (braid (T ⊗ (Q ⊗ P)) X) ◁ ((assocCounit X T (Q ⊗ P)).inv ▷ ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
          (assocUnit T (Q ⊗ P) X).hom ▷ (braid (T ⊗ (Q ⊗ P)) X ≫ assocInv X T (Q ⊗ P) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) ⊗≫
          (assoc T (Q ⊗ P) X) ◁ ((hexS T (Q ⊗ P) X).hom ▷ (assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X Q P).symm)).hom ▷ (assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
          (assoc T (Q ⊗ P) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).inv ▷ ((𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((tensorLeftIso₃₃ T (hexS Q P X)).hom ▷ ((𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
          𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) := by
      conv_lhs => rw [Iso.hom_inv_id]
      bicategory
    _ = _ := by
      conv_lhs => rw [Cattrace.MonoidalBicategory.assocNat_eq_unitInv_unit_assocInvNat (𝟙 X) (braid Q P) (𝟙 T)]
      bicategory

/-- The letterwise mirror of `strandSlideRFlat_moves₂` (BrickStrandSlideRM1), at the same arguments. -/
theorem strandRSlideLFlat_moves₂ (X P Q T : B) :
    𝟙 (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid Q X)) ≫ (𝟙 T ⊗ₘ assocInv P X Q) ≫ (𝟙 T ⊗ₘ (braid P X ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q)) ⊗≫
      (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X)) ◁ ((tensorLeftIso₃₃ T (hexS P Q X)).inv ▷ ((𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit P Q X).symm)).hom ▷ ((𝟙 T ⊗ₘ braid (P ⊗ Q) X) ≫ (𝟙 T ⊗ₘ assocInv X P Q) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ braid (P ⊗ Q) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X P Q).symm)).inv ▷ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X) ◁ ((hexS T (P ⊗ Q) X).inv ▷ (assoc X T (P ⊗ Q))) ⊗≫
      (assocNat (𝟙 T) (braid Q P) (𝟙 X)).hom ▷ (assocInv T (P ⊗ Q) X ≫ braid (T ⊗ (P ⊗ Q)) X ≫ assocInv X T (P ⊗ Q) ≫ assoc X T (P ⊗ Q)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X))) ◁ ((hexS T (P ⊗ Q) X).hom ▷ (assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X)) ≫ (𝟙 T ⊗ₘ braid (P ⊗ Q) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X P Q).symm)).hom ▷ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X))) ◁ ((whiskerLeftEquivCounit T ((assocUnit P Q X).symm)).inv ▷ ((𝟙 T ⊗ₘ braid (P ⊗ Q) X) ≫ (𝟙 T ⊗ₘ assocInv X P Q) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X)) ≫ (𝟙 T ⊗ₘ assoc P Q X)) ◁ ((tensorLeftIso₃₃ T (hexS P Q X)).hom ▷ ((𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X) ◁ ((tensorLeftIso₆₆ T (breenFramedIsoMirrorR Q P X).symm).hom ▷ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((tensorLeftIso₃₃ T (hexS Q P X)).inv ▷ ((𝟙 T ⊗ₘ assoc X Q P) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).hom ▷ ((𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X Q P).symm)).inv ▷ ((𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((assocInvNat (𝟙 T) (𝟙 X) (braid Q P)).hom ▷ ((braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ assocInv T X (Q ⊗ P)) ◁ ((whiskerNatRight (braidNat (𝟙 T) (𝟙 X)) (braid Q P)).hom ▷ (assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X) ◁ ((hexS T (Q ⊗ P) X).inv ▷ (((𝟙 X ⊗ₘ 𝟙 T) ⊗ₘ braid Q P) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X) ◁ ((assocInvNat (𝟙 X) (𝟙 T) (braid Q P)).inv ▷ (assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) ◁ ((assocCounit X T (P ⊗ Q)).hom) ⊗≫
      (assocUnit T (Q ⊗ P) X).inv ▷ (braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) ⊗≫
      (braid (T ⊗ (Q ⊗ P)) X) ◁ ((assocCounit X T (Q ⊗ P)).inv ▷ ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
      (assocUnit T (Q ⊗ P) X).hom ▷ (braid (T ⊗ (Q ⊗ P)) X ≫ assocInv X T (Q ⊗ P) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) ⊗≫
      (assoc T (Q ⊗ P) X) ◁ ((hexS T (Q ⊗ P) X).hom ▷ (assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X Q P).symm)).hom ▷ (assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
      (assoc T (Q ⊗ P) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).inv ▷ ((𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((tensorLeftIso₃₃ T (hexS Q P X)).hom ▷ ((𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
      𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) =
      𝟙 (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid Q X)) ≫ (𝟙 T ⊗ₘ assocInv P X Q) ≫ (𝟙 T ⊗ₘ (braid P X ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q)) ⊗≫
      (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X)) ◁ ((tensorLeftIso₃₃ T (hexS P Q X)).inv ▷ ((𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit P Q X).symm)).hom ▷ ((𝟙 T ⊗ₘ braid (P ⊗ Q) X) ≫ (𝟙 T ⊗ₘ assocInv X P Q) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assocNat (𝟙 T) (braid Q P) (𝟙 X)).hom ▷ ((𝟙 T ⊗ₘ braid (P ⊗ Q) X) ≫ (𝟙 T ⊗ₘ assocInv X P Q) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q)) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X)) ≫ (𝟙 T ⊗ₘ braid (P ⊗ Q) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X P Q).symm)).inv ▷ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X)) ≫ (𝟙 T ⊗ₘ braid (P ⊗ Q) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X P Q).symm)).hom ▷ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X))) ◁ ((whiskerLeftEquivCounit T ((assocUnit P Q X).symm)).inv ▷ ((𝟙 T ⊗ₘ braid (P ⊗ Q) X) ≫ (𝟙 T ⊗ₘ assocInv X P Q) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X)) ≫ (𝟙 T ⊗ₘ assoc P Q X)) ◁ ((tensorLeftIso₃₃ T (hexS P Q X)).hom ▷ ((𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X) ◁ ((tensorLeftIso₆₆ T (breenFramedIsoMirrorR Q P X).symm).hom ▷ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((tensorLeftIso₃₃ T (hexS Q P X)).inv ▷ ((𝟙 T ⊗ₘ assoc X Q P) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).hom ▷ ((𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X Q P).symm)).inv ▷ ((𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((assocInvNat (𝟙 T) (𝟙 X) (braid Q P)).hom ▷ ((braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ assocInv T X (Q ⊗ P)) ◁ ((whiskerNatRight (braidNat (𝟙 T) (𝟙 X)) (braid Q P)).hom ▷ (assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X) ◁ ((hexS T (Q ⊗ P) X).inv ▷ (((𝟙 X ⊗ₘ 𝟙 T) ⊗ₘ braid Q P) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X) ◁ ((assocInvNat (𝟙 X) (𝟙 T) (braid Q P)).inv ▷ (assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) ◁ ((assocCounit X T (P ⊗ Q)).hom) ⊗≫
      (assocUnit T (Q ⊗ P) X).inv ▷ (braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) ⊗≫
      (braid (T ⊗ (Q ⊗ P)) X) ◁ ((assocCounit X T (Q ⊗ P)).inv ▷ ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
      (assocUnit T (Q ⊗ P) X).hom ▷ (braid (T ⊗ (Q ⊗ P)) X ≫ assocInv X T (Q ⊗ P) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) ⊗≫
      (assoc T (Q ⊗ P) X) ◁ ((hexS T (Q ⊗ P) X).hom ▷ (assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X Q P).symm)).hom ▷ (assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
      (assoc T (Q ⊗ P) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).inv ▷ ((𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((tensorLeftIso₃₃ T (hexS Q P X)).hom ▷ ((𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
      𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) := by
  calc _ = 𝟙 (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid Q X)) ≫ (𝟙 T ⊗ₘ assocInv P X Q) ≫ (𝟙 T ⊗ₘ (braid P X ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q)) ⊗≫
        (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X)) ◁ ((tensorLeftIso₃₃ T (hexS P Q X)).inv ▷ ((𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
        (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit P Q X).symm)).hom ▷ ((𝟙 T ⊗ₘ braid (P ⊗ Q) X) ≫ (𝟙 T ⊗ₘ assocInv X P Q) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
        (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ braid (P ⊗ Q) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X P Q).symm)).inv ▷ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
        (_ ◁ (hexS T (P ⊗ Q) X).inv ≫ (assocNat (𝟙 T) (braid Q P) (𝟙 X)).hom ▷ _) ▷ (assoc X T (P ⊗ Q)) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X))) ◁ ((hexS T (P ⊗ Q) X).hom ▷ (assoc X T (P ⊗ Q))) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X)) ≫ (𝟙 T ⊗ₘ braid (P ⊗ Q) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X P Q).symm)).hom ▷ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X))) ◁ ((whiskerLeftEquivCounit T ((assocUnit P Q X).symm)).inv ▷ ((𝟙 T ⊗ₘ braid (P ⊗ Q) X) ≫ (𝟙 T ⊗ₘ assocInv X P Q) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X)) ≫ (𝟙 T ⊗ₘ assoc P Q X)) ◁ ((tensorLeftIso₃₃ T (hexS P Q X)).hom ▷ ((𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
        (assoc T (Q ⊗ P) X) ◁ ((tensorLeftIso₆₆ T (breenFramedIsoMirrorR Q P X).symm).hom ▷ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((tensorLeftIso₃₃ T (hexS Q P X)).inv ▷ ((𝟙 T ⊗ₘ assoc X Q P) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
        (assoc T (Q ⊗ P) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).hom ▷ ((𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X Q P).symm)).inv ▷ ((𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((assocInvNat (𝟙 T) (𝟙 X) (braid Q P)).hom ▷ ((braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ assocInv T X (Q ⊗ P)) ◁ ((whiskerNatRight (braidNat (𝟙 T) (𝟙 X)) (braid Q P)).hom ▷ (assoc X T (P ⊗ Q))) ⊗≫
        (assoc T (Q ⊗ P) X) ◁ ((hexS T (Q ⊗ P) X).inv ▷ (((𝟙 X ⊗ₘ 𝟙 T) ⊗ₘ braid Q P) ≫ assoc X T (P ⊗ Q))) ⊗≫
        (assoc T (Q ⊗ P) X ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X) ◁ ((assocInvNat (𝟙 X) (𝟙 T) (braid Q P)).inv ▷ (assoc X T (P ⊗ Q))) ⊗≫
        (assoc T (Q ⊗ P) X ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) ◁ ((assocCounit X T (P ⊗ Q)).hom) ⊗≫
        (assocUnit T (Q ⊗ P) X).inv ▷ (braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) ⊗≫
        (braid (T ⊗ (Q ⊗ P)) X) ◁ ((assocCounit X T (Q ⊗ P)).inv ▷ ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
        (assocUnit T (Q ⊗ P) X).hom ▷ (braid (T ⊗ (Q ⊗ P)) X ≫ assocInv X T (Q ⊗ P) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) ⊗≫
        (assoc T (Q ⊗ P) X) ◁ ((hexS T (Q ⊗ P) X).hom ▷ (assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X Q P).symm)).hom ▷ (assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
        (assoc T (Q ⊗ P) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).inv ▷ ((𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((tensorLeftIso₃₃ T (hexS Q P X)).hom ▷ ((𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
        𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) := by bicategory
    _ = 𝟙 (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid Q X)) ≫ (𝟙 T ⊗ₘ assocInv P X Q) ≫ (𝟙 T ⊗ₘ (braid P X ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q)) ⊗≫
          (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X)) ◁ ((tensorLeftIso₃₃ T (hexS P Q X)).inv ▷ ((𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit P Q X).symm)).hom ▷ ((𝟙 T ⊗ₘ braid (P ⊗ Q) X) ≫ (𝟙 T ⊗ₘ assocInv X P Q) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ braid (P ⊗ Q) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X P Q).symm)).inv ▷ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (assocNat (𝟙 T) (braid Q P) (𝟙 X)).hom ▷ ((𝟙 T ⊗ₘ braid (P ⊗ Q) X) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X))) ◁ (((hexS T (P ⊗ Q) X).inv ≫ (hexS T (P ⊗ Q) X).hom) ▷ (assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X)) ≫ (𝟙 T ⊗ₘ braid (P ⊗ Q) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X P Q).symm)).hom ▷ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X))) ◁ ((whiskerLeftEquivCounit T ((assocUnit P Q X).symm)).inv ▷ ((𝟙 T ⊗ₘ braid (P ⊗ Q) X) ≫ (𝟙 T ⊗ₘ assocInv X P Q) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X)) ≫ (𝟙 T ⊗ₘ assoc P Q X)) ◁ ((tensorLeftIso₃₃ T (hexS P Q X)).hom ▷ ((𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X) ◁ ((tensorLeftIso₆₆ T (breenFramedIsoMirrorR Q P X).symm).hom ▷ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((tensorLeftIso₃₃ T (hexS Q P X)).inv ▷ ((𝟙 T ⊗ₘ assoc X Q P) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).hom ▷ ((𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X Q P).symm)).inv ▷ ((𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((assocInvNat (𝟙 T) (𝟙 X) (braid Q P)).hom ▷ ((braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ assocInv T X (Q ⊗ P)) ◁ ((whiskerNatRight (braidNat (𝟙 T) (𝟙 X)) (braid Q P)).hom ▷ (assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X) ◁ ((hexS T (Q ⊗ P) X).inv ▷ (((𝟙 X ⊗ₘ 𝟙 T) ⊗ₘ braid Q P) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X) ◁ ((assocInvNat (𝟙 X) (𝟙 T) (braid Q P)).inv ▷ (assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) ◁ ((assocCounit X T (P ⊗ Q)).hom) ⊗≫
          (assocUnit T (Q ⊗ P) X).inv ▷ (braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) ⊗≫
          (braid (T ⊗ (Q ⊗ P)) X) ◁ ((assocCounit X T (Q ⊗ P)).inv ▷ ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
          (assocUnit T (Q ⊗ P) X).hom ▷ (braid (T ⊗ (Q ⊗ P)) X ≫ assocInv X T (Q ⊗ P) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) ⊗≫
          (assoc T (Q ⊗ P) X) ◁ ((hexS T (Q ⊗ P) X).hom ▷ (assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X Q P).symm)).hom ▷ (assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
          (assoc T (Q ⊗ P) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).inv ▷ ((𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((tensorLeftIso₃₃ T (hexS Q P X)).hom ▷ ((𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
          𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) := by
      conv_lhs => rw [whisker_exchange]
      bicategory
    _ = 𝟙 (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid Q X)) ≫ (𝟙 T ⊗ₘ assocInv P X Q) ≫ (𝟙 T ⊗ₘ (braid P X ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q)) ⊗≫
          (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X)) ◁ ((tensorLeftIso₃₃ T (hexS P Q X)).inv ▷ ((𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit P Q X).symm)).hom ▷ ((𝟙 T ⊗ₘ braid (P ⊗ Q) X) ≫ (𝟙 T ⊗ₘ assocInv X P Q) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (_ ◁ (whiskerLeftEquivUnit T ((assocCounit X P Q).symm)).inv ≫ (assocNat (𝟙 T) (braid Q P) (𝟙 X)).hom ▷ ((𝟙 T ⊗ₘ braid (P ⊗ Q) X)) ▷ _) ▷ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X)) ≫ (𝟙 T ⊗ₘ braid (P ⊗ Q) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X P Q).symm)).hom ▷ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X))) ◁ ((whiskerLeftEquivCounit T ((assocUnit P Q X).symm)).inv ▷ ((𝟙 T ⊗ₘ braid (P ⊗ Q) X) ≫ (𝟙 T ⊗ₘ assocInv X P Q) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X)) ≫ (𝟙 T ⊗ₘ assoc P Q X)) ◁ ((tensorLeftIso₃₃ T (hexS P Q X)).hom ▷ ((𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X) ◁ ((tensorLeftIso₆₆ T (breenFramedIsoMirrorR Q P X).symm).hom ▷ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((tensorLeftIso₃₃ T (hexS Q P X)).inv ▷ ((𝟙 T ⊗ₘ assoc X Q P) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).hom ▷ ((𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X Q P).symm)).inv ▷ ((𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((assocInvNat (𝟙 T) (𝟙 X) (braid Q P)).hom ▷ ((braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ assocInv T X (Q ⊗ P)) ◁ ((whiskerNatRight (braidNat (𝟙 T) (𝟙 X)) (braid Q P)).hom ▷ (assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X) ◁ ((hexS T (Q ⊗ P) X).inv ▷ (((𝟙 X ⊗ₘ 𝟙 T) ⊗ₘ braid Q P) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X) ◁ ((assocInvNat (𝟙 X) (𝟙 T) (braid Q P)).inv ▷ (assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) ◁ ((assocCounit X T (P ⊗ Q)).hom) ⊗≫
          (assocUnit T (Q ⊗ P) X).inv ▷ (braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) ⊗≫
          (braid (T ⊗ (Q ⊗ P)) X) ◁ ((assocCounit X T (Q ⊗ P)).inv ▷ ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
          (assocUnit T (Q ⊗ P) X).hom ▷ (braid (T ⊗ (Q ⊗ P)) X ≫ assocInv X T (Q ⊗ P) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) ⊗≫
          (assoc T (Q ⊗ P) X) ◁ ((hexS T (Q ⊗ P) X).hom ▷ (assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X Q P).symm)).hom ▷ (assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
          (assoc T (Q ⊗ P) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).inv ▷ ((𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((tensorLeftIso₃₃ T (hexS Q P X)).hom ▷ ((𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
          𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) := by
      conv_lhs => rw [Iso.inv_hom_id]
      bicategory
    _ = _ := by
      conv_lhs => rw [whisker_exchange]
      bicategory

end BraidedMonoidalBicategory
end Cattrace

