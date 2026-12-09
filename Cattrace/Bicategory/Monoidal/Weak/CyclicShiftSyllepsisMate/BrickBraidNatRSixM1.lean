import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6e5a
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f1a

/-!
# The slide of a right strand across six letters, letter form — moves

Brick for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02; CS's fit of 2026-12-02 for the
right-strand twins: at the lower argument lists, beside the lower brick). The right-strand twin of LA's `BrickBraidNatSixM1` (md5 de5ef3f1): the hom-level move chain of `braidNat_comp_id₆` (four groups of moves).
Every declaration is the letterwise mirror (hand BB's generic mirror `gm.py`, run from `BB3/s3/`: objects reversed, `assoc ↔ assocInv`, `assocNat ↔ assocInvNat`, `hexR ↔ hexS` with their variations, `pentagonator ↔ pentRev`, `pentVar₁/₂ X Y Z W ↦ pentVar₁/₂Mirror W Z Y X`, `tensorIdLeft ↔ tensorIdRight`, `tensorLeftIso… X e ↔ tensorRightIso… eᵐ X`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `braidNat f g ↦ braidNat gᵐ fᵐ`, `braidInterchange X Y Z W ↦ (braidInterchange W Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`)
of the lower declaration of the same place, statement and proof, at the same argument list (`braidNat_id_comp₆ ↦ braidNat_comp_id₆`, `braidNatSixFlat… ↦ braidNatRSixFlat…`; the composition axiom is the landed first-slot form `braidNat_comp_id_weak` (mirror Region6e5a)).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- The letterwise mirror of `braidNatSixFlat_moves₁` (BrickBraidNatSixM1), at the same arguments. -/
theorem braidNatRSixFlat_moves₁ (X : B) {Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ : B} (s₁ : Y₀ ⟶ Y₁) (s₂ : Y₁ ⟶ Y₂) (s₃ : Y₂ ⟶ Y₃) (s₄ : Y₃ ⟶ Y₄) (s₅ : Y₄ ⟶ Y₅) (s₆ : Y₅ ⟶ Y₆) :
    𝟙 (((s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆) ⊗ₘ 𝟙 X) ≫ braid Y₆ X) ⊗≫
      (tensorRightComp s₁ (s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆) X).inv ▷ (braid Y₆ X) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X)) ◁ ((tensorRightComp s₂ (s₃ ≫ s₄ ≫ s₅ ≫ s₆) X).inv ▷ (braid Y₆ X)) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X)) ◁ ((tensorRightComp s₃ (s₄ ≫ s₅ ≫ s₆) X).inv ▷ (braid Y₆ X)) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X)) ◁ ((tensorRightComp s₄ (s₅ ≫ s₆) X).inv ▷ (braid Y₆ X)) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X) ≫ (s₄ ⊗ₘ 𝟙 X)) ◁ ((tensorRightComp s₅ s₆ X).inv ▷ (braid Y₆ X)) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X) ≫ (s₄ ⊗ₘ 𝟙 X) ≫ (s₅ ⊗ₘ 𝟙 X)) ◁ ((braidNat s₆ (𝟙 X)).hom) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X) ≫ (s₄ ⊗ₘ 𝟙 X)) ◁ ((braidNat s₅ (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ s₆))) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X) ≫ (s₄ ⊗ₘ 𝟙 X) ≫ braid Y₄ X) ◁ ((tensorLeftComp X s₅ s₆).hom) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X)) ◁ ((braidNat s₄ (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ (s₅ ≫ s₆)))) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X) ≫ braid Y₃ X) ◁ ((tensorLeftComp X s₄ (s₅ ≫ s₆)).hom) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X)) ◁ ((braidNat s₃ (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ (s₄ ≫ s₅ ≫ s₆)))) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ braid Y₂ X) ◁ ((tensorLeftComp X s₃ (s₄ ≫ s₅ ≫ s₆)).hom) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X)) ◁ ((braidNat s₂ (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ (s₃ ≫ s₄ ≫ s₅ ≫ s₆)))) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X) ≫ braid Y₁ X) ◁ ((tensorLeftComp X s₂ (s₃ ≫ s₄ ≫ s₅ ≫ s₆)).hom) ⊗≫
      (braidNat s₁ (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ (s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆))) ⊗≫
      (braid Y₀ X) ◁ ((tensorLeftComp X s₁ (s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆)).hom) ⊗≫
      𝟙 (braid Y₀ X ≫ (𝟙 X ⊗ₘ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆))) =
      𝟙 (((s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆) ⊗ₘ 𝟙 X) ≫ braid Y₆ X) ⊗≫
      (tensorRightComp s₁ (s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆) X).inv ▷ (braid Y₆ X) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X)) ◁ ((tensorRightComp s₂ (s₃ ≫ s₄ ≫ s₅ ≫ s₆) X).inv ▷ (braid Y₆ X)) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X)) ◁ ((tensorRightComp s₃ (s₄ ≫ s₅ ≫ s₆) X).inv ▷ (braid Y₆ X)) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X)) ◁ ((tensorRightComp s₄ (s₅ ≫ s₆) X).inv ▷ (braid Y₆ X)) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X) ≫ (s₄ ⊗ₘ 𝟙 X)) ◁ ((tensorRightComp s₅ s₆ X).inv ▷ (braid Y₆ X)) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X) ≫ (s₄ ⊗ₘ 𝟙 X) ≫ (s₅ ⊗ₘ 𝟙 X)) ◁ ((braidNat s₆ (𝟙 X)).hom) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X) ≫ (s₄ ⊗ₘ 𝟙 X)) ◁ ((braidNat s₅ (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ s₆))) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X)) ◁ ((braidNat s₄ (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ s₅) ≫ (𝟙 X ⊗ₘ s₆))) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X)) ◁ ((braidNat s₃ (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ s₄) ≫ (𝟙 X ⊗ₘ s₅) ≫ (𝟙 X ⊗ₘ s₆))) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X)) ◁ ((braidNat s₂ (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ s₃) ≫ (𝟙 X ⊗ₘ s₄) ≫ (𝟙 X ⊗ₘ s₅) ≫ (𝟙 X ⊗ₘ s₆))) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X) ≫ braid Y₁ X ≫ (𝟙 X ⊗ₘ s₂) ≫ (𝟙 X ⊗ₘ s₃) ≫ (𝟙 X ⊗ₘ s₄)) ◁ ((tensorLeftComp X s₅ s₆).hom) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X) ≫ braid Y₁ X ≫ (𝟙 X ⊗ₘ s₂) ≫ (𝟙 X ⊗ₘ s₃)) ◁ ((tensorLeftComp X s₄ (s₅ ≫ s₆)).hom) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X) ≫ braid Y₁ X ≫ (𝟙 X ⊗ₘ s₂)) ◁ ((tensorLeftComp X s₃ (s₄ ≫ s₅ ≫ s₆)).hom) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X) ≫ braid Y₁ X) ◁ ((tensorLeftComp X s₂ (s₃ ≫ s₄ ≫ s₅ ≫ s₆)).hom) ⊗≫
      (braidNat s₁ (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ (s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆))) ⊗≫
      (braid Y₀ X) ◁ ((tensorLeftComp X s₁ (s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆)).hom) ⊗≫
      𝟙 (braid Y₀ X ≫ (𝟙 X ⊗ₘ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆))) := by
  calc _ = 𝟙 (((s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆) ⊗ₘ 𝟙 X) ≫ braid Y₆ X) ⊗≫
        (tensorRightComp s₁ (s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆) X).inv ▷ (braid Y₆ X) ⊗≫
        ((s₁ ⊗ₘ 𝟙 X)) ◁ ((tensorRightComp s₂ (s₃ ≫ s₄ ≫ s₅ ≫ s₆) X).inv ▷ (braid Y₆ X)) ⊗≫
        ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X)) ◁ ((tensorRightComp s₃ (s₄ ≫ s₅ ≫ s₆) X).inv ▷ (braid Y₆ X)) ⊗≫
        ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X)) ◁ ((tensorRightComp s₄ (s₅ ≫ s₆) X).inv ▷ (braid Y₆ X)) ⊗≫
        ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X) ≫ (s₄ ⊗ₘ 𝟙 X)) ◁ ((tensorRightComp s₅ s₆ X).inv ▷ (braid Y₆ X)) ⊗≫
        ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X) ≫ (s₄ ⊗ₘ 𝟙 X) ≫ (s₅ ⊗ₘ 𝟙 X)) ◁ ((braidNat s₆ (𝟙 X)).hom) ⊗≫
        ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X) ≫ (s₄ ⊗ₘ 𝟙 X)) ◁ ((braidNat s₅ (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ s₆))) ⊗≫
        ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X)) ◁ ((_ ◁ (tensorLeftComp X s₅ s₆).hom ≫ (braidNat s₄ (𝟙 X)).hom ▷ _)) ⊗≫
        ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X) ≫ braid Y₃ X) ◁ ((tensorLeftComp X s₄ (s₅ ≫ s₆)).hom) ⊗≫
        ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X)) ◁ ((braidNat s₃ (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ (s₄ ≫ s₅ ≫ s₆)))) ⊗≫
        ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ braid Y₂ X) ◁ ((tensorLeftComp X s₃ (s₄ ≫ s₅ ≫ s₆)).hom) ⊗≫
        ((s₁ ⊗ₘ 𝟙 X)) ◁ ((braidNat s₂ (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ (s₃ ≫ s₄ ≫ s₅ ≫ s₆)))) ⊗≫
        ((s₁ ⊗ₘ 𝟙 X) ≫ braid Y₁ X) ◁ ((tensorLeftComp X s₂ (s₃ ≫ s₄ ≫ s₅ ≫ s₆)).hom) ⊗≫
        (braidNat s₁ (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ (s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆))) ⊗≫
        (braid Y₀ X) ◁ ((tensorLeftComp X s₁ (s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆)).hom) ⊗≫
        𝟙 (braid Y₀ X ≫ (𝟙 X ⊗ₘ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆))) := by bicategory
    _ = 𝟙 (((s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆) ⊗ₘ 𝟙 X) ≫ braid Y₆ X) ⊗≫
          (tensorRightComp s₁ (s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆) X).inv ▷ (braid Y₆ X) ⊗≫
          ((s₁ ⊗ₘ 𝟙 X)) ◁ ((tensorRightComp s₂ (s₃ ≫ s₄ ≫ s₅ ≫ s₆) X).inv ▷ (braid Y₆ X)) ⊗≫
          ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X)) ◁ ((tensorRightComp s₃ (s₄ ≫ s₅ ≫ s₆) X).inv ▷ (braid Y₆ X)) ⊗≫
          ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X)) ◁ ((tensorRightComp s₄ (s₅ ≫ s₆) X).inv ▷ (braid Y₆ X)) ⊗≫
          ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X) ≫ (s₄ ⊗ₘ 𝟙 X)) ◁ ((tensorRightComp s₅ s₆ X).inv ▷ (braid Y₆ X)) ⊗≫
          ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X) ≫ (s₄ ⊗ₘ 𝟙 X) ≫ (s₅ ⊗ₘ 𝟙 X)) ◁ ((braidNat s₆ (𝟙 X)).hom) ⊗≫
          ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X) ≫ (s₄ ⊗ₘ 𝟙 X)) ◁ ((braidNat s₅ (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ s₆))) ⊗≫
          ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X)) ◁ ((braidNat s₄ (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ s₅) ≫ (𝟙 X ⊗ₘ s₆))) ⊗≫
          ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X)) ◁ ((_ ◁ (𝟙 ((𝟙 X ⊗ₘ s₄) ≫ (𝟙 X ⊗ₘ s₅) ≫ (𝟙 X ⊗ₘ s₆)) ⊗≫ ((𝟙 X ⊗ₘ s₄)) ◁ ((tensorLeftComp X s₅ s₆).hom) ⊗≫ (tensorLeftComp X s₄ (s₅ ≫ s₆)).hom ⊗≫ 𝟙 ((𝟙 X ⊗ₘ (s₄ ≫ s₅ ≫ s₆)))) ≫ (braidNat s₃ (𝟙 X)).hom ▷ _)) ⊗≫
          ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ braid Y₂ X) ◁ ((tensorLeftComp X s₃ (s₄ ≫ s₅ ≫ s₆)).hom) ⊗≫
          ((s₁ ⊗ₘ 𝟙 X)) ◁ ((braidNat s₂ (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ (s₃ ≫ s₄ ≫ s₅ ≫ s₆)))) ⊗≫
          ((s₁ ⊗ₘ 𝟙 X) ≫ braid Y₁ X) ◁ ((tensorLeftComp X s₂ (s₃ ≫ s₄ ≫ s₅ ≫ s₆)).hom) ⊗≫
          (braidNat s₁ (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ (s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆))) ⊗≫
          (braid Y₀ X) ◁ ((tensorLeftComp X s₁ (s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆)).hom) ⊗≫
          𝟙 (braid Y₀ X ≫ (𝟙 X ⊗ₘ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆))) := by
      conv_lhs => rw [whisker_exchange]
      bicategory
    _ = 𝟙 (((s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆) ⊗ₘ 𝟙 X) ≫ braid Y₆ X) ⊗≫
          (tensorRightComp s₁ (s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆) X).inv ▷ (braid Y₆ X) ⊗≫
          ((s₁ ⊗ₘ 𝟙 X)) ◁ ((tensorRightComp s₂ (s₃ ≫ s₄ ≫ s₅ ≫ s₆) X).inv ▷ (braid Y₆ X)) ⊗≫
          ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X)) ◁ ((tensorRightComp s₃ (s₄ ≫ s₅ ≫ s₆) X).inv ▷ (braid Y₆ X)) ⊗≫
          ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X)) ◁ ((tensorRightComp s₄ (s₅ ≫ s₆) X).inv ▷ (braid Y₆ X)) ⊗≫
          ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X) ≫ (s₄ ⊗ₘ 𝟙 X)) ◁ ((tensorRightComp s₅ s₆ X).inv ▷ (braid Y₆ X)) ⊗≫
          ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X) ≫ (s₄ ⊗ₘ 𝟙 X) ≫ (s₅ ⊗ₘ 𝟙 X)) ◁ ((braidNat s₆ (𝟙 X)).hom) ⊗≫
          ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X) ≫ (s₄ ⊗ₘ 𝟙 X)) ◁ ((braidNat s₅ (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ s₆))) ⊗≫
          ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X)) ◁ ((braidNat s₄ (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ s₅) ≫ (𝟙 X ⊗ₘ s₆))) ⊗≫
          ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X)) ◁ ((braidNat s₃ (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ s₄) ≫ (𝟙 X ⊗ₘ s₅) ≫ (𝟙 X ⊗ₘ s₆))) ⊗≫
          ((s₁ ⊗ₘ 𝟙 X)) ◁ ((_ ◁ (𝟙 ((𝟙 X ⊗ₘ s₃) ≫ (𝟙 X ⊗ₘ s₄) ≫ (𝟙 X ⊗ₘ s₅) ≫ (𝟙 X ⊗ₘ s₆)) ⊗≫ ((𝟙 X ⊗ₘ s₃) ≫ (𝟙 X ⊗ₘ s₄)) ◁ ((tensorLeftComp X s₅ s₆).hom) ⊗≫ ((𝟙 X ⊗ₘ s₃)) ◁ ((tensorLeftComp X s₄ (s₅ ≫ s₆)).hom) ⊗≫ (tensorLeftComp X s₃ (s₄ ≫ s₅ ≫ s₆)).hom ⊗≫ 𝟙 ((𝟙 X ⊗ₘ (s₃ ≫ s₄ ≫ s₅ ≫ s₆)))) ≫ (braidNat s₂ (𝟙 X)).hom ▷ _)) ⊗≫
          ((s₁ ⊗ₘ 𝟙 X) ≫ braid Y₁ X) ◁ ((tensorLeftComp X s₂ (s₃ ≫ s₄ ≫ s₅ ≫ s₆)).hom) ⊗≫
          (braidNat s₁ (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ (s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆))) ⊗≫
          (braid Y₀ X) ◁ ((tensorLeftComp X s₁ (s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆)).hom) ⊗≫
          𝟙 (braid Y₀ X ≫ (𝟙 X ⊗ₘ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆))) := by
      conv_lhs => rw [whisker_exchange]
      bicategory
    _ = _ := by
      conv_lhs => rw [whisker_exchange]
      bicategory

/-- The letterwise mirror of `braidNatSixFlat_moves₂` (BrickBraidNatSixM1), at the same arguments. -/
theorem braidNatRSixFlat_moves₂ (X : B) {Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ : B} (s₁ : Y₀ ⟶ Y₁) (s₂ : Y₁ ⟶ Y₂) (s₃ : Y₂ ⟶ Y₃) (s₄ : Y₃ ⟶ Y₄) (s₅ : Y₄ ⟶ Y₅) (s₆ : Y₅ ⟶ Y₆) :
    𝟙 (((s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆) ⊗ₘ 𝟙 X) ≫ braid Y₆ X) ⊗≫
      (tensorRightComp s₁ (s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆) X).inv ▷ (braid Y₆ X) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X)) ◁ ((tensorRightComp s₂ (s₃ ≫ s₄ ≫ s₅ ≫ s₆) X).inv ▷ (braid Y₆ X)) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X)) ◁ ((tensorRightComp s₃ (s₄ ≫ s₅ ≫ s₆) X).inv ▷ (braid Y₆ X)) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X)) ◁ ((tensorRightComp s₄ (s₅ ≫ s₆) X).inv ▷ (braid Y₆ X)) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X) ≫ (s₄ ⊗ₘ 𝟙 X)) ◁ ((tensorRightComp s₅ s₆ X).inv ▷ (braid Y₆ X)) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X) ≫ (s₄ ⊗ₘ 𝟙 X) ≫ (s₅ ⊗ₘ 𝟙 X)) ◁ ((braidNat s₆ (𝟙 X)).hom) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X) ≫ (s₄ ⊗ₘ 𝟙 X)) ◁ ((braidNat s₅ (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ s₆))) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X)) ◁ ((braidNat s₄ (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ s₅) ≫ (𝟙 X ⊗ₘ s₆))) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X)) ◁ ((braidNat s₃ (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ s₄) ≫ (𝟙 X ⊗ₘ s₅) ≫ (𝟙 X ⊗ₘ s₆))) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X)) ◁ ((braidNat s₂ (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ s₃) ≫ (𝟙 X ⊗ₘ s₄) ≫ (𝟙 X ⊗ₘ s₅) ≫ (𝟙 X ⊗ₘ s₆))) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X) ≫ braid Y₁ X ≫ (𝟙 X ⊗ₘ s₂) ≫ (𝟙 X ⊗ₘ s₃) ≫ (𝟙 X ⊗ₘ s₄)) ◁ ((tensorLeftComp X s₅ s₆).hom) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X) ≫ braid Y₁ X ≫ (𝟙 X ⊗ₘ s₂) ≫ (𝟙 X ⊗ₘ s₃)) ◁ ((tensorLeftComp X s₄ (s₅ ≫ s₆)).hom) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X) ≫ braid Y₁ X ≫ (𝟙 X ⊗ₘ s₂)) ◁ ((tensorLeftComp X s₃ (s₄ ≫ s₅ ≫ s₆)).hom) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X) ≫ braid Y₁ X) ◁ ((tensorLeftComp X s₂ (s₃ ≫ s₄ ≫ s₅ ≫ s₆)).hom) ⊗≫
      (braidNat s₁ (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ (s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆))) ⊗≫
      (braid Y₀ X) ◁ ((tensorLeftComp X s₁ (s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆)).hom) ⊗≫
      𝟙 (braid Y₀ X ≫ (𝟙 X ⊗ₘ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆))) =
      𝟙 (((s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆) ⊗ₘ 𝟙 X) ≫ braid Y₆ X) ⊗≫
      (tensorRightComp s₁ (s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆) X).inv ▷ (braid Y₆ X) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X)) ◁ ((tensorRightComp s₂ (s₃ ≫ s₄ ≫ s₅ ≫ s₆) X).inv ▷ (braid Y₆ X)) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X)) ◁ ((tensorRightComp s₃ (s₄ ≫ s₅ ≫ s₆) X).inv ▷ (braid Y₆ X)) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X)) ◁ ((tensorRightComp s₄ (s₅ ≫ s₆) X).inv ▷ (braid Y₆ X)) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X) ≫ (s₄ ⊗ₘ 𝟙 X)) ◁ ((tensorRightComp s₅ s₆ X).inv ▷ (braid Y₆ X)) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X) ≫ (s₄ ⊗ₘ 𝟙 X) ≫ (s₅ ⊗ₘ 𝟙 X)) ◁ ((braidNat s₆ (𝟙 X)).hom) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X) ≫ (s₄ ⊗ₘ 𝟙 X)) ◁ ((braidNat s₅ (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ s₆))) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X)) ◁ ((braidNat s₄ (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ s₅) ≫ (𝟙 X ⊗ₘ s₆))) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X)) ◁ ((braidNat s₃ (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ s₄) ≫ (𝟙 X ⊗ₘ s₅) ≫ (𝟙 X ⊗ₘ s₆))) ⊗≫
      ((s₁ ⊗ₘ 𝟙 X)) ◁ ((braidNat s₂ (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ s₃) ≫ (𝟙 X ⊗ₘ s₄) ≫ (𝟙 X ⊗ₘ s₅) ≫ (𝟙 X ⊗ₘ s₆))) ⊗≫
      (braidNat s₁ (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ s₂) ≫ (𝟙 X ⊗ₘ s₃) ≫ (𝟙 X ⊗ₘ s₄) ≫ (𝟙 X ⊗ₘ s₅) ≫ (𝟙 X ⊗ₘ s₆)) ⊗≫
      (braid Y₀ X ≫ (𝟙 X ⊗ₘ s₁) ≫ (𝟙 X ⊗ₘ s₂) ≫ (𝟙 X ⊗ₘ s₃) ≫ (𝟙 X ⊗ₘ s₄)) ◁ ((tensorLeftComp X s₅ s₆).hom) ⊗≫
      (braid Y₀ X ≫ (𝟙 X ⊗ₘ s₁) ≫ (𝟙 X ⊗ₘ s₂) ≫ (𝟙 X ⊗ₘ s₃)) ◁ ((tensorLeftComp X s₄ (s₅ ≫ s₆)).hom) ⊗≫
      (braid Y₀ X ≫ (𝟙 X ⊗ₘ s₁) ≫ (𝟙 X ⊗ₘ s₂)) ◁ ((tensorLeftComp X s₃ (s₄ ≫ s₅ ≫ s₆)).hom) ⊗≫
      (braid Y₀ X ≫ (𝟙 X ⊗ₘ s₁)) ◁ ((tensorLeftComp X s₂ (s₃ ≫ s₄ ≫ s₅ ≫ s₆)).hom) ⊗≫
      (braid Y₀ X) ◁ ((tensorLeftComp X s₁ (s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆)).hom) ⊗≫
      𝟙 (braid Y₀ X ≫ (𝟙 X ⊗ₘ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆))) := by
  calc _ = 𝟙 (((s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆) ⊗ₘ 𝟙 X) ≫ braid Y₆ X) ⊗≫
        (tensorRightComp s₁ (s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆) X).inv ▷ (braid Y₆ X) ⊗≫
        ((s₁ ⊗ₘ 𝟙 X)) ◁ ((tensorRightComp s₂ (s₃ ≫ s₄ ≫ s₅ ≫ s₆) X).inv ▷ (braid Y₆ X)) ⊗≫
        ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X)) ◁ ((tensorRightComp s₃ (s₄ ≫ s₅ ≫ s₆) X).inv ▷ (braid Y₆ X)) ⊗≫
        ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X)) ◁ ((tensorRightComp s₄ (s₅ ≫ s₆) X).inv ▷ (braid Y₆ X)) ⊗≫
        ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X) ≫ (s₄ ⊗ₘ 𝟙 X)) ◁ ((tensorRightComp s₅ s₆ X).inv ▷ (braid Y₆ X)) ⊗≫
        ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X) ≫ (s₄ ⊗ₘ 𝟙 X) ≫ (s₅ ⊗ₘ 𝟙 X)) ◁ ((braidNat s₆ (𝟙 X)).hom) ⊗≫
        ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X) ≫ (s₄ ⊗ₘ 𝟙 X)) ◁ ((braidNat s₅ (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ s₆))) ⊗≫
        ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X)) ◁ ((braidNat s₄ (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ s₅) ≫ (𝟙 X ⊗ₘ s₆))) ⊗≫
        ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X)) ◁ ((braidNat s₃ (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ s₄) ≫ (𝟙 X ⊗ₘ s₅) ≫ (𝟙 X ⊗ₘ s₆))) ⊗≫
        ((s₁ ⊗ₘ 𝟙 X)) ◁ ((braidNat s₂ (𝟙 X)).hom ▷ ((𝟙 X ⊗ₘ s₃) ≫ (𝟙 X ⊗ₘ s₄) ≫ (𝟙 X ⊗ₘ s₅) ≫ (𝟙 X ⊗ₘ s₆))) ⊗≫
        (_ ◁ (𝟙 ((𝟙 X ⊗ₘ s₂) ≫ (𝟙 X ⊗ₘ s₃) ≫ (𝟙 X ⊗ₘ s₄) ≫ (𝟙 X ⊗ₘ s₅) ≫ (𝟙 X ⊗ₘ s₆)) ⊗≫ ((𝟙 X ⊗ₘ s₂) ≫ (𝟙 X ⊗ₘ s₃) ≫ (𝟙 X ⊗ₘ s₄)) ◁ ((tensorLeftComp X s₅ s₆).hom) ⊗≫ ((𝟙 X ⊗ₘ s₂) ≫ (𝟙 X ⊗ₘ s₃)) ◁ ((tensorLeftComp X s₄ (s₅ ≫ s₆)).hom) ⊗≫ ((𝟙 X ⊗ₘ s₂)) ◁ ((tensorLeftComp X s₃ (s₄ ≫ s₅ ≫ s₆)).hom) ⊗≫ (tensorLeftComp X s₂ (s₃ ≫ s₄ ≫ s₅ ≫ s₆)).hom ⊗≫ 𝟙 ((𝟙 X ⊗ₘ (s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆)))) ≫ (braidNat s₁ (𝟙 X)).hom ▷ _) ⊗≫
        (braid Y₀ X) ◁ ((tensorLeftComp X s₁ (s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆)).hom) ⊗≫
        𝟙 (braid Y₀ X ≫ (𝟙 X ⊗ₘ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆))) := by bicategory
    _ = _ := by
      conv_lhs => rw [whisker_exchange]
      bicategory

end BraidedMonoidalBicategory
end Cattrace

