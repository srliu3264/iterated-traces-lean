import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3GBz
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3f4

/-!
# Region 6f₃GBm₈ᵈ: brick GB, S'-story (d)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand RB, 2026-11-18; DESIGN57.md §7.5.D'''' brick GB, `gbLHS_eq_frame` of Region6f3GB). The opening of `S' ⊗ hexSTgt R' R S` meets its re-closing: fusion, `S' ⊗ hexS⁻¹`, unfusion and back cancel (ten adjacent inverse pairs).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 4000000 in
/-- (GB, S'-story d) The opening of `S' ⊗ hexSTgt R' R S` meets its re-closing: fusion, `S' ⊗ hexS⁻¹`, unfusion and back cancel. -/
theorem gb_m8d (R R' S S' : B) :
    (𝟙 (((((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ≫ assoc S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ assoc R' R S) ≫ ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R))) ≫ (𝟙 S' ⊗ₘ assoc S R' R)) ≫ assocInv S' S (R' ⊗ R)) ⊗≫ ((𝟙 (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R)) ⊗≫
      (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R) ≫ (𝟙 S' ⊗ₘ assoc S R' R)) ◁ ((blockBraidHalfRBackTailMate R R' S S').inv) ⊗≫
      (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R)) ◁ (((whiskerLeftEquivUnit S' (assocUnit S R' R)).inv) ▷ (blockBraidBack R' R S' S)) ⊗≫
      (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S)) ◁ (((𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ◁ (tensorLeftComp S' (assocInv R' S R) (braid R' S ⊗ₘ 𝟙 R)).hom) ▷ (blockBraidBack R' R S' S)) ⊗≫
      (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S)) ◁ (((tensorLeftComp S' (𝟙 R' ⊗ₘ braid R S) (assocInv R' S R ≫ (braid R' S ⊗ₘ 𝟙 R))).hom) ▷ (blockBraidBack R' R S' S)) ⊗≫
      (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S)) ◁ ((((tensorFun B).map₂Iso ((Iso.refl (𝟙 S')).prod (hexS R' R S))).inv) ▷ (blockBraidBack R' R S' S)) ⊗≫
      (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S)) ◁ (((tensorLeftComp S' (assocInv R' R S) (braid (R' ⊗ R) S ≫ assocInv S R' R)).inv) ▷ (blockBraidBack R' R S' S)) ⊗≫
      (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S)) ◁ (((𝟙 S' ⊗ₘ assocInv R' R S) ◁ (tensorLeftComp S' (braid (R' ⊗ R) S) (assocInv S R' R)).inv) ▷ (blockBraidBack R' R S' S)) ⊗≫
      (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S)) ◁ (((𝟙 S' ⊗ₘ assocInv R' R S) ◁ (tensorLeftComp S' (braid (R' ⊗ R) S) (assocInv S R' R)).hom) ▷ (blockBraidBack R' R S' S)) ⊗≫
      (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S)) ◁ (((tensorLeftComp S' (assocInv R' R S) (braid (R' ⊗ R) S ≫ assocInv S R' R)).hom) ▷ (blockBraidBack R' R S' S)) ⊗≫
      (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S)) ◁ ((((tensorFun B).map₂Iso ((Iso.refl (𝟙 S')).prod (hexS R' R S))).hom) ▷ (blockBraidBack R' R S' S)) ⊗≫
      (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S)) ◁ (((tensorLeftComp S' (𝟙 R' ⊗ₘ braid R S) (assocInv R' S R ≫ (braid R' S ⊗ₘ 𝟙 R))).inv) ▷ (blockBraidBack R' R S' S)) ⊗≫
      (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S)) ◁ (((𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ◁ (tensorLeftComp S' (assocInv R' S R) (braid R' S ⊗ₘ 𝟙 R)).inv) ▷ (blockBraidBack R' R S' S)) ⊗≫
      𝟙 (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R) ≫ blockBraidBack R' R S' S)) ⊗≫ 𝟙 (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R) ≫ blockBraidBack R' R S' S))) =
    (𝟙 (((((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ≫ assoc S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ assoc R' R S) ≫ ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R))) ≫ (𝟙 S' ⊗ₘ assoc S R' R)) ≫ assocInv S' S (R' ⊗ R)) ⊗≫ ((𝟙 (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R)) ⊗≫
      (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R) ≫ (𝟙 S' ⊗ₘ assoc S R' R)) ◁ ((blockBraidHalfRBackTailMate R R' S S').inv) ⊗≫
      (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R)) ◁ (((whiskerLeftEquivUnit S' (assocUnit S R' R)).inv) ▷ (blockBraidBack R' R S' S)) ⊗≫
      𝟙 (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R) ≫ blockBraidBack R' R S' S)) ⊗≫ 𝟙 (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R) ≫ blockBraidBack R' R S' S))) := by
  calc _ = 𝟙 _ ⊗≫
        (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R) ≫ (𝟙 S' ⊗ₘ assoc S R' R)) ◁ ((blockBraidHalfRBackTailMate R R' S S').inv) ⊗≫ (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R)) ◁ (((whiskerLeftEquivUnit S' (assocUnit S R' R)).inv) ▷ (blockBraidBack R' R S' S)) ⊗≫
        (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S)) ◁ ((((𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ◁ (tensorLeftComp S' (assocInv R' S R) (braid R' S ⊗ₘ 𝟙 R)).hom) ≫ ((tensorLeftComp S' (𝟙 R' ⊗ₘ braid R S) (assocInv R' S R ≫ (braid R' S ⊗ₘ 𝟙 R))).hom) ≫ (((tensorFun B).map₂Iso ((Iso.refl (𝟙 S')).prod (hexS R' R S))).inv) ≫ ((tensorLeftComp S' (assocInv R' R S) (braid (R' ⊗ R) S ≫ assocInv S R' R)).inv) ≫ ((𝟙 S' ⊗ₘ assocInv R' R S) ◁ (tensorLeftComp S' (braid (R' ⊗ R) S) (assocInv S R' R)).inv) ≫ ((𝟙 S' ⊗ₘ assocInv R' R S) ◁ (tensorLeftComp S' (braid (R' ⊗ R) S) (assocInv S R' R)).hom) ≫ ((tensorLeftComp S' (assocInv R' R S) (braid (R' ⊗ R) S ≫ assocInv S R' R)).hom) ≫ (((tensorFun B).map₂Iso ((Iso.refl (𝟙 S')).prod (hexS R' R S))).hom) ≫ ((tensorLeftComp S' (𝟙 R' ⊗ₘ braid R S) (assocInv R' S R ≫ (braid R' S ⊗ₘ 𝟙 R))).inv) ≫ ((𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ◁ (tensorLeftComp S' (assocInv R' S R) (braid R' S ⊗ₘ 𝟙 R)).inv)) ▷ (blockBraidBack R' R S' S)) ⊗≫
        𝟙 _ := by
          bicategory
    _ = _ := by
          simp only [Category.assoc, whiskerLeft_inv_hom_assoc, whiskerLeft_hom_inv_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv, whiskerLeft_inv_hom, Iso.inv_hom_id, Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id]
          bicategory


end BraidedMonoidalBicategory
end Cattrace
