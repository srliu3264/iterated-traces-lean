import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3GBo
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3GBm9a
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3GBm9b
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3GBm9c
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3GBm9d
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3GBm10
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3GBm11

/-!
# Region 6f₃GBsC: brick GB, stage C

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand RB, 2026-11-18; DESIGN57.md §7.5.D'''' brick GB, `gbLHS_eq_frame` of Region6f3GB). The rewrite chain, part 3: the S-story (`gb_m9a`–`gb_m9d`), move 10, the frame opened (`gb_m11`, `gb_openR`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- (GB, stage C) The S-story, the tail cells pass the head cells and the pentagonator, the frame opened. -/
theorem gb_stageC (R R' S S' : B) :
    (𝟙 (((((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ≫ assoc S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ assoc R' R S) ≫ ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R))) ≫ (𝟙 S' ⊗ₘ assoc S R' R)) ≫ assocInv S' S (R' ⊗ R)) ⊗≫ ((𝟙 (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R)) ⊗≫
      (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R) ≫ (𝟙 S' ⊗ₘ assoc S R' R)) ◁ ((blockBraidHalfRBackTailMate R R' S S').inv) ⊗≫
      (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R)) ◁ (((whiskerLeftEquivUnit S' (assocUnit S R' R)).inv) ▷ (blockBraidBack R' R S' S)) ⊗≫
      𝟙 (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R) ≫ blockBraidBack R' R S' S)) ⊗≫ 𝟙 (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R) ≫ blockBraidBack R' R S' S))) ≫
    (𝟙 (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R) ≫ blockBraidBack R' R S' S) ⊗≫ ((𝟙 (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R) ≫ blockBraidBack R' R S' S) ⊗≫
      (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ◁ (tensorRightComp (assocInv R' S' R) (braid R' S' ⊗ₘ 𝟙 R) S).hom) ▷ ((assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R) ≫ blockBraidBack R' R S' S) ⊗≫
      ((tensorRightComp (𝟙 R' ⊗ₘ braid R S') (assocInv R' S' R ≫ (braid R' S' ⊗ₘ 𝟙 R)) S).hom) ▷ ((assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R) ≫ blockBraidBack R' R S' S) ⊗≫
      (((tensorFun B).map₂Iso ((hexS R' R S').prod (Iso.refl (𝟙 S)))).inv) ▷ ((assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R) ≫ blockBraidBack R' R S' S) ⊗≫
      ((tensorRightComp (assocInv R' R S') (braid (R' ⊗ R) S' ≫ assocInv S' R' R) S).inv) ▷ ((assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R) ≫ blockBraidBack R' R S' S) ⊗≫
      ((assocInv R' R S' ⊗ₘ 𝟙 S) ◁ (tensorRightComp (braid (R' ⊗ R) S') (assocInv S' R' R) S).inv) ▷ ((assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R) ≫ blockBraidBack R' R S' S) ⊗≫
      ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ (braid (R' ⊗ R) S' ⊗ₘ 𝟙 S)) ◁ (((whiskerRightEquivCounit (assocCounit S' R' R) S).hom) ▷ (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R) ≫ blockBraidBack R' R S' S)) ⊗≫
      ((assocInv R' R S' ⊗ₘ 𝟙 S)) ◁ (((blockBraidAssocFrontHalfRHead R R' S S').inv) ▷ ((braid (R' ⊗ R) S' ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R) ≫ blockBraidBack R' R S' S)) ⊗≫
      ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ (braid (R' ⊗ R) S' ⊗ₘ 𝟙 S)) ◁ (((whiskerRightEquivCounit (assocCounit S' R' R) S).inv) ▷ (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R) ≫ blockBraidBack R' R S' S)) ⊗≫
      ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S) ◁ (((assocInv R' R S' ⊗ₘ 𝟙 S) ◁ (tensorRightComp (braid (R' ⊗ R) S') (assocInv S' R' R) S).hom) ▷ ((assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R) ≫ blockBraidBack R' R S' S)) ⊗≫
      ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S) ◁ (((tensorRightComp (assocInv R' R S') (braid (R' ⊗ R) S' ≫ assocInv S' R' R) S).hom) ▷ ((assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R) ≫ blockBraidBack R' R S' S)) ⊗≫
      ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S) ◁ ((((tensorFun B).map₂Iso ((hexS R' R S').prod (Iso.refl (𝟙 S)))).hom) ▷ ((assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R) ≫ blockBraidBack R' R S' S)) ⊗≫
      ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S) ◁ (((tensorRightComp (𝟙 R' ⊗ₘ braid R S') (assocInv R' S' R ≫ (braid R' S' ⊗ₘ 𝟙 R)) S).inv) ▷ ((assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R) ≫ blockBraidBack R' R S' S)) ⊗≫
      ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S) ◁ ((((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ◁ (tensorRightComp (assocInv R' S' R) (braid R' S' ⊗ₘ 𝟙 R) S).inv) ▷ ((assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R) ≫ blockBraidBack R' R S' S)) ⊗≫
      ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ ((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) ◁ (((pentagonator S' R' R S).hom) ▷ ((𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R) ≫ blockBraidBack R' R S' S)) ⊗≫
      𝟙 ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ ((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S ≫ assoc S' R' (R ⊗ S) ≫ (𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R) ≫ blockBraidBack R' R S' S)) ⊗≫ 𝟙 ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ blockBraidWordR R' R S' S ≫ blockBraidBack R' R S' S))) =
    (cyclicShiftGBFrame R R' S S').hom := by
  rw [gb_m9a R R' S S', gb_m9b R R' S S', gb_m9c R R' S S', gb_m9d R R' S S', gb_m10 R R' S S', gb_m11 R R' S S', gb_openR]


end BraidedMonoidalBicategory
end Cattrace
