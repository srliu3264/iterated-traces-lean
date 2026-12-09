import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3GBz
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3f4
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate

/-!
# Region 6f₃GBc₂: brick GB, the left-hand side in block form (atoms 37–58)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand RB, 2026-11-18; DESIGN57.md §7.5.D'''' brick GB, `gbLHS_eq_frame` of Region6f3GB). B2's two frame cells inverted, `(blockBraidHalfRBackTailMate)⁻¹` and `(blockBraidAssocFrontHalfRHead)⁻¹`, as blocks; pure coherence.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 4000000 in
/-- (GB, conversion 2) Atoms 37–58 — B2's two frame cells inverted — in block form. -/
theorem gb_c2 (R R' S S' : B) :
    (α_ (assocInv R' R S' ⊗ₘ 𝟙 S) (braid (R' ⊗ R) S' ⊗ₘ 𝟙 S) (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))).hom ≫
      (assocInv R' R S' ⊗ₘ 𝟙 S) ◁ (braid (R' ⊗ R) S' ⊗ₘ 𝟙 S) ◁ (α_ (assoc S' (R' ⊗ R) S) (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) (assocInv S' S (R' ⊗ R))).inv ≫
      (assocInv R' R S' ⊗ₘ 𝟙 S) ◁ (α_ (braid (R' ⊗ R) S' ⊗ₘ 𝟙 S) (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S)) (assocInv S' S (R' ⊗ R))).inv ≫
      (α_ (assocInv R' R S' ⊗ₘ 𝟙 S) (hexRTgt (R' ⊗ R) S' S) (assocInv S' S (R' ⊗ R))).inv ≫
      ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ hexRTgt (R' ⊗ R) S' S) ◁ (blockBraidHalfRBackTailMate R R' S S').inv ≫
      (α_ (assocInv R' R S' ⊗ₘ 𝟙 S) (hexRTgt (R' ⊗ R) S' S) ((𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S)).hom ≫
      (assocInv R' R S' ⊗ₘ 𝟙 S) ◁ (α_ (braid (R' ⊗ R) S' ⊗ₘ 𝟙 S) (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S)) ((𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S)).hom ≫
      (assocInv R' R S' ⊗ₘ 𝟙 S) ◁ (α_ (braid (R' ⊗ R) S' ⊗ₘ 𝟙 S) (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S)) ((𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S)).inv ≫
      (assocInv R' R S' ⊗ₘ 𝟙 S) ◁ (λ_ (hexRTgt (R' ⊗ R) S' S ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S)).inv ≫
      (assocInv R' R S' ⊗ₘ 𝟙 S) ◁ (blockBraidAssocFrontHalfRHead R R' S S').inv ▷ (hexRTgt (R' ⊗ R) S' S ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S) ≫
      (assocInv R' R S' ⊗ₘ 𝟙 S) ◁ (α_ (assoc (R' ⊗ R) S' S) (blockBraidFront R' R S' S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) (hexRTgt (R' ⊗ R) S' S ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S)).hom ≫
      (assocInv R' R S' ⊗ₘ 𝟙 S) ◁ assoc (R' ⊗ R) S' S ◁ (α_ (blockBraidFront R' R S' S) (assocInv R' R S' ⊗ₘ 𝟙 S) (hexRTgt (R' ⊗ R) S' S ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S)).hom ≫
      (assocInv R' R S' ⊗ₘ 𝟙 S) ◁ assoc (R' ⊗ R) S' S ◁ (α_ (assoc R' R (S' ⊗ S)) ((𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S) ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ hexRTgt (R' ⊗ R) S' S ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S)).hom ≫
      (assocInv R' R S' ⊗ₘ 𝟙 S) ◁ assoc (R' ⊗ R) S' S ◁ assoc R' R (S' ⊗ S) ◁ (α_ (𝟙 R' ⊗ₘ assocInv R S' S) (assocInv R' (R ⊗ S') S) ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ hexRTgt (R' ⊗ R) S' S ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S)).hom ≫
      (assocInv R' R S' ⊗ₘ 𝟙 S) ◁ assoc (R' ⊗ R) S' S ◁ assoc R' R (S' ⊗ S) ◁ (𝟙 R' ⊗ₘ assocInv R S' S) ◁ assocInv R' (R ⊗ S') S ◁ (assocInv R' R S' ⊗ₘ 𝟙 S) ◁ (α_ (braid (R' ⊗ R) S' ⊗ₘ 𝟙 S) (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S)) ((𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S)).hom ≫
      (assocInv R' R S' ⊗ₘ 𝟙 S) ◁ assoc (R' ⊗ R) S' S ◁ assoc R' R (S' ⊗ S) ◁ (𝟙 R' ⊗ₘ assocInv R S' S) ◁ assocInv R' (R ⊗ S') S ◁ (assocInv R' R S' ⊗ₘ 𝟙 S) ◁ (braid (R' ⊗ R) S' ⊗ₘ 𝟙 S) ◁ (α_ (assoc S' (R' ⊗ R) S) (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ((𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S)).hom ≫
      (assocInv R' R S' ⊗ₘ 𝟙 S) ◁ assoc (R' ⊗ R) S' S ◁ assoc R' R (S' ⊗ S) ◁ (𝟙 R' ⊗ₘ assocInv R S' S) ◁ assocInv R' (R ⊗ S') S ◁ (assocInv R' R S' ⊗ₘ 𝟙 S) ◁ (braid (R' ⊗ R) S' ⊗ₘ 𝟙 S) ◁ assoc S' (R' ⊗ R) S ◁ (α_ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) (𝟙 S' ⊗ₘ assocInv S R' R) (blockBraidBack R' R S' S)).inv ≫
      (assocInv R' R S' ⊗ₘ 𝟙 S) ◁ assoc (R' ⊗ R) S' S ◁ assoc R' R (S' ⊗ S) ◁ (𝟙 R' ⊗ₘ assocInv R S' S) ◁ assocInv R' (R ⊗ S') S ◁ (assocInv R' R S' ⊗ₘ 𝟙 S) ◁ (braid (R' ⊗ R) S' ⊗ₘ 𝟙 S) ◁ (α_ (assoc S' (R' ⊗ R) S) ((𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) (blockBraidBack R' R S' S)).inv ≫
      (assocInv R' R S' ⊗ₘ 𝟙 S) ◁ assoc (R' ⊗ R) S' S ◁ assoc R' R (S' ⊗ S) ◁ (𝟙 R' ⊗ₘ assocInv R S' S) ◁ assocInv R' (R ⊗ S') S ◁ (assocInv R' R S' ⊗ₘ 𝟙 S) ◁ (α_ (braid (R' ⊗ R) S' ⊗ₘ 𝟙 S) (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) (blockBraidBack R' R S' S)).inv ≫
      (assocInv R' R S' ⊗ₘ 𝟙 S) ◁ assoc (R' ⊗ R) S' S ◁ assoc R' R (S' ⊗ S) ◁ (𝟙 R' ⊗ₘ assocInv R S' S) ◁ assocInv R' (R ⊗ S') S ◁ (α_ (assocInv R' R S' ⊗ₘ 𝟙 S) ((braid (R' ⊗ R) S' ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) (blockBraidBack R' R S' S)).inv ≫
      (assocInv R' R S' ⊗ₘ 𝟙 S) ◁ assoc (R' ⊗ R) S' S ◁ assoc R' R (S' ⊗ S) ◁ (α_ (𝟙 R' ⊗ₘ assocInv R S' S) (assocInv R' (R ⊗ S') S) (blockBraidHalfR R' R S' S ≫ blockBraidBack R' R S' S)).inv ≫
      (assocInv R' R S' ⊗ₘ 𝟙 S) ◁ assoc (R' ⊗ R) S' S ◁ (α_ (assoc R' R (S' ⊗ S)) ((𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S) (blockBraidHalfR R' R S' S ≫ blockBraidBack R' R S' S)).inv =
    𝟙 _ ⊗≫ ((𝟙 ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ (braid (R' ⊗ R) S' ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R)) ⊗≫
      ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ (braid (R' ⊗ R) S' ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S)) ◁ ((blockBraidHalfRBackTailMate R R' S S').inv) ⊗≫
      ((assocInv R' R S' ⊗ₘ 𝟙 S)) ◁ (((blockBraidAssocFrontHalfRHead R R' S S').inv) ▷ ((braid (R' ⊗ R) S' ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S)) ⊗≫
      𝟙 ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ (braid (R' ⊗ R) S' ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S)) ⊗≫ 𝟙 _) := by
  bicategory


end BraidedMonoidalBicategory
end Cattrace
