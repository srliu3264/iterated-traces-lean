import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fTPBv
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fTPBf
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate

/-!
# Region 6fTPBm₅: brick PB'Θ, the frame opened

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand RB, 2026-11-18; DESIGN57.md §7.5.D''Θ pair 4, brick PB'Θ, `thetaPBpLHS_eq_frame` of Region6fTPB). The frame cells in block form are `cyclicShiftThetaPBpFrame` opened to its atoms; pure coherence.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 4000000 in
/-- (PB'Θ, final) The frame cells in block form are the frame opened. -/
theorem tpb_m5 (R R' S S' : B) :
    (𝟙 ((𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≫ (assocInv R R' (S' ⊗ S)) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (assocInv (R' ⊗ R) S' S)) ⊗≫ ((𝟙 ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ braid S' R' ⊗ₘ 𝟙 S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R' ⊗ R) S' S) ⊗≫
      ((whiskerLeftEquivCounit R (assocCounit S' S R')).hom) ▷ ((𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ braid S' R' ⊗ₘ 𝟙 S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R' ⊗ R) S' S) ⊗≫
      ((𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ braid S' R' ⊗ₘ 𝟙 S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S)) ◁ (((tensorIdRight (braid R R') S' S).inv) ▷ (assocInv (R' ⊗ R) S' S)) ⊗≫
      ((𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ braid S' R' ⊗ₘ 𝟙 S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S)) ◁ ((assocInvNat (braid R R') (𝟙 S') (𝟙 S)).hom) ⊗≫
      ((𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ braid S' R' ⊗ₘ 𝟙 S)) ◁ (((pentRevShift R R' S' S).inv) ▷ (((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))) ⊗≫
      ((𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ≫ (𝟙 R ⊗ₘ assocInv S' R' S)) ◁ (((assocInvNat (𝟙 R) (braid S' R') (𝟙 S)).hom) ▷ ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))) ⊗≫
      𝟙 ((𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))) ⊗≫ 𝟙 (blockStrandWord R S' S R'))) =
    (𝟙 R ⊗ₘ assocInv S' S R') ◁ (α_ (𝟙 R ⊗ₘ assoc S' S R') (((𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S)) (assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R' ⊗ R) S' S)).hom ≫
      (𝟙 R ⊗ₘ assocInv S' S R') ◁ (𝟙 R ⊗ₘ assoc S' S R') ◁ (α_ ((𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ braid S' R' ⊗ₘ 𝟙 S)) (𝟙 R ⊗ₘ assoc R' S' S) (assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R' ⊗ R) S' S)).hom ≫
      (𝟙 R ⊗ₘ assocInv S' S R') ◁ (𝟙 R ⊗ₘ assoc S' S R') ◁ (α_ (𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ braid S' R' ⊗ₘ 𝟙 S)) ((𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R' ⊗ R) S' S)).hom ≫
      (𝟙 R ⊗ₘ assocInv S' S R') ◁ (𝟙 R ⊗ₘ assoc S' S R') ◁ (𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ◁ (α_ (𝟙 R ⊗ₘ assocInv S' R' S) (𝟙 R ⊗ₘ braid S' R' ⊗ₘ 𝟙 S) ((𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R' ⊗ R) S' S)).hom ≫
      (α_ (𝟙 R ⊗ₘ assocInv S' S R') (𝟙 R ⊗ₘ assoc S' S R') ((𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ braid S' R' ⊗ₘ 𝟙 S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R' ⊗ R) S' S)).inv ≫
      (whiskerLeftEquivCounit R (assocCounit S' S R')).hom ▷ ((𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ braid S' R' ⊗ₘ 𝟙 S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R' ⊗ R) S' S) ≫
      (λ_ ((𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ braid S' R' ⊗ₘ 𝟙 S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R' ⊗ R) S' S)).hom ≫
      (𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ◁ (𝟙 R ⊗ₘ assocInv S' R' S) ◁ (𝟙 R ⊗ₘ braid S' R' ⊗ₘ 𝟙 S) ◁ (α_ (𝟙 R ⊗ₘ assoc R' S' S) (assocInv R R' (S' ⊗ S)) ((braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R' ⊗ R) S' S)).inv ≫
      (𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ◁ (𝟙 R ⊗ₘ assocInv S' R' S) ◁ (α_ (𝟙 R ⊗ₘ braid S' R' ⊗ₘ 𝟙 S) ((𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S)) ((braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R' ⊗ R) S' S)).inv ≫
      (𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ◁ (α_ (𝟙 R ⊗ₘ assocInv S' R' S) ((𝟙 R ⊗ₘ braid S' R' ⊗ₘ 𝟙 S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S)) ((braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R' ⊗ R) S' S)).inv ≫
      (α_ (𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ braid S' R' ⊗ₘ 𝟙 S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S)) ((braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R' ⊗ R) S' S)).inv ≫
      ((𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ braid S' R' ⊗ₘ 𝟙 S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S)) ◁ (tensorIdRight (braid R R') S' S).inv ▷ assocInv (R' ⊗ R) S' S ≫
      ((𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ braid S' R' ⊗ₘ 𝟙 S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S)) ◁ (assocInvNat (braid R R') (𝟙 S') (𝟙 S)).hom ≫
      (α_ (𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ braid S' R' ⊗ₘ 𝟙 S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S)) (assocInv (R ⊗ R') S' S ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))).hom ≫
      (𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ◁ (α_ (𝟙 R ⊗ₘ assocInv S' R' S) ((𝟙 R ⊗ₘ braid S' R' ⊗ₘ 𝟙 S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S)) (assocInv (R ⊗ R') S' S ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))).hom ≫
      (𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ◁ (𝟙 R ⊗ₘ assocInv S' R' S) ◁ (α_ (𝟙 R ⊗ₘ braid S' R' ⊗ₘ 𝟙 S) ((𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S)) (assocInv (R ⊗ R') S' S ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))).hom ≫
      (𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ◁ (𝟙 R ⊗ₘ assocInv S' R' S) ◁ (𝟙 R ⊗ₘ braid S' R' ⊗ₘ 𝟙 S) ◁ (α_ (𝟙 R ⊗ₘ assoc R' S' S) (assocInv R R' (S' ⊗ S)) (assocInv (R ⊗ R') S' S ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))).hom ≫
      (𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ◁ (𝟙 R ⊗ₘ assocInv S' R' S) ◁ (𝟙 R ⊗ₘ braid S' R' ⊗ₘ 𝟙 S) ◁ (𝟙 R ⊗ₘ assoc R' S' S) ◁ (α_ (assocInv R R' (S' ⊗ S)) (assocInv (R ⊗ R') S' S) ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)).inv ≫
      (𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ◁ (𝟙 R ⊗ₘ assocInv S' R' S) ◁ (𝟙 R ⊗ₘ braid S' R' ⊗ₘ 𝟙 S) ◁ (α_ (𝟙 R ⊗ₘ assoc R' S' S) (assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S) ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)).inv ≫
      (𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ◁ (α_ (𝟙 R ⊗ₘ assocInv S' R' S) (𝟙 R ⊗ₘ braid S' R' ⊗ₘ 𝟙 S) (((𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))).inv ≫
      (α_ (𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ braid S' R' ⊗ₘ 𝟙 S)) (((𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))).inv ≫
      ((𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ braid S' R' ⊗ₘ 𝟙 S)) ◁ (pentRevShift R R' S' S).inv ▷ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫
      (α_ (𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ braid S' R' ⊗ₘ 𝟙 S)) ((assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))).hom ≫
      (𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ◁ (α_ (𝟙 R ⊗ₘ assocInv S' R' S) (𝟙 R ⊗ₘ braid S' R' ⊗ₘ 𝟙 S) ((assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))).hom ≫
      (𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ◁ (𝟙 R ⊗ₘ assocInv S' R' S) ◁ (𝟙 R ⊗ₘ braid S' R' ⊗ₘ 𝟙 S) ◁ (α_ (assocInv R (R' ⊗ S') S) (assocInv R R' S' ⊗ₘ 𝟙 S) ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)).hom ≫
      (𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ◁ (𝟙 R ⊗ₘ assocInv S' R' S) ◁ (α_ (𝟙 R ⊗ₘ braid S' R' ⊗ₘ 𝟙 S) (assocInv R (R' ⊗ S') S) ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))).inv ≫
      (α_ (𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') (𝟙 R ⊗ₘ assocInv S' R' S) (((𝟙 R ⊗ₘ braid S' R' ⊗ₘ 𝟙 S) ≫ assocInv R (R' ⊗ S') S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))).inv ≫
      ((𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ≫ (𝟙 R ⊗ₘ assocInv S' R' S)) ◁ (assocInvNat (𝟙 R) (braid S' R') (𝟙 S)).hom ▷ ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≫
      (α_ (𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') (𝟙 R ⊗ₘ assocInv S' R' S) ((assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S)) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))).hom ≫
      (𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ◁ (𝟙 R ⊗ₘ assocInv S' R' S) ◁ (α_ (assocInv R (S' ⊗ R') S) ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))).hom := by
  bicategory


end BraidedMonoidalBicategory
end Cattrace
