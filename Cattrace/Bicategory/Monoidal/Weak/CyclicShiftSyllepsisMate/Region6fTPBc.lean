import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fTPBv
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fTPBf
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate

/-!
# Region 6fTPBc: brick PB'Θ, the left-hand side in block form

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand RB, 2026-11-18; DESIGN57.md §7.5.D''Θ pair 4, brick PB'Θ, `thetaPBpLHS_eq_frame` of Region6fTPB). The 41 atoms as `⊗≫`-blocks `ctx ◁ (cell ▷ ctx')`; pure coherence (`bicategory`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 4000000 in
/-- (PB'Θ, conversion) The opened left-hand side in block form. -/
theorem tpb_c (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv S' S R') ◁ ((𝟙 R ⊗ₘ assoc S' S R') ◁ ((𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ◁ (tensorLeftComp R (assocInv S' R' S) (braid S' R' ⊗ₘ 𝟙 S)).hom) ▷ (𝟙 R ⊗ₘ assoc R' S' S)) ▷ (assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R' ⊗ R) S' S) ≫
      (𝟙 R ⊗ₘ assocInv S' S R') ◁ ((𝟙 R ⊗ₘ assoc S' S R') ◁ (tensorLeftComp R (𝟙 S' ⊗ₘ braid S R') (assocInv S' R' S ≫ (braid S' R' ⊗ₘ 𝟙 S))).hom ▷ (𝟙 R ⊗ₘ assoc R' S' S)) ▷ (assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R' ⊗ R) S' S) ≫
      (𝟙 R ⊗ₘ assocInv S' S R') ◁ ((𝟙 R ⊗ₘ assoc S' S R') ◁ ((tensorFun B).map₂Iso ((Iso.refl (𝟙 R)).prod (hexS S' S R'))).inv ▷ (𝟙 R ⊗ₘ assoc R' S' S)) ▷ (assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R' ⊗ R) S' S) ≫
      (𝟙 R ⊗ₘ assocInv S' S R') ◁ ((𝟙 R ⊗ₘ assoc S' S R') ◁ (tensorLeftComp R (assocInv S' S R') (braid (S' ⊗ S) R' ≫ assocInv R' S' S)).inv ▷ (𝟙 R ⊗ₘ assoc R' S' S)) ▷ (assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R' ⊗ R) S' S) ≫
      (𝟙 R ⊗ₘ assocInv S' S R') ◁ ((𝟙 R ⊗ₘ assoc S' S R') ◁ ((𝟙 R ⊗ₘ assocInv S' S R') ◁ (tensorLeftComp R (braid (S' ⊗ S) R') (assocInv R' S' S)).inv) ▷ (𝟙 R ⊗ₘ assoc R' S' S)) ▷ (assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R' ⊗ R) S' S) ≫
      (𝟙 R ⊗ₘ assocInv S' S R') ◁ ((𝟙 R ⊗ₘ assoc S' S R') ◁ (α_ (𝟙 R ⊗ₘ assocInv S' S R') ((𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ (𝟙 R ⊗ₘ assocInv R' S' S)) (𝟙 R ⊗ₘ assoc R' S' S)).hom) ▷ (assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R' ⊗ R) S' S) ≫
      (𝟙 R ⊗ₘ assocInv S' S R') ◁ ((𝟙 R ⊗ₘ assoc S' S R') ◁ (𝟙 R ⊗ₘ assocInv S' S R') ◁ (α_ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') (𝟙 R ⊗ₘ assocInv R' S' S) (𝟙 R ⊗ₘ assoc R' S' S)).hom) ▷ (assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R' ⊗ R) S' S) ≫
      (𝟙 R ⊗ₘ assocInv S' S R') ◁ (α_ (𝟙 R ⊗ₘ assoc S' S R') (𝟙 R ⊗ₘ assocInv S' S R') ((𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ assoc R' S' S))).inv ▷ (assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R' ⊗ R) S' S) ≫
      (𝟙 R ⊗ₘ assocInv S' S R') ◁ (whiskerLeftEquivUnit R (assocUnit S' S R')).inv ▷ ((𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ▷ (assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R' ⊗ R) S' S) ≫
      (𝟙 R ⊗ₘ assocInv S' S R') ◁ (λ_ ((𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ assoc R' S' S))).hom ▷ (assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R' ⊗ R) S' S) ≫
      (𝟙 R ⊗ₘ assocInv S' S R') ◁ ((𝟙 R ⊗ₘ braid (S' ⊗ S) R') ◁ (whiskerLeftEquivCounit R (assocCounit R' S' S)).hom) ▷ (assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R' ⊗ R) S' S) ≫
      (𝟙 R ⊗ₘ assocInv S' S R') ◁ (ρ_ (𝟙 R ⊗ₘ braid (S' ⊗ S) R')).hom ▷ (assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R' ⊗ R) S' S) ≫
      (𝟙 R ⊗ₘ assocInv S' S R') ◁ (α_ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') (assocInv R R' (S' ⊗ S)) ((braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R' ⊗ R) S' S)).inv ≫
      (α_ (𝟙 R ⊗ₘ assocInv S' S R') ((𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S)) ((braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R' ⊗ R) S' S)).inv ≫
      ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S)) ◁ (tensorIdRight (braid R R') S' S).inv ▷ assocInv (R' ⊗ R) S' S ≫
      ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S)) ◁ (assocInvNat (braid R R') (𝟙 S') (𝟙 S)).hom ≫
      (α_ (𝟙 R ⊗ₘ assocInv S' S R') ((𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S)) (assocInv (R ⊗ R') S' S ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))).hom ≫
      (𝟙 R ⊗ₘ assocInv S' S R') ◁ (α_ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') (assocInv R R' (S' ⊗ S)) (assocInv (R ⊗ R') S' S ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))).hom ≫
      (𝟙 R ⊗ₘ assocInv S' S R') ◁ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ◁ (α_ (assocInv R R' (S' ⊗ S)) (assocInv (R ⊗ R') S' S) ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)).inv ≫
      (α_ (𝟙 R ⊗ₘ assocInv S' S R') (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ((assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))).inv ≫
      ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R')) ◁ (λ_ (assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S)).inv ▷ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫
      ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R')) ◁ (whiskerLeftEquivCounit R (assocCounit R' S' S)).inv ▷ (assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S) ▷ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫
      ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R')) ◁ (α_ (𝟙 R ⊗ₘ assocInv R' S' S) (𝟙 R ⊗ₘ assoc R' S' S) (assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S)).hom ▷ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫
      ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R')) ◁ ((𝟙 R ⊗ₘ assocInv R' S' S) ◁ (pentRevShift R R' S' S).inv) ▷ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫
      (α_ (𝟙 R ⊗ₘ assocInv S' S R') (𝟙 R ⊗ₘ braid (S' ⊗ S) R') (((𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))).hom ≫
      (𝟙 R ⊗ₘ assocInv S' S R') ◁ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ◁ (α_ (𝟙 R ⊗ₘ assocInv R' S' S) (assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)).hom ≫
      (𝟙 R ⊗ₘ assocInv S' S R') ◁ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ◁ (𝟙 R ⊗ₘ assocInv R' S' S) ◁ (α_ (assocInv R (R' ⊗ S') S) (assocInv R R' S' ⊗ₘ 𝟙 S) ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)).hom ≫
      (𝟙 R ⊗ₘ assocInv S' S R') ◁ (α_ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') (𝟙 R ⊗ₘ assocInv R' S' S) (assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))).inv ≫
      (α_ (𝟙 R ⊗ₘ assocInv S' S R') ((𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ (𝟙 R ⊗ₘ assocInv R' S' S)) (assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))).inv ≫
      ((𝟙 R ⊗ₘ assocInv S' S R') ◁ (tensorLeftComp R (braid (S' ⊗ S) R') (assocInv R' S' S)).hom) ▷ (assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≫
      (tensorLeftComp R (assocInv S' S R') (braid (S' ⊗ S) R' ≫ assocInv R' S' S)).hom ▷ (assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≫
      ((tensorFun B).map₂Iso ((Iso.refl (𝟙 R)).prod (hexS S' S R'))).hom ▷ (assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≫
      (tensorLeftComp R (𝟙 S' ⊗ₘ braid S R') (assocInv S' R' S ≫ (braid S' R' ⊗ₘ 𝟙 S))).inv ▷ (assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≫
      ((𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ◁ (tensorLeftComp R (assocInv S' R' S) (braid S' R' ⊗ₘ 𝟙 S)).inv) ▷ (assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≫
      (α_ (𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ braid S' R' ⊗ₘ 𝟙 S)) (assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))).hom ≫
      (𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ◁ (α_ (𝟙 R ⊗ₘ assocInv S' R' S) (𝟙 R ⊗ₘ braid S' R' ⊗ₘ 𝟙 S) (assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))).hom ≫
      (𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ◁ (𝟙 R ⊗ₘ assocInv S' R' S) ◁ (α_ (𝟙 R ⊗ₘ braid S' R' ⊗ₘ 𝟙 S) (assocInv R (R' ⊗ S') S) ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))).inv ≫
      (α_ (𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') (𝟙 R ⊗ₘ assocInv S' R' S) (((𝟙 R ⊗ₘ braid S' R' ⊗ₘ 𝟙 S) ≫ assocInv R (R' ⊗ S') S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))).inv ≫
      ((𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ≫ (𝟙 R ⊗ₘ assocInv S' R' S)) ◁ (assocInvNat (𝟙 R) (braid S' R') (𝟙 S)).hom ▷ ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≫
      (α_ (𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') (𝟙 R ⊗ₘ assocInv S' R' S) ((assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S)) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))).hom ≫
      (𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ◁ (𝟙 R ⊗ₘ assocInv S' R' S) ◁ (α_ (assocInv R (S' ⊗ R') S) ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))).hom =
    (𝟙 ((𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≫ (assocInv R R' (S' ⊗ S)) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (assocInv (R' ⊗ R) S' S)) ⊗≫ ((𝟙 ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ braid S' R' ⊗ₘ 𝟙 S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R' ⊗ R) S' S) ⊗≫
      ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ assoc S' S R')) ◁ (((𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ◁ (tensorLeftComp R (assocInv S' R' S) (braid S' R' ⊗ₘ 𝟙 S)).hom) ▷ ((𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R' ⊗ R) S' S)) ⊗≫
      ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ assoc S' S R')) ◁ (((tensorLeftComp R (𝟙 S' ⊗ₘ braid S R') (assocInv S' R' S ≫ (braid S' R' ⊗ₘ 𝟙 S))).hom) ▷ ((𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R' ⊗ R) S' S)) ⊗≫
      ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ assoc S' S R')) ◁ ((((tensorFun B).map₂Iso ((Iso.refl (𝟙 R)).prod (hexS S' S R'))).inv) ▷ ((𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R' ⊗ R) S' S)) ⊗≫
      ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ assoc S' S R')) ◁ (((tensorLeftComp R (assocInv S' S R') (braid (S' ⊗ S) R' ≫ assocInv R' S' S)).inv) ▷ ((𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R' ⊗ R) S' S)) ⊗≫
      ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ assoc S' S R')) ◁ (((𝟙 R ⊗ₘ assocInv S' S R') ◁ (tensorLeftComp R (braid (S' ⊗ S) R') (assocInv R' S' S)).inv) ▷ ((𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R' ⊗ R) S' S)) ⊗≫
      ((𝟙 R ⊗ₘ assocInv S' S R')) ◁ (((whiskerLeftEquivUnit R (assocUnit S' S R')).inv) ▷ ((𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R' ⊗ R) S' S)) ⊗≫
      ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R')) ◁ (((whiskerLeftEquivCounit R (assocCounit R' S' S)).hom) ▷ (assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R' ⊗ R) S' S)) ⊗≫
      ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S)) ◁ (((tensorIdRight (braid R R') S' S).inv) ▷ (assocInv (R' ⊗ R) S' S)) ⊗≫
      ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S)) ◁ ((assocInvNat (braid R R') (𝟙 S') (𝟙 S)).hom) ⊗≫
      ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R')) ◁ (((whiskerLeftEquivCounit R (assocCounit R' S' S)).inv) ▷ (assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))) ⊗≫
      ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ (𝟙 R ⊗ₘ assocInv R' S' S)) ◁ (((pentRevShift R R' S' S).inv) ▷ (((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))) ⊗≫
      ((𝟙 R ⊗ₘ assocInv S' S R') ◁ (tensorLeftComp R (braid (S' ⊗ S) R') (assocInv R' S' S)).hom) ▷ (assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ⊗≫
      ((tensorLeftComp R (assocInv S' S R') (braid (S' ⊗ S) R' ≫ assocInv R' S' S)).hom) ▷ (assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ⊗≫
      (((tensorFun B).map₂Iso ((Iso.refl (𝟙 R)).prod (hexS S' S R'))).hom) ▷ (assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ⊗≫
      ((tensorLeftComp R (𝟙 S' ⊗ₘ braid S R') (assocInv S' R' S ≫ (braid S' R' ⊗ₘ 𝟙 S))).inv) ▷ (assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ⊗≫
      ((𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ◁ (tensorLeftComp R (assocInv S' R' S) (braid S' R' ⊗ₘ 𝟙 S)).inv) ▷ (assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ⊗≫
      ((𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ≫ (𝟙 R ⊗ₘ assocInv S' R' S)) ◁ (((assocInvNat (𝟙 R) (braid S' R') (𝟙 S)).hom) ▷ ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))) ⊗≫
      𝟙 ((𝟙 R ⊗ₘ 𝟙 S' ⊗ₘ braid S R') ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))) ⊗≫ 𝟙 (blockStrandWord R S' S R'))) := by
  bicategory


end BraidedMonoidalBicategory
end Cattrace
