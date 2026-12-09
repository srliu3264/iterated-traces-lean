import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fTPBv
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fTPBf
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate

/-!
# Region 6fTPBm5ᵐ: brick PB'Θᵐ, move 5

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of RB's `Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fTPBm5` (md5 5ae89c53) through the Θ-side mirror dictionary (`a ↔ a•` with the letters reversed, `R ⊗ − ↔ − ⊗ R`, `hexS S' S R' ↔ hexR R' S S'`, `pentRevShift R R' S' S ↦ pentRevShiftMirror S S' R' R`, `whiskerLeftEquivCounit R (assocCounit S' S R') ↦ whiskerRightEquivCounit (assocUnit R' S S').symm R`, `assocInvNat f g h ↦ assocNat hᵐ gᵐ fᵐ`, `tensorIdRight (braid R R') S' S ↦ tensorIdLeft S S' (braid R' R)`; the two cells of `cyclicShiftMirrorKillThetaROpenCore` in their landed forms `(whiskerRightEquivCounit (assocCounit R' S S') R).symm`, `(whiskerRightEquivUnit (assocUnit S S' R') R).symm`, so RB's `whiskerLeftEquivUnit R (assocUnit S' S R')` and `whiskerLeftEquivCounit R (assocCounit R' S' S)` appear with `hom`/`inv` exchanged). RB's `⊗≫`-block
proof transcribed (`bicategory`, the `whisker_exchange`s and the cancellations).
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 4000000 in
theorem tpbMirror_m5 (R R' S S' : B) :
    (𝟙 ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≫ (assoc (S ⊗ S') R' R) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ (assoc S S' (R ⊗ R'))) ⊗≫ ((𝟙 ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R')) ⊗≫
      ((whiskerRightEquivCounit (assocUnit R' S S').symm R).hom) ▷ (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R')) ⊗≫
      (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) ◁ (((tensorIdLeft S S' (braid R' R)).inv) ▷ (assoc S S' (R ⊗ R'))) ⊗≫
      (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) ◁ ((assocNat (𝟙 S) (𝟙 S') (braid R' R)).hom) ⊗≫
      (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ◁ (((pentRevShiftMirror S S' R' R).inv) ▷ ((𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))) ⊗≫
      (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) ◁ (((assocNat (𝟙 S) (braid R' S') (𝟙 R)).hom) ▷ ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))) ⊗≫
      𝟙 (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))) ⊗≫ 𝟙 (strandBlockWord R' S S' R))) =
    (assoc R' S S' ⊗ₘ 𝟙 R) ◁ (α_ (assocInv R' S S' ⊗ₘ 𝟙 R) ((((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R'))).hom ≫
      (assoc R' S S' ⊗ₘ 𝟙 R) ◁ (assocInv R' S S' ⊗ₘ 𝟙 R) ◁ (α_ (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) (assocInv S S' R' ⊗ₘ 𝟙 R) (assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R'))).hom ≫
      (assoc R' S S' ⊗ₘ 𝟙 R) ◁ (assocInv R' S S' ⊗ₘ 𝟙 R) ◁ (α_ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R'))).hom ≫
      (assoc R' S S' ⊗ₘ 𝟙 R) ◁ (assocInv R' S S' ⊗ₘ 𝟙 R) ◁ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ◁ (α_ (assoc S R' S' ⊗ₘ 𝟙 R) ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R'))).hom ≫
      (α_ (assoc R' S S' ⊗ₘ 𝟙 R) (assocInv R' S S' ⊗ₘ 𝟙 R) (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R'))).inv ≫
      (whiskerRightEquivCounit (assocUnit R' S S').symm R).hom ▷ (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R')) ≫
      (λ_ (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R'))).hom ≫
      ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ◁ (assoc S R' S' ⊗ₘ 𝟙 R) ◁ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ◁ (α_ (assocInv S S' R' ⊗ₘ 𝟙 R) (assoc (S ⊗ S') R' R) ((𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R'))).inv ≫
      ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ◁ (assoc S R' S' ⊗ₘ 𝟙 R) ◁ (α_ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) ((𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R'))).inv ≫
      ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ◁ (α_ (assoc S R' S' ⊗ₘ 𝟙 R) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) ((𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R'))).inv ≫
      (α_ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) ((𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R'))).inv ≫
      (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) ◁ (tensorIdLeft S S' (braid R' R)).inv ▷ assoc S S' (R ⊗ R') ≫
      (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) ◁ (assocNat (𝟙 S) (𝟙 S') (braid R' R)).hom ≫
      (α_ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))).hom ≫
      ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ◁ (α_ (assoc S R' S' ⊗ₘ 𝟙 R) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))).hom ≫
      ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ◁ (assoc S R' S' ⊗ₘ 𝟙 R) ◁ (α_ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))).hom ≫
      ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ◁ (assoc S R' S' ⊗ₘ 𝟙 R) ◁ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ◁ (α_ (assocInv S S' R' ⊗ₘ 𝟙 R) (assoc (S ⊗ S') R' R) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))).hom ≫
      ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ◁ (assoc S R' S' ⊗ₘ 𝟙 R) ◁ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ◁ (assocInv S S' R' ⊗ₘ 𝟙 R) ◁ (α_ (assoc (S ⊗ S') R' R) (assoc S S' (R' ⊗ R)) (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))).inv ≫
      ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ◁ (assoc S R' S' ⊗ₘ 𝟙 R) ◁ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ◁ (α_ (assocInv S S' R' ⊗ₘ 𝟙 R) (assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R)) (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))).inv ≫
      ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ◁ (α_ (assoc S R' S' ⊗ₘ 𝟙 R) ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) (((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R)) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))).inv ≫
      (α_ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) (((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R)) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))).inv ≫
      (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ◁ (pentRevShiftMirror S S' R' R).inv ▷ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫
      (α_ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ((assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R)) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))).hom ≫
      ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ◁ (α_ (assoc S R' S' ⊗ₘ 𝟙 R) ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ((assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R)) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))).hom ≫
      ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ◁ (assoc S R' S' ⊗ₘ 𝟙 R) ◁ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ◁ (α_ (assoc S (S' ⊗ R') R) (𝟙 S ⊗ₘ assoc S' R' R) (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))).hom ≫
      ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ◁ (assoc S R' S' ⊗ₘ 𝟙 R) ◁ (α_ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) (assoc S (S' ⊗ R') R) ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))).inv ≫
      (α_ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) (assoc S R' S' ⊗ₘ 𝟙 R) ((((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))).inv ≫
      (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) ◁ (assocNat (𝟙 S) (braid R' S') (𝟙 R)).hom ▷ ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) ≫
      (α_ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) (assoc S R' S' ⊗ₘ 𝟙 R) ((assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R))) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))).hom ≫
      ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ◁ (assoc S R' S' ⊗ₘ 𝟙 R) ◁ (α_ (assoc S (R' ⊗ S') R) (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))).hom := by
  bicategory

end BraidedMonoidalBicategory
end Cattrace
