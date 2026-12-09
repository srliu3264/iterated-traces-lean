import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fTPBv
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fTPBf
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate

/-!
# Region 6fTPBcᵐ: brick PB'Θᵐ, the atoms as `⊗≫`-blocks

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of RB's `Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fTPBc` (md5 b5cdaee3) through the Θ-side mirror dictionary (`a ↔ a•` with the letters reversed, `R ⊗ − ↔ − ⊗ R`, `hexS S' S R' ↔ hexR R' S S'`, `pentRevShift R R' S' S ↦ pentRevShiftMirror S S' R' R`, `whiskerLeftEquivCounit R (assocCounit S' S R') ↦ whiskerRightEquivCounit (assocUnit R' S S').symm R`, `assocInvNat f g h ↦ assocNat hᵐ gᵐ fᵐ`, `tensorIdRight (braid R R') S' S ↦ tensorIdLeft S S' (braid R' R)`; the two cells of `cyclicShiftMirrorKillThetaROpenCore` in their landed forms `(whiskerRightEquivCounit (assocCounit R' S S') R).symm`, `(whiskerRightEquivUnit (assocUnit S S' R') R).symm`, so RB's `whiskerLeftEquivUnit R (assocUnit S' S R')` and `whiskerLeftEquivCounit R (assocCounit R' S' S)` appear with `hom`/`inv` exchanged): the opened left-hand side
regrouped into `⊗≫`-blocks `ctx ◁ (cell ▷ rest)` (coherence).
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 4000000 in
theorem tpbMirror_c (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ◁ ((assocInv R' S S' ⊗ₘ 𝟙 R) ◁ (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ◁ (tensorRightComp (assoc S R' S') (𝟙 S ⊗ₘ braid R' S') R).hom) ▷ (assocInv S S' R' ⊗ₘ 𝟙 R)) ▷ (assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R')) ≫
      (assoc R' S S' ⊗ₘ 𝟙 R) ◁ ((assocInv R' S S' ⊗ₘ 𝟙 R) ◁ (tensorRightComp (braid R' S ⊗ₘ 𝟙 S') (assoc S R' S' ≫ (𝟙 S ⊗ₘ braid R' S')) R).hom ▷ (assocInv S S' R' ⊗ₘ 𝟙 R)) ▷ (assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R')) ≫
      (assoc R' S S' ⊗ₘ 𝟙 R) ◁ ((assocInv R' S S' ⊗ₘ 𝟙 R) ◁ ((tensorFun B).map₂Iso ((hexR R' S S').prod (Iso.refl (𝟙 R)))).inv ▷ (assocInv S S' R' ⊗ₘ 𝟙 R)) ▷ (assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R')) ≫
      (assoc R' S S' ⊗ₘ 𝟙 R) ◁ ((assocInv R' S S' ⊗ₘ 𝟙 R) ◁ (tensorRightComp (assoc R' S S') (braid R' (S ⊗ S') ≫ assoc S S' R') R).inv ▷ (assocInv S S' R' ⊗ₘ 𝟙 R)) ▷ (assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R')) ≫
      (assoc R' S S' ⊗ₘ 𝟙 R) ◁ ((assocInv R' S S' ⊗ₘ 𝟙 R) ◁ ((assoc R' S S' ⊗ₘ 𝟙 R) ◁ (tensorRightComp (braid R' (S ⊗ S')) (assoc S S' R') R).inv) ▷ (assocInv S S' R' ⊗ₘ 𝟙 R)) ▷ (assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R')) ≫
      (assoc R' S S' ⊗ₘ 𝟙 R) ◁ ((assocInv R' S S' ⊗ₘ 𝟙 R) ◁ (α_ (assoc R' S S' ⊗ₘ 𝟙 R) ((braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) (assocInv S S' R' ⊗ₘ 𝟙 R)).hom) ▷ (assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R')) ≫
      (assoc R' S S' ⊗ₘ 𝟙 R) ◁ ((assocInv R' S S' ⊗ₘ 𝟙 R) ◁ (assoc R' S S' ⊗ₘ 𝟙 R) ◁ (α_ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) (assoc S S' R' ⊗ₘ 𝟙 R) (assocInv S S' R' ⊗ₘ 𝟙 R)).hom) ▷ (assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R')) ≫
      (assoc R' S S' ⊗ₘ 𝟙 R) ◁ (α_ (assocInv R' S S' ⊗ₘ 𝟙 R) (assoc R' S S' ⊗ₘ 𝟙 R) ((braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))).inv ▷ (assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R')) ≫
      (assoc R' S S' ⊗ₘ 𝟙 R) ◁ (whiskerRightEquivCounit (assocCounit R' S S') R).hom ▷ ((braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ▷ (assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R')) ≫
      (assoc R' S S' ⊗ₘ 𝟙 R) ◁ (λ_ ((braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))).hom ▷ (assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R')) ≫
      (assoc R' S S' ⊗ₘ 𝟙 R) ◁ ((braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ◁ (whiskerRightEquivUnit (assocUnit S S' R') R).inv) ▷ (assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R')) ≫
      (assoc R' S S' ⊗ₘ 𝟙 R) ◁ (ρ_ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R)).hom ▷ (assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R')) ≫
      (assoc R' S S' ⊗ₘ 𝟙 R) ◁ (α_ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) (assoc (S ⊗ S') R' R) ((𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R'))).inv ≫
      (α_ (assoc R' S S' ⊗ₘ 𝟙 R) ((braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) ((𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R'))).inv ≫
      ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) ◁ (tensorIdLeft S S' (braid R' R)).inv ▷ assoc S S' (R ⊗ R') ≫
      ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) ◁ (assocNat (𝟙 S) (𝟙 S') (braid R' R)).hom ≫
      (α_ (assoc R' S S' ⊗ₘ 𝟙 R) ((braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))).hom ≫
      (assoc R' S S' ⊗ₘ 𝟙 R) ◁ (α_ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) (assoc (S ⊗ S') R' R) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))).hom ≫
      (assoc R' S S' ⊗ₘ 𝟙 R) ◁ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ◁ (α_ (assoc (S ⊗ S') R' R) (assoc S S' (R' ⊗ R)) (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))).inv ≫
      (α_ (assoc R' S S' ⊗ₘ 𝟙 R) (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ((assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R)) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))).inv ≫
      ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R)) ◁ (λ_ (assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R))).inv ▷ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫
      ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R)) ◁ (whiskerRightEquivUnit (assocUnit S S' R') R).hom ▷ (assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R)) ▷ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫
      ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R)) ◁ (α_ (assoc S S' R' ⊗ₘ 𝟙 R) (assocInv S S' R' ⊗ₘ 𝟙 R) (assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R))).hom ▷ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫
      ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R)) ◁ ((assoc S S' R' ⊗ₘ 𝟙 R) ◁ (pentRevShiftMirror S S' R' R).inv) ▷ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫
      (α_ (assoc R' S S' ⊗ₘ 𝟙 R) (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) (((assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R)) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))).hom ≫
      (assoc R' S S' ⊗ₘ 𝟙 R) ◁ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ◁ (α_ (assoc S S' R' ⊗ₘ 𝟙 R) (assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R)) (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))).hom ≫
      (assoc R' S S' ⊗ₘ 𝟙 R) ◁ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ◁ (assoc S S' R' ⊗ₘ 𝟙 R) ◁ (α_ (assoc S (S' ⊗ R') R) (𝟙 S ⊗ₘ assoc S' R' R) (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))).hom ≫
      (assoc R' S S' ⊗ₘ 𝟙 R) ◁ (α_ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) (assoc S S' R' ⊗ₘ 𝟙 R) (assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))).inv ≫
      (α_ (assoc R' S S' ⊗ₘ 𝟙 R) ((braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) (assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))).inv ≫
      ((assoc R' S S' ⊗ₘ 𝟙 R) ◁ (tensorRightComp (braid R' (S ⊗ S')) (assoc S S' R') R).hom) ▷ (assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) ≫
      (tensorRightComp (assoc R' S S') (braid R' (S ⊗ S') ≫ assoc S S' R') R).hom ▷ (assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) ≫
      ((tensorFun B).map₂Iso ((hexR R' S S').prod (Iso.refl (𝟙 R)))).hom ▷ (assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) ≫
      (tensorRightComp (braid R' S ⊗ₘ 𝟙 S') (assoc S R' S' ≫ (𝟙 S ⊗ₘ braid R' S')) R).inv ▷ (assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) ≫
      (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ◁ (tensorRightComp (assoc S R' S') (𝟙 S ⊗ₘ braid R' S') R).inv) ▷ (assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) ≫
      (α_ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) (assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))).hom ≫
      ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ◁ (α_ (assoc S R' S' ⊗ₘ 𝟙 R) ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) (assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))).hom ≫
      ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ◁ (assoc S R' S' ⊗ₘ 𝟙 R) ◁ (α_ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) (assoc S (S' ⊗ R') R) ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))).inv ≫
      (α_ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) (assoc S R' S' ⊗ₘ 𝟙 R) ((((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))).inv ≫
      (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) ◁ (assocNat (𝟙 S) (braid R' S') (𝟙 R)).hom ▷ ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) ≫
      (α_ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) (assoc S R' S' ⊗ₘ 𝟙 R) ((assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R))) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))).hom ≫
      ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ◁ (assoc S R' S' ⊗ₘ 𝟙 R) ◁ (α_ (assoc S (R' ⊗ S') R) (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))).hom =
    (𝟙 ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≫ (assoc (S ⊗ S') R' R) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ (assoc S S' (R ⊗ R'))) ⊗≫ ((𝟙 ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R')) ⊗≫
      ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) ◁ ((((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ◁ (tensorRightComp (assoc S R' S') (𝟙 S ⊗ₘ braid R' S') R).hom) ▷ ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R'))) ⊗≫
      ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) ◁ (((tensorRightComp (braid R' S ⊗ₘ 𝟙 S') (assoc S R' S' ≫ (𝟙 S ⊗ₘ braid R' S')) R).hom) ▷ ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R'))) ⊗≫
      ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) ◁ ((((tensorFun B).map₂Iso ((hexR R' S S').prod (Iso.refl (𝟙 R)))).inv) ▷ ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R'))) ⊗≫
      ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) ◁ (((tensorRightComp (assoc R' S S') (braid R' (S ⊗ S') ≫ assoc S S' R') R).inv) ▷ ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R'))) ⊗≫
      ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) ◁ (((assoc R' S S' ⊗ₘ 𝟙 R) ◁ (tensorRightComp (braid R' (S ⊗ S')) (assoc S S' R') R).inv) ▷ ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R'))) ⊗≫
      ((assoc R' S S' ⊗ₘ 𝟙 R)) ◁ (((whiskerRightEquivCounit (assocCounit R' S S') R).hom) ▷ ((braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R'))) ⊗≫
      ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R)) ◁ (((whiskerRightEquivUnit (assocUnit S S' R') R).inv) ▷ (assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R'))) ⊗≫
      ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) ◁ (((tensorIdLeft S S' (braid R' R)).inv) ▷ (assoc S S' (R ⊗ R'))) ⊗≫
      ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) ◁ ((assocNat (𝟙 S) (𝟙 S') (braid R' R)).hom) ⊗≫
      ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R)) ◁ (((whiskerRightEquivUnit (assocUnit S S' R') R).hom) ▷ (assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))) ⊗≫
      ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) ◁ (((pentRevShiftMirror S S' R' R).inv) ▷ ((𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))) ⊗≫
      ((assoc R' S S' ⊗ₘ 𝟙 R) ◁ (tensorRightComp (braid R' (S ⊗ S')) (assoc S S' R') R).hom) ▷ (assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) ⊗≫
      ((tensorRightComp (assoc R' S S') (braid R' (S ⊗ S') ≫ assoc S S' R') R).hom) ▷ (assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) ⊗≫
      (((tensorFun B).map₂Iso ((hexR R' S S').prod (Iso.refl (𝟙 R)))).hom) ▷ (assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) ⊗≫
      ((tensorRightComp (braid R' S ⊗ₘ 𝟙 S') (assoc S R' S' ≫ (𝟙 S ⊗ₘ braid R' S')) R).inv) ▷ (assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) ⊗≫
      (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ◁ (tensorRightComp (assoc S R' S') (𝟙 S ⊗ₘ braid R' S') R).inv) ▷ (assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) ⊗≫
      (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) ◁ (((assocNat (𝟙 S) (braid R' S') (𝟙 R)).hom) ▷ ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))) ⊗≫
      𝟙 (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))) ⊗≫ 𝟙 (strandBlockWord R' S S' R))) := by
  bicategory

end BraidedMonoidalBicategory
end Cattrace
