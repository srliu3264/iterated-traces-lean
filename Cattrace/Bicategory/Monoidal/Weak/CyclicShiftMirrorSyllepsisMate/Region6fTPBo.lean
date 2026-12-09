import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fTPBv
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fTPBf
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate

/-!
# Region 6fTPBoᵐ: brick PB'Θᵐ, the two sides opened

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of RB's `Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fTPBo` (md5 dbd9386e) through the Θ-side mirror dictionary (`a ↔ a•` with the letters reversed, `R ⊗ − ↔ − ⊗ R`, `hexS S' S R' ↔ hexR R' S S'`, `pentRevShift R R' S' S ↦ pentRevShiftMirror S S' R' R`, `whiskerLeftEquivCounit R (assocCounit S' S R') ↦ whiskerRightEquivCounit (assocUnit R' S S').symm R`, `assocInvNat f g h ↦ assocNat hᵐ gᵐ fᵐ`, `tensorIdRight (braid R R') S' S ↦ tensorIdLeft S S' (braid R' R)`; the two cells of `cyclicShiftMirrorKillThetaROpenCore` in their landed forms `(whiskerRightEquivCounit (assocCounit R' S S') R).symm`, `(whiskerRightEquivUnit (assocUnit S S' R') R).symm`, so RB's `whiskerLeftEquivUnit R (assocUnit S' S R')` and `whiskerLeftEquivCounit R (assocCounit R' S' S)` appear with `hom`/`inv` exchanged).
`tpbMirror_openL`: `cyclicShiftMirrorThetaPBpLHS` opened — the kill's cells, the pentagonator in its `pentRevShiftMirror` form (`pentagonator_inv_eq_shiftMirror`; its
`pentSrc`/`pentTgt` abbreviations unfolded), the frame letters. `tpbMirror_openR`: `cyclicShiftMirrorThetaPBpFrame` opened. Both are the goal's own atoms, checked
against the opened mirror goal.
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

theorem tpbMirror_openL (R R' S S' : B) :
    (cyclicShiftMirrorThetaPBpLHS R R' S S').hom =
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
      ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ◁ (assoc S R' S' ⊗ₘ 𝟙 R) ◁ (α_ (assoc S (R' ⊗ S') R) (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))).hom := by
  simp only [cyclicShiftMirrorThetaPBpLHS, cyclicShiftMirrorKillThetaROpenCore, strandBlockNestedRest, tensorRightIso₃₃, tensorRightComp₃,
    bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight]
  rw [whiskerRightEquivCounit_symm_eq, pentagonator_inv_eq_shiftMirror]
  simp only [pentSrc, pentTgt, Iso.symm_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]

theorem tpbMirror_openR (R R' S S' : B) :
    (cyclicShiftMirrorThetaPBpFrame R R' S S').hom =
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
  simp only [cyclicShiftMirrorThetaPBpFrame, bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp, Category.comp_id, Category.assoc,
    whiskerLeft_comp, id_whiskerRight]

end BraidedMonoidalBicategory
end Cattrace
