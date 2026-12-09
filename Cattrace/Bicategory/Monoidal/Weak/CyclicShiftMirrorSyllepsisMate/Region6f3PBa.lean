import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f3PBz
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.PentRevShiftMirror

/-!
# Region 6f₃PBaᵐ: brick PBᵐ, the two moves

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of RB's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3PBa` (md5 ce00891b), letter for letter (`a ↔ a•` with the letters reversed,
`S ⊗ − ↔ − ⊗ S`, `hexS R' R S' ↔ hexR S' R R'`, `pentRevShift S S' R' R ↦ pentRevShiftMirror R R' S' S`, `whiskerLeftEquivCounit S (assocCounit S' R' R) ↦
whiskerRightEquivCounit (assocUnit R R' S').symm S`, `assocInvNat f g h ↦ assocNat hᵐ gᵐ fᵐ`, `tensorIdRight (braid S S') R' R ↦ tensorIdLeft R R' (braid S' S)`).
After the opening of `cyclicShiftMirrorPBLHS` (R5ᵐ⁻¹, the fusion `tensorRightComp₃ … S` into `hexRTgt S' R R' ⊗ S` — the frame's first cells, shared with
`cyclicShiftMirrorPBFrame`) the rest of the left-hand side is: `hexR⁻¹ ⊗ S`, the unfusion into the three letters of `hexRSrc S' R R' ⊗ S`, the pentagonator
`π_{R,R',S',S}` in its `pentRevShiftMirror` form (`pentRevShiftMirror_whiskerLeft_cancel`: `pentRevShiftMirror` under the third letter, then the counit
`whiskerRightEquivCounit (assocUnit R R' S').symm S`), R2ᵐ⁻¹, and `cyclicShiftMirrorSlideWPrep` in units form (`slideWPrepMirror_eq_units`: the counit inverted,
the fusion, `hexR ⊗ S`). Two moves:

* `pbMirror_segA` — the counit passes R2ᵐ⁻¹ (disjoint letters) and meets its inverse: `pentRevShiftMirror` and R2ᵐ⁻¹ remain, under the three letters;
* `pbMirror_segB` — the unfusion and the fusion meet across `pentRevShiftMirror` and R2ᵐ⁻¹ (disjoint letters) and cancel; then `hexR⁻¹ ⊗ S` and `hexR ⊗ S` meet
  and cancel: the frame cells `pentRevShiftMirror R R' S' S` and R2ᵐ⁻¹ under `hexRTgt S' R R' ⊗ S` remain.

Both statements are the mirror goal's own atoms (checked against the opened goal of `pbLHSMirror_eq_frame`); the proofs are RB's `⊗≫`-block forms
transcribed: `bicategory`, one `whisker_exchange` per move and the cancellations.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 4000000 in
/-- (PBᵐ, move 1) In `cyclicShiftMirrorPBLHS` with the pentagonator in the `pentRevShiftMirror` form and `slideWPrepMirror` in units form, the counit
`whiskerRightEquivCounit (assocUnit R R' S').symm S` of the pentagonator's cancellation passes R2ᵐ⁻¹ (disjoint letters) and meets its inverse from
`slideWPrepMirror`: what remains is `pentRevShiftMirror` and R2ᵐ⁻¹ under the three letters `a_{S',R,R'} ⊗ S`, `b_{S',Wᵐ} ⊗ S`, `a_{R,R',S'} ⊗ S`. -/
theorem pbMirror_segA (R R' S S' : B) :
    ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S)) ◁ ((assoc R R' S' ⊗ₘ 𝟙 S) ◁ (pentRevShiftMirror R R' S' S).hom) ▷ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫
      ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S)) ◁ (α_ (assoc R R' S' ⊗ₘ 𝟙 S) (assocInv R R' S' ⊗ₘ 𝟙 S) (assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S))).inv ▷ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫
      ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S)) ◁ (whiskerRightEquivCounit (assocUnit R R' S').symm S).hom ▷ (assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S)) ▷ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫
      ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S)) ◁ (λ_ (assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S))).hom ▷ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫
      (α_ (assoc S' R R' ⊗ₘ 𝟙 S) (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ((assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S)) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))).hom ≫
      (assoc S' R R' ⊗ₘ 𝟙 S) ◁ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ◁ (α_ (assoc (R ⊗ R') S' S) (assoc R R' (S' ⊗ S)) (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))).hom ≫
      (assoc S' R R' ⊗ₘ 𝟙 S) ◁ (α_ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) (assoc (R ⊗ R') S' S) (assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))).inv ≫
      (α_ (assoc S' R R' ⊗ₘ 𝟙 S) ((braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S) (assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))).inv ≫
      ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S) ◁ (assocNat (𝟙 R) (𝟙 R') (braid S' S)).inv ≫
      ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S) ◁ (tensorIdLeft R R' (braid S' S)).hom ▷ assoc R R' (S ⊗ S') ≫
      (α_ (assoc S' R R' ⊗ₘ 𝟙 S) ((braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S) ((𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S'))).hom ≫
      (assoc S' R R' ⊗ₘ 𝟙 S) ◁ (α_ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) (assoc (R ⊗ R') S' S) ((𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S'))).hom ≫
      (α_ (assoc S' R R' ⊗ₘ 𝟙 S) (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) (assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S'))).inv ≫
      ((assoc S' R R' ⊗ₘ 𝟙 S) ◁ (ρ_ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S)).inv) ▷ (assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≫
      (α_ (assoc S' R R' ⊗ₘ 𝟙 S) (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) (𝟙 (((R ⊗ R') ⊗ S') ⊗ S))).inv ▷ (assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≫
      (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S)) ◁ (whiskerRightEquivCounit (assocUnit R R' S').symm S).inv) ▷ (assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≫
      (α_ (assoc S' R R' ⊗ₘ 𝟙 S) (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S))).hom ▷ (assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≫
      ((assoc S' R R' ⊗ₘ 𝟙 S) ◁ (α_ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) (assoc R R' S' ⊗ₘ 𝟙 S) (assocInv R R' S' ⊗ₘ 𝟙 S)).inv) ▷ (assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≫
      (α_ (assoc S' R R' ⊗ₘ 𝟙 S) ((braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) (assocInv R R' S' ⊗ₘ 𝟙 S)).inv ▷ (assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) =
    𝟙 _ ⊗≫ ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) ◁ ((pentRevShiftMirror R R' S' S).hom ▷ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (α_ (assocInv R R' S' ⊗ₘ 𝟙 S) (assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S)) (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))).hom ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ◁ (α_ (assoc (R ⊗ R') S' S) (assoc R R' (S' ⊗ S)) (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))).hom ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ◁ (assoc (R ⊗ R') S' S ◁ ((assocNat (𝟙 R) (𝟙 R') (braid S' S)).inv ≫ (tensorIdLeft R R' (braid S' S)).hom ▷ assoc R R' (S ⊗ S')))) ⊗≫ 𝟙 _ := by
  calc _ = 𝟙 _ ⊗≫ (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S)) ◁ ((assoc R R' S' ⊗ₘ 𝟙 S) ◁ (pentRevShiftMirror R R' S' S).hom)) ▷ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ⊗≫
        ((((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S)) ◁ (whiskerRightEquivCounit (assocUnit R R' S').symm S).hom) ▷ (assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ≫ (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S)) ≫ 𝟙 (((R ⊗ R') ⊗ S') ⊗ S)) ◁ (assoc (R ⊗ R') S' S ◁ ((assocNat (𝟙 R) (𝟙 R') (braid S' S)).inv ≫ (tensorIdLeft R R' (braid S' S)).hom ▷ assoc R R' (S ⊗ S')))) ⊗≫
        (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S)) ◁ (whiskerRightEquivCounit (assocUnit R R' S').symm S).inv) ▷ (assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ⊗≫ 𝟙 _ := by
          bicategory
    _ = 𝟙 _ ⊗≫ (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S)) ◁ ((assoc R R' S' ⊗ₘ 𝟙 S) ◁ (pentRevShiftMirror R R' S' S).hom)) ▷ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ⊗≫
        ((((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S)) ≫ ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S))) ◁ (assoc (R ⊗ R') S' S ◁ ((assocNat (𝟙 R) (𝟙 R') (braid S' S)).inv ≫ (tensorIdLeft R R' (braid S' S)).hom ▷ assoc R R' (S ⊗ S'))) ≫ (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S)) ◁ (whiskerRightEquivCounit (assocUnit R R' S').symm S).hom) ▷ (assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S'))) ⊗≫
        (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S)) ◁ (whiskerRightEquivCounit (assocUnit R R' S').symm S).inv) ▷ (assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S)) ◁ ((assoc R R' S' ⊗ₘ 𝟙 S) ◁ (pentRevShiftMirror R R' S' S).hom)) ▷ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ⊗≫ (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S)) ≫ ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S))) ◁ (assoc (R ⊗ R') S' S ◁ ((assocNat (𝟙 R) (𝟙 R') (braid S' S)).inv ≫ (tensorIdLeft R R' (braid S' S)).hom ▷ assoc R R' (S ⊗ S'))) ⊗≫
        ((((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S)) ◁ (whiskerRightEquivCounit (assocUnit R R' S').symm S).hom) ▷ (assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≫ (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S)) ◁ (whiskerRightEquivCounit (assocUnit R R' S').symm S).inv) ▷ (assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S'))) ⊗≫ 𝟙 _ := by
          bicategory
    _ = _ := by
          rw [← comp_whiskerRight, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, id_whiskerRight]
          bicategory

set_option maxHeartbeats 4000000 in
/-- (PBᵐ, move 2) The unfusion `(tensorRightComp₃ … S)⁻¹` of R4ᵐ⁻¹ and the fusion of `slideWPrepMirror` meet across `pentRevShiftMirror` and R2ᵐ⁻¹ (disjoint
letters) and cancel; then `hexR⁻¹ ⊗ S` and `hexR ⊗ S` meet and cancel: the frame cells `pentRevShiftMirror` and R2ᵐ⁻¹ under `hexRTgt S' R R' ⊗ S` remain. -/
theorem pbMirror_segB (R R' S S' : B) :
    ((tensorFun B).map₂Iso ((hexR S' R R').prod (Iso.refl (𝟙 S)))).inv ▷ (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ≫
      (tensorRightComp (assoc S' R R') (braid S' (R ⊗ R') ≫ assoc R R' S') S).inv ▷ (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ≫
      ((assoc S' R R' ⊗ₘ 𝟙 S) ◁ (tensorRightComp (braid S' (R ⊗ R')) (assoc R R' S') S).inv) ▷ (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ≫
      (α_ (assoc S' R R' ⊗ₘ 𝟙 S) ((braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))).hom ≫
      (assoc S' R R' ⊗ₘ 𝟙 S) ◁ (α_ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) (assoc R R' S' ⊗ₘ 𝟙 S) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))).hom ≫
      (assoc S' R R' ⊗ₘ 𝟙 S) ◁ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ◁ (assoc R R' S' ⊗ₘ 𝟙 S) ◁ (α_ (assoc R (R' ⊗ S') S) (𝟙 R ⊗ₘ assoc R' S' S) (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))).inv ≫
      (assoc S' R R' ⊗ₘ 𝟙 S) ◁ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ◁ (α_ (assoc R R' S' ⊗ₘ 𝟙 S) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))).inv ≫
      (α_ (assoc S' R R' ⊗ₘ 𝟙 S) (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) (((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))).inv ≫
      (𝟙 _ ⊗≫ ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) ◁ ((pentRevShiftMirror R R' S' S).hom ▷ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (α_ (assocInv R R' S' ⊗ₘ 𝟙 S) (assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S)) (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))).hom ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ◁ (α_ (assoc (R ⊗ R') S' S) (assoc R R' (S' ⊗ S)) (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))).hom ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ◁ (assoc (R ⊗ R') S' S ◁ ((assocNat (𝟙 R) (𝟙 R') (braid S' S)).inv ≫ (tensorIdLeft R R' (braid S' S)).hom ▷ assoc R R' (S ⊗ S')))) ⊗≫ 𝟙 _) ≫
      ((assoc S' R R' ⊗ₘ 𝟙 S) ◁ (tensorRightComp (braid S' (R ⊗ R')) (assoc R R' S') S).hom) ▷ (assocInv R R' S' ⊗ₘ 𝟙 S) ▷ (assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≫
      (tensorRightComp (assoc S' R R') (braid S' (R ⊗ R') ≫ assoc R R' S') S).hom ▷ (assocInv R R' S' ⊗ₘ 𝟙 S) ▷ (assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≫
      ((tensorFun B).map₂Iso ((hexR S' R R').prod (Iso.refl (𝟙 S)))).hom ▷ (assocInv R R' S' ⊗ₘ 𝟙 S) ▷ (assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≫
      (α_ (hexRTgt S' R R' ⊗ₘ 𝟙 S) (assocInv R R' S' ⊗ₘ 𝟙 S) (assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S'))).hom ≫
      (α_ (hexRTgt S' R R' ⊗ₘ 𝟙 S) (assocInv R R' S' ⊗ₘ 𝟙 S) (assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S'))).inv =
    ((braid S' R ⊗ₘ 𝟙 R') ≫ assoc R S' R' ≫ (𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ◁ (α_ (assoc R (R' ⊗ S') S) (𝟙 R ⊗ₘ assoc R' S' S) (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))).inv ≫
      (hexRTgt S' R R' ⊗ₘ 𝟙 S) ◁ (pentRevShiftMirror R R' S' S).hom ▷ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫
      (hexRTgt S' R R' ⊗ₘ 𝟙 S) ◁ (α_ (assocInv R R' S' ⊗ₘ 𝟙 S) (assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S)) (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))).hom ≫
      (hexRTgt S' R R' ⊗ₘ 𝟙 S) ◁ (assocInv R R' S' ⊗ₘ 𝟙 S) ◁ (α_ (assoc (R ⊗ R') S' S) (assoc R R' (S' ⊗ S)) (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))).hom ≫
      (hexRTgt S' R R' ⊗ₘ 𝟙 S) ◁ (α_ (assocInv R R' S' ⊗ₘ 𝟙 S) (assoc (R ⊗ R') S' S) (assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))).inv ≫
      (α_ (hexRTgt S' R R' ⊗ₘ 𝟙 S) ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S) (assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))).inv ≫
      ((hexRTgt S' R R' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S) ◁ (assocNat (𝟙 R) (𝟙 R') (braid S' S)).inv ≫
      ((hexRTgt S' R R' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S) ◁ (tensorIdLeft R R' (braid S' S)).hom ▷ assoc R R' (S ⊗ S') ≫
      (α_ (hexRTgt S' R R' ⊗ₘ 𝟙 S) ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S) ((𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S'))).hom ≫
      (hexRTgt S' R R' ⊗ₘ 𝟙 S) ◁ (α_ (assocInv R R' S' ⊗ₘ 𝟙 S) (assoc (R ⊗ R') S' S) ((𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S'))).hom ≫
      (α_ (hexRTgt S' R R' ⊗ₘ 𝟙 S) (assocInv R R' S' ⊗ₘ 𝟙 S) (assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S'))).inv := by
  calc _ = 𝟙 _ ⊗≫ ((tensorFun B).map₂Iso ((hexR S' R R').prod (Iso.refl (𝟙 S)))).inv ▷ (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ⊗≫ ((tensorRightComp (assoc S' R R') (braid S' (R ⊗ R') ≫ assoc R R' S') S).inv ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ◁ (tensorRightComp (braid S' (R ⊗ R')) (assoc R R' S') S).inv) ▷ (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ⊗≫
        (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) ◁ ((pentRevShiftMirror R R' S' S).hom ▷ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (α_ (assocInv R R' S' ⊗ₘ 𝟙 S) (assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S)) (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))).hom ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ◁ (α_ (assoc (R ⊗ R') S' S) (assoc R R' (S' ⊗ S)) (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))).hom ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ◁ (assoc (R ⊗ R') S' S ◁ ((assocNat (𝟙 R) (𝟙 R') (braid S' S)).inv ≫ (tensorIdLeft R R' (braid S' S)).hom ▷ assoc R R' (S ⊗ S')))) ≫ ((assoc S' R R' ⊗ₘ 𝟙 S) ◁ (tensorRightComp (braid S' (R ⊗ R')) (assoc R R' S') S).hom ≫ (tensorRightComp (assoc S' R R') (braid S' (R ⊗ R') ≫ assoc R R' S') S).hom) ▷ ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S'))) ⊗≫ ((tensorFun B).map₂Iso ((hexR S' R R').prod (Iso.refl (𝟙 S)))).hom ▷ ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ⊗≫ 𝟙 _ := by
          bicategory
    _ = 𝟙 _ ⊗≫ ((tensorFun B).map₂Iso ((hexR S' R R').prod (Iso.refl (𝟙 S)))).inv ▷ (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ⊗≫ ((tensorRightComp (assoc S' R R') (braid S' (R ⊗ R') ≫ assoc R R' S') S).inv ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ◁ (tensorRightComp (braid S' (R ⊗ R')) (assoc R R' S') S).inv) ▷ (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ⊗≫
        (((assoc S' R R' ⊗ₘ 𝟙 S) ◁ (tensorRightComp (braid S' (R ⊗ R')) (assoc R R' S') S).hom ≫ (tensorRightComp (assoc S' R R') (braid S' (R ⊗ R') ≫ assoc R R' S') S).hom) ▷ ((assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ≫ ((assoc S' R R' ≫ braid S' (R ⊗ R') ≫ assoc R R' S') ⊗ₘ 𝟙 S) ◁ ((pentRevShiftMirror R R' S' S).hom ▷ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (α_ (assocInv R R' S' ⊗ₘ 𝟙 S) (assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S)) (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))).hom ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ◁ (α_ (assoc (R ⊗ R') S' S) (assoc R R' (S' ⊗ S)) (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))).hom ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ◁ (assoc (R ⊗ R') S' S ◁ ((assocNat (𝟙 R) (𝟙 R') (braid S' S)).inv ≫ (tensorIdLeft R R' (braid S' S)).hom ▷ assoc R R' (S ⊗ S'))))) ⊗≫ ((tensorFun B).map₂Iso ((hexR S' R R').prod (Iso.refl (𝟙 S)))).hom ▷ ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((tensorFun B).map₂Iso ((hexR S' R R').prod (Iso.refl (𝟙 S)))).inv ▷ (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ⊗≫ (((tensorRightComp (assoc S' R R') (braid S' (R ⊗ R') ≫ assoc R R' S') S).inv ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ◁ (tensorRightComp (braid S' (R ⊗ R')) (assoc R R' S') S).inv) ≫ ((assoc S' R R' ⊗ₘ 𝟙 S) ◁ (tensorRightComp (braid S' (R ⊗ R')) (assoc R R' S') S).hom ≫ (tensorRightComp (assoc S' R R') (braid S' (R ⊗ R') ≫ assoc R R' S') S).hom)) ▷ (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ⊗≫ (((assoc S' R R' ≫ braid S' (R ⊗ R') ≫ assoc R R' S') ⊗ₘ 𝟙 S) ◁ ((pentRevShiftMirror R R' S' S).hom ▷ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (α_ (assocInv R R' S' ⊗ₘ 𝟙 S) (assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S)) (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))).hom ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ◁ (α_ (assoc (R ⊗ R') S' S) (assoc R R' (S' ⊗ S)) (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))).hom ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ◁ (assoc (R ⊗ R') S' S ◁ ((assocNat (𝟙 R) (𝟙 R') (braid S' S)).inv ≫ (tensorIdLeft R R' (braid S' S)).hom ▷ assoc R R' (S ⊗ S')))) ≫ ((tensorFun B).map₂Iso ((hexR S' R R').prod (Iso.refl (𝟙 S)))).hom ▷ ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S'))) ⊗≫ 𝟙 _ := by
          bicategory
    _ = 𝟙 _ ⊗≫ ((tensorFun B).map₂Iso ((hexR S' R R').prod (Iso.refl (𝟙 S)))).inv ▷ (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ⊗≫ (((tensorFun B).map₂Iso ((hexR S' R R').prod (Iso.refl (𝟙 S)))).hom ▷ ((assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ≫ (hexRTgt S' R R' ⊗ₘ 𝟙 S) ◁ ((pentRevShiftMirror R R' S' S).hom ▷ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (α_ (assocInv R R' S' ⊗ₘ 𝟙 S) (assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S)) (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))).hom ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ◁ (α_ (assoc (R ⊗ R') S' S) (assoc R R' (S' ⊗ S)) (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))).hom ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ◁ (assoc (R ⊗ R') S' S ◁ ((assocNat (𝟙 R) (𝟙 R') (braid S' S)).inv ≫ (tensorIdLeft R R' (braid S' S)).hom ▷ assoc R R' (S ⊗ S'))))) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
          simp only [Category.assoc, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id, id_whiskerRight]
          bicategory
    _ = 𝟙 _ ⊗≫ (((tensorFun B).map₂Iso ((hexR S' R R').prod (Iso.refl (𝟙 S)))).inv ≫ ((tensorFun B).map₂Iso ((hexR S' R R').prod (Iso.refl (𝟙 S)))).hom) ▷ (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ⊗≫ (hexRTgt S' R R' ⊗ₘ 𝟙 S) ◁ ((pentRevShiftMirror R R' S' S).hom ▷ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (α_ (assocInv R R' S' ⊗ₘ 𝟙 S) (assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S)) (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))).hom ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ◁ (α_ (assoc (R ⊗ R') S' S) (assoc R R' (S' ⊗ S)) (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))).hom ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ◁ (assoc (R ⊗ R') S' S ◁ ((assocNat (𝟙 R) (𝟙 R') (braid S' S)).inv ≫ (tensorIdLeft R R' (braid S' S)).hom ▷ assoc R R' (S ⊗ S')))) ⊗≫ 𝟙 _ := by
          bicategory
    _ = _ := by
          rw [Iso.inv_hom_id, id_whiskerRight]
          bicategory

end BraidedMonoidalBicategory
end Cattrace
