import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT15
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTrianglesMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f3PBpCore

/-!
# Region 6f of the MIRROR mate identity, Θᵐ-half, Stage 2, brick GBΘᵐ (pair 6) — slide_Vᵐ's tail against `g'ᵐ`'s `tensorLeftIso₃₃ R (hexS S S' R')`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CR's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT16` (md5 14cf88a9; generator `gen_region6fT16_mirror.py`). After Region6fT15ᵐ the cut
`cyclicShiftMirrorGBThetaSlide` — slide_Vᵐ's tail (to `R ⊗ b_{Vᵐ,R'}`), B4ᵐ's tail MATE inverted (inserting `(R ⊗ a•_{R',S,S'}) ⊙ Back' ⊙ a_{R,R',Vᵐ}`), `pentVar₃ R S S' R'`
on `a_{R,Vᵐ,R'}` (the left frame `R ⊗ a•_{S,S',R'}` among its four letters), then `blockBraidHalfRToWordR S S' R R'`'s `tensorLeftIso₃₃ R (hexS S S' R')` — is one cell of
`Xᵐ_Θ`'s tail. It equals `pentVar₃ R S S' R'` followed by the cancellation of its `R ⊗ a•_{S,S',R'}` against the tail's `R ⊗ a_{S,S',R'}` by
`whiskerLeftEquivCounit R (assocCounit S S' R')`, and by SU2's frame cell (C) inverted, `(R ⊗ a•_{R',S,S'}) ◁ (cyclicShiftBackFrame S R' R S')⁻¹`: no hexagon remains on
`R ⊗ b_{Vᵐ,R'}`.

THE ASYMMETRY with CR's GBΘ (the B1/B4 ↔ B2/B3 exchange of the mirror): CR's cut has B4's UNIT 3 `η_{S',S,R'} ⊗ R`, which cancels the tail's second cancellation
outright, so his frame is `pentVar₄⁻¹` with one cancellation. The mirror's B4ᵐ supplies the tail MATE instead, and SU2's FB-C
(`halfRBackTail_counit_inv_eq_backFrame S R' R S'`) turns "the second cancellation, then the tail mate inverted" into the frame cell (C) inverted.
The proof therefore runs in two layers: `gbThetaMirror_coreU` is CR's `gbTheta_core` transcribed onto the UNIT-insertion variants `cyclicShiftMirrorGBThetaSlideU`,
`cyclicShiftMirrorGBThetaFrameU` (the counit insertion `(whiskerLeftEquivCounit R (assocCounit R' S S')).symm` in unit 3's place; my left-slot lemma
`tensorLeftComp₃_tlWhisk_unitDressedLetter` at `μ_Vᵐ = unitDressedLetter (assocUnit S S' R') b_{Vᵐ,R'} (assocCounit R' S S')` (rfl), `map₂Iso_eq_tensorLeftIso₃₃`, the
zigzag `whiskerRightEquiv_assocUnit_assocCounit_left_mirror R' S' S R`, the six-form calc); `halfRBackTailMirror_inv_eq` is FB-C in iso form (the tail mate inverted =
the counit insertion ≪≫ (C)⁻¹ under `(R ⊗ a•_{R',S,S'}) ◁`); `gbThetaMirror_slide_eq` / `gbThetaMirror_frame_eq` write the actual cut and frame as the U-variants followed
by (C)⁻¹ (coherence); `gbThetaMirror_core` is their composite.

* `cyclicShiftMirrorGBThetaSlideU`, `cyclicShiftMirrorGBThetaFrameU`, `gbThetaMirror_coreU`; `halfRBackTailMirror_inv_eq`, `gbThetaMirror_slide_eq`, `gbThetaMirror_frame_eq`;
  **`gbThetaMirror_core : cyclicShiftMirrorGBThetaSlide = cyclicShiftMirrorGBThetaFrame`**;
* `cyclicShiftMirrorMiddleTailΘ₉`, `middleThetaMirror_tail₉`; `cyclicShiftMirrorMiddleΘ₁₂`, `middleThetaMirror_eq₁₂`; `middleThetaMirror_eq_stage2 : cyclicShiftMirrorMiddleΘ =
  cyclicShiftMirrorMiddleΘ₁₂` — PROVED. `Yᵐ_Θ` after the Θᵐ-side Stage 2 (bricks 1, 2, 5, 6 applied; pair 3's LHS `cyclicShiftMirrorThetaFPartK` (brick FBΘᵐ, Region6fTFBᵐ,
  applied in Region6fT17ᵐ) and pair 4's LHS `cyclicShiftMirrorThetaPBpLHS` (the brick PB'Θᵐ) as single cells).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
open scoped CategoryTheory.Prod
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The unit-insertion variant of pair 6's cut (the transcription of CR's `cyclicShiftGBThetaSlide`): slide_Vᵐ's tail, the counit insertion
`(whiskerLeftEquivCounit R (assocCounit R' S S')).symm` (where the mirror's cut has B4ᵐ's tail mate inverted), `pentVar₃ R S S' R'`, `tensorLeftIso₃₃ R (hexS S S' R')`. -/
def cyclicShiftMirrorGBThetaSlideU (R R' S S' : B) :
    (assoc R (S ⊗ S') R') ≫ ((𝟙 R ⊗ₘ assoc S S' R') ≫ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S')) ≅ ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R')) ≫ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R (S ⊗ S') R') (cyclicShiftMirrorSlideVTail R R' S S') ≪⊗≫
    whiskerLeftIso ((assoc R (S ⊗ S') R') ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R')) (whiskerLeftEquivCounit R (assocCounit R' S S')).symm ≪⊗≫
    whiskerRightIso (pentVar₃ R S S' R')  ((𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S')) ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R')) (whiskerRightIso (tensorLeftIso₃₃ R (hexS S S' R')) (𝟙 R ⊗ₘ assoc R' S S')) ≪⊗≫
    Iso.refl _

/-- The unit-insertion variant of the frame (the transcription of CR's `cyclicShiftGBThetaFrame`): `pentVar₃ R S S' R'` and the cancellation of its
`R ⊗ a•_{S,S',R'}` against the tail's `R ⊗ a_{S,S',R'}` by `whiskerLeftEquivCounit R (assocCounit S S' R')`. -/
def cyclicShiftMirrorGBThetaFrameU (R R' S S' : B) :
    (assoc R (S ⊗ S') R') ≫ ((𝟙 R ⊗ₘ assoc S S' R') ≫ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S')) ≅ ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R')) ≫ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (pentVar₃ R S S' R')  ((𝟙 R ⊗ₘ assoc S S' R') ≫ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S')) ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R')) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S S' R')) (((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- **GBΘᵐ core, unit-insertion layer** (CR's `gbTheta_core` transcribed): the slide side equals the frame side. -/
theorem gbThetaMirror_coreU (R R' S S' : B) : cyclicShiftMirrorGBThetaSlideU R R' S S' = cyclicShiftMirrorGBThetaFrameU R R' S S' := by
  have hμ : cyclicShiftMirrorThetaSlideVLetter R' S S' =
      unitDressedLetter (assocUnit S S' R') (braid (S ⊗ S') R') (assocCounit R' S S') := rfl
  have hL2 : (tlWhisk R (hexS S S' R')).symm =
      (tensorLeftComp₃ R (𝟙 S ⊗ₘ braid S' R') (assocInv S R' S') (braid S R' ⊗ₘ 𝟙 S')).symm ≪≫
        (tensorLeftIso₃₃ R (hexS S S' R')).symm ≪≫ tensorLeftComp₃ R (assocInv S S' R') (braid (S ⊗ S') R') (assocInv R' S S') := by
    rw [show tlWhisk R (hexS S S' R') = (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 R)) (hexS S S' R')) from rfl,
      map₂Iso_eq_tensorLeftIso₃₃, Iso.trans_symm, Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc]
  unfold cyclicShiftMirrorGBThetaSlideU cyclicShiftMirrorGBThetaFrameU cyclicShiftMirrorSlideVTail
  rw [hμ, hL2, tensorLeftComp₃_tlWhisk_unitDressedLetter]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, tensorLeftComp₃, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  have hU : (whiskerLeftEquivUnit R (assocCounit S S' R').symm).inv = (whiskerLeftEquivCounit R (assocCounit S S' R')).hom := by
    have h := whiskerLeftEquivCounit_symm_eq R (assocCounit S S' R').symm
    rw [Iso.symm_symm_eq] at h
    rw [h]; rfl
  have hT : (𝟙 R ⊗ₘ assocInv S S' R') ◁ (whiskerLeftEquivCounit R (assocUnit S S' R').symm).hom =
      (α_ (𝟙 R ⊗ₘ assocInv S S' R') (𝟙 R ⊗ₘ assoc S S' R') (𝟙 R ⊗ₘ assocInv S S' R')).inv ≫ (whiskerLeftEquivCounit R (assocCounit S S' R')).hom ▷ (𝟙 R ⊗ₘ assocInv S S' R') ≫ (λ_ (𝟙 R ⊗ₘ assocInv S S' R')).hom ≫ (ρ_ (𝟙 R ⊗ₘ assocInv S S' R')).inv := by
    have h := whiskerRightEquiv_assocUnit_assocCounit_left_mirror R' S' S R
    rw [← hU]
    calc (𝟙 R ⊗ₘ assocInv S S' R') ◁ (whiskerLeftEquivCounit R (assocUnit S S' R').symm).hom
        = (α_ (𝟙 R ⊗ₘ assocInv S S' R') (𝟙 R ⊗ₘ assoc S S' R') (𝟙 R ⊗ₘ assocInv S S' R')).inv ≫ (whiskerLeftEquivUnit R (assocCounit S S' R').symm).inv ▷ (𝟙 R ⊗ₘ assocInv S S' R') ≫
            ((whiskerLeftEquivUnit R (assocCounit S S' R').symm).hom ▷ (𝟙 R ⊗ₘ assocInv S S' R') ≫ (α_ (𝟙 R ⊗ₘ assocInv S S' R') (𝟙 R ⊗ₘ assoc S S' R') (𝟙 R ⊗ₘ assocInv S S' R')).hom ≫ (𝟙 R ⊗ₘ assocInv S S' R') ◁ (whiskerLeftEquivCounit R (assocUnit S S' R').symm).hom) := by
          simp only [inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc]
      _ = _ := by rw [h]
  calc _ = 𝟙 ((assoc R (S ⊗ S') R') ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S')) ⊗≫
        (assoc R (S ⊗ S') R') ◁ ((𝟙 R ⊗ₘ assoc S S' R') ◁ ((((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ◁ (tensorLeftComp R (assocInv S R' S') (braid S R' ⊗ₘ 𝟙 S')).hom) ≫ ((tensorLeftComp R (𝟙 S ⊗ₘ braid S' R') (assocInv S R' S' ≫ (braid S R' ⊗ₘ 𝟙 S'))).hom ≫ (tensorLeftComp R (𝟙 S ⊗ₘ braid S' R') (assocInv S R' S' ≫ (braid S R' ⊗ₘ 𝟙 S'))).inv) ≫ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ◁ (tensorLeftComp R (assocInv S R' S') (braid S R' ⊗ₘ 𝟙 S')).inv)) ▷ (𝟙 R ⊗ₘ assoc R' S S'))) ⊗≫
        (assoc R (S ⊗ S') R') ◁ ((𝟙 R ⊗ₘ assoc S S' R') ◁ ((tensorLeftIso₃₃ R (hexS S S' R')).inv ▷ (𝟙 R ⊗ₘ assoc R' S S'))) ⊗≫
        (assoc R (S ⊗ S') R') ◁ ((𝟙 R ⊗ₘ assoc S S' R') ◁ ((((𝟙 R ⊗ₘ assocInv S S' R') ◁ (tensorLeftComp R (braid (S ⊗ S') R') (assocInv R' S S')).hom) ≫ ((tensorLeftComp R (assocInv S S' R') (braid (S ⊗ S') R' ≫ assocInv R' S S')).hom ≫ (tensorLeftComp R (assocInv S S' R') (braid (S ⊗ S') R' ≫ assocInv R' S S')).inv) ≫ ((𝟙 R ⊗ₘ assocInv S S' R') ◁ (tensorLeftComp R (braid (S ⊗ S') R') (assocInv R' S S')).inv)) ▷ (𝟙 R ⊗ₘ assoc R' S S'))) ⊗≫
        (assoc R (S ⊗ S') R') ◁ ((whiskerLeftEquivCounit R (assocUnit S S' R').symm).hom ▷ ((𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ⊗≫
        (assoc R (S ⊗ S') R') ◁ ((𝟙 R ⊗ₘ braid (S ⊗ S') R') ◁ ((whiskerLeftEquivCounit R (assocCounit R' S S')).hom ≫ (whiskerLeftEquivCounit R (assocCounit R' S S')).inv)) ⊗≫
        (pentVar₃ R S S' R').hom ▷ ((𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S')) ⊗≫ ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R')) ◁ ((tensorLeftIso₃₃ R (hexS S S' R')).hom ▷ (𝟙 R ⊗ₘ assoc R' S S')) ⊗≫ 𝟙 (((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R')) ≫ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S')) := by
        bicategory
    _ = 𝟙 ((assoc R (S ⊗ S') R') ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S')) ⊗≫
        (assoc R (S ⊗ S') R') ◁ ((𝟙 R ⊗ₘ assoc S S' R') ◁ ((tensorLeftIso₃₃ R (hexS S S' R')).inv ▷ (𝟙 R ⊗ₘ assoc R' S S'))) ⊗≫
        ((assoc R (S ⊗ S') R') ◁ ((whiskerLeftEquivCounit R (assocUnit S S' R').symm).hom ▷ ((𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ≫ (pentVar₃ R S S' R').hom ▷ (𝟙 (R ⊗ ((S ⊗ S') ⊗ R')) ≫ ((𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S')))) ⊗≫
        ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R')) ◁ ((tensorLeftIso₃₃ R (hexS S S' R')).hom ▷ (𝟙 R ⊗ₘ assoc R' S S')) ⊗≫ 𝟙 (((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R')) ≫ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S')) := by
        simp only [Iso.hom_inv_id, Category.id_comp, whiskerLeft_hom_inv, whiskerLeft_id, id_whiskerRight]
        bicategory
    _ = 𝟙 ((assoc R (S ⊗ S') R') ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S')) ⊗≫
        (assoc R (S ⊗ S') R') ◁ ((𝟙 R ⊗ₘ assoc S S' R') ◁ ((tensorLeftIso₃₃ R (hexS S S' R')).inv ▷ (𝟙 R ⊗ₘ assoc R' S S'))) ⊗≫
        ((pentVar₃ R S S' R').hom ▷ (((𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R')) ≫ ((𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ≫ ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S S' R')) ◁ ((whiskerLeftEquivCounit R (assocUnit S S' R').symm).hom ▷ ((𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S')))) ⊗≫
        ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R')) ◁ ((tensorLeftIso₃₃ R (hexS S S' R')).hom ▷ (𝟙 R ⊗ₘ assoc R' S S')) ⊗≫ 𝟙 (((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R')) ≫ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S')) := by
        rw [whisker_exchange]
    _ = 𝟙 ((assoc R (S ⊗ S') R') ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S')) ⊗≫
        ((assoc R (S ⊗ S') R') ◁ ((𝟙 R ⊗ₘ assoc S S' R') ◁ ((tensorLeftIso₃₃ R (hexS S S' R')).inv ▷ (𝟙 R ⊗ₘ assoc R' S S'))) ≫ (pentVar₃ R S S' R').hom ▷ ((𝟙 R ⊗ₘ assoc S S' R') ≫ (((𝟙 R ⊗ₘ assocInv S S' R') ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ (𝟙 R ⊗ₘ assocInv R' S S')) ≫ (𝟙 R ⊗ₘ assoc R' S S')))) ⊗≫
        ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R')) ◁ (((𝟙 R ⊗ₘ assocInv S S' R') ◁ (whiskerLeftEquivCounit R (assocUnit S S' R').symm).hom) ▷ ((𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ⊗≫
        ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R')) ◁ ((tensorLeftIso₃₃ R (hexS S S' R')).hom ▷ (𝟙 R ⊗ₘ assoc R' S S')) ⊗≫ 𝟙 (((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R')) ≫ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S')) := by
        bicategory
    _ = 𝟙 ((assoc R (S ⊗ S') R') ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S')) ⊗≫
        ((pentVar₃ R S S' R').hom ▷ ((𝟙 R ⊗ₘ assoc S S' R') ≫ (((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ≫ ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S S' R')) ◁ ((𝟙 R ⊗ₘ assoc S S' R') ◁ ((tensorLeftIso₃₃ R (hexS S S' R')).inv ▷ (𝟙 R ⊗ₘ assoc R' S S')))) ⊗≫
        ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R')) ◁ (((𝟙 R ⊗ₘ assocInv S S' R') ◁ (whiskerLeftEquivCounit R (assocUnit S S' R').symm).hom) ▷ ((𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ⊗≫
        ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R')) ◁ ((tensorLeftIso₃₃ R (hexS S S' R')).hom ▷ (𝟙 R ⊗ₘ assoc R' S S')) ⊗≫ 𝟙 (((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R')) ≫ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S')) := by
        rw [whisker_exchange]
    _ = 𝟙 ((assoc R (S ⊗ S') R') ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S')) ⊗≫ (pentVar₃ R S S' R').hom ▷ ((𝟙 R ⊗ₘ assoc S S' R') ≫ (((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ⊗≫
        ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R')) ◁ ((((𝟙 R ⊗ₘ assocInv S S' R') ≫ (𝟙 R ⊗ₘ assoc S S' R')) ◁ ((tensorLeftIso₃₃ R (hexS S S' R')).inv ▷ (𝟙 R ⊗ₘ assoc R' S S')) ≫ (whiskerLeftEquivCounit R (assocCounit S S' R')).hom ▷ (((𝟙 R ⊗ₘ assocInv S S' R') ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ (𝟙 R ⊗ₘ assocInv R' S S')) ≫ (𝟙 R ⊗ₘ assoc R' S S')))) ⊗≫
        ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R')) ◁ ((tensorLeftIso₃₃ R (hexS S S' R')).hom ▷ (𝟙 R ⊗ₘ assoc R' S S')) ⊗≫ 𝟙 (((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R')) ≫ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S')) := by
        rw [hT]; bicategory
    _ = 𝟙 ((assoc R (S ⊗ S') R') ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S')) ⊗≫ (pentVar₃ R S S' R').hom ▷ ((𝟙 R ⊗ₘ assoc S S' R') ≫ (((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ⊗≫
        ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R')) ◁ (((whiskerLeftEquivCounit R (assocCounit S S' R')).hom ▷ (((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S')) ≫ 𝟙 (R ⊗ (S ⊗ (S' ⊗ R'))) ◁ ((tensorLeftIso₃₃ R (hexS S S' R')).inv ▷ (𝟙 R ⊗ₘ assoc R' S S')))) ⊗≫
        ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R')) ◁ ((tensorLeftIso₃₃ R (hexS S S' R')).hom ▷ (𝟙 R ⊗ₘ assoc R' S S')) ⊗≫ 𝟙 (((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R')) ≫ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S')) := by
        rw [whisker_exchange]
    _ = 𝟙 ((assoc R (S ⊗ S') R') ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S')) ⊗≫ (pentVar₃ R S S' R').hom ▷ ((𝟙 R ⊗ₘ assoc S S' R') ≫ (((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ⊗≫
        ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R')) ◁ ((whiskerLeftEquivCounit R (assocCounit S S' R')).hom ▷ (((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ⊗≫
        ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R')) ◁ (((tensorLeftIso₃₃ R (hexS S S' R')).inv ≫ (tensorLeftIso₃₃ R (hexS S S' R')).hom) ▷ (𝟙 R ⊗ₘ assoc R' S S')) ⊗≫ 𝟙 (((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R')) ≫ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S')) := by
        bicategory
    _ = _ := by
        rw [Iso.inv_hom_id, id_whiskerRight]; bicategory

/-- SU2's FB-C at the letters `(S, R', R, S')` in iso form: B4ᵐ's tail mate inverted is the counit insertion `(R ⊗ a•_{R',S,S'}) ⊙ (R ⊗ a_{R',S,S'})` followed by SU2's frame
cell (C) `cyclicShiftBackFrame S R' R S'` inverted under `(R ⊗ a•_{R',S,S'}) ◁` (`halfRBackTail_counit_inv_eq_backFrame`). -/
theorem halfRBackTailMirror_inv_eq (R R' S S' : B) :
    (blockBraidHalfRBackTail S R' R S').symm =
      (whiskerLeftEquivCounit R (assocCounit R' S S')).symm ≪≫ whiskerLeftIso (𝟙 R ⊗ₘ assocInv R' S S') (cyclicShiftBackFrame S R' R S').symm := by
  have h : whiskerLeftIso (𝟙 R ⊗ₘ assocInv R' S S') (cyclicShiftBackFrame S R' R S') =
      blockBraidHalfRBackTail S R' R S' ≪≫ (whiskerLeftEquivCounit R (assocCounit R' S S')).symm :=
    Iso.ext (halfRBackTail_counit_inv_eq_backFrame S R' R S').symm
  have h' := congrArg Iso.inv h
  simp only [whiskerLeftIso_inv, Iso.trans_inv, Iso.symm_inv] at h'
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
  rw [h', Iso.inv_hom_id_assoc]

set_option maxHeartbeats 1000000 in
/-- The cut is its unit-insertion variant followed by SU2's frame cell (C) inverted: two interchanges carry `(R ⊗ a•_{R',S,S'}) ◁ (C)⁻¹` past `pentVar₃ R S S' R'` and
past `tensorLeftIso₃₃ R (hexS S S' R')`, which act on other letters. -/
theorem gbThetaMirror_slide_eq (R R' S S' : B) :
    cyclicShiftMirrorGBThetaSlide R R' S S' =
      cyclicShiftMirrorGBThetaSlideU R R' S S' ≪⊗≫ whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) (cyclicShiftBackFrame S R' R S').symm ≪⊗≫ Iso.refl _ := by
  unfold cyclicShiftMirrorGBThetaSlide cyclicShiftMirrorGBThetaSlideU
  rw [halfRBackTailMirror_inv_eq]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  calc _ = 𝟙 (assoc R (S ⊗ S') R' ≫ ((𝟙 R ⊗ₘ assoc S S' R') ≫ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ⊗≫ assoc R (S ⊗ S') R' ◁ (cyclicShiftMirrorSlideVTail R R' S S').hom ⊗≫ (assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R')) ◁ (whiskerLeftEquivCounit R (assocCounit R' S S')).inv ⊗≫ (assoc R (S ⊗ S') R' ◁ ((𝟙 R ⊗ₘ braid (S ⊗ S') R') ◁ ((𝟙 R ⊗ₘ assocInv R' S S') ◁ (cyclicShiftBackFrame S R' R S').inv)) ≫ (pentVar₃ R S S' R').hom ▷ ((𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ blockBraidBack S S' R R' ≫ assoc R R' (S ⊗ S'))) ⊗≫ ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R')) ◁ ((tensorLeftIso₃₃ R (hexS S S' R')).hom ▷ (blockBraidBack S S' R R' ≫ assoc R R' (S ⊗ S'))) ⊗≫ 𝟙 (((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R')) ≫ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ blockBraidBack S S' R R' ≫ assoc R R' (S ⊗ S')) := by
        bicategory
    _ = 𝟙 (assoc R (S ⊗ S') R' ≫ ((𝟙 R ⊗ₘ assoc S S' R') ≫ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ⊗≫ assoc R (S ⊗ S') R' ◁ (cyclicShiftMirrorSlideVTail R R' S S').hom ⊗≫ (assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R')) ◁ (whiskerLeftEquivCounit R (assocCounit R' S S')).inv ⊗≫ ((pentVar₃ R S S' R').hom ▷ ((𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S')) ≫ ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S S' R')) ◁ ((𝟙 R ⊗ₘ braid (S ⊗ S') R') ◁ ((𝟙 R ⊗ₘ assocInv R' S S') ◁ (cyclicShiftBackFrame S R' R S').inv))) ⊗≫ ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R')) ◁ ((tensorLeftIso₃₃ R (hexS S S' R')).hom ▷ (blockBraidBack S S' R R' ≫ assoc R R' (S ⊗ S'))) ⊗≫ 𝟙 (((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R')) ≫ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ blockBraidBack S S' R R' ≫ assoc R R' (S ⊗ S')) := by
        rw [whisker_exchange]
    _ = 𝟙 (assoc R (S ⊗ S') R' ≫ ((𝟙 R ⊗ₘ assoc S S' R') ≫ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ⊗≫ assoc R (S ⊗ S') R' ◁ (cyclicShiftMirrorSlideVTail R R' S S').hom ⊗≫ (assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R')) ◁ (whiskerLeftEquivCounit R (assocCounit R' S S')).inv ⊗≫ (pentVar₃ R S S' R').hom ▷ ((𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S')) ⊗≫ ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R')) ◁ (((𝟙 R ⊗ₘ assocInv S S' R') ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ (𝟙 R ⊗ₘ assocInv R' S S')) ◁ (cyclicShiftBackFrame S R' R S').inv ≫ (tensorLeftIso₃₃ R (hexS S S' R')).hom ▷ (blockBraidBack S S' R R' ≫ assoc R R' (S ⊗ S'))) ⊗≫ 𝟙 (((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R')) ≫ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ blockBraidBack S S' R R' ≫ assoc R R' (S ⊗ S')) := by
        bicategory
    _ = 𝟙 (assoc R (S ⊗ S') R' ≫ ((𝟙 R ⊗ₘ assoc S S' R') ≫ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ⊗≫ assoc R (S ⊗ S') R' ◁ (cyclicShiftMirrorSlideVTail R R' S S').hom ⊗≫ (assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R')) ◁ (whiskerLeftEquivCounit R (assocCounit R' S S')).inv ⊗≫ (pentVar₃ R S S' R').hom ▷ ((𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S')) ⊗≫ ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R')) ◁ ((tensorLeftIso₃₃ R (hexS S S' R')).hom ▷ (𝟙 R ⊗ₘ assoc R' S S') ≫ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ◁ (cyclicShiftBackFrame S R' R S').inv) ⊗≫ 𝟙 (((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R')) ≫ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ blockBraidBack S S' R R' ≫ assoc R R' (S ⊗ S')) := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

set_option maxHeartbeats 1000000 in
/-- The frame is its unit-insertion variant followed by SU2's frame cell (C) inverted (coherence). -/
theorem gbThetaMirror_frame_eq (R R' S S' : B) :
    cyclicShiftMirrorGBThetaFrame R R' S S' =
      cyclicShiftMirrorGBThetaFrameU R R' S S' ≪⊗≫ whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) (cyclicShiftBackFrame S R' R S').symm ≪⊗≫ Iso.refl _ := by
  unfold cyclicShiftMirrorGBThetaFrame cyclicShiftMirrorGBThetaFrameU
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  bicategory

/-- **Brick GBΘᵐ (pair 6).** The cut equals the frame: the unit-insertion layer (`gbThetaMirror_coreU`) and SU2's frame cell (C). -/
theorem gbThetaMirror_core (R R' S S' : B) : cyclicShiftMirrorGBThetaSlide R R' S S' = cyclicShiftMirrorGBThetaFrame R R' S S' := by
  rw [gbThetaMirror_slide_eq, gbThetaMirror_frame_eq, gbThetaMirror_coreU]

/-- `Xᵐ_Θ`'s tail after brick GBΘᵐ: the frame side `cyclicShiftMirrorGBThetaFrame` in place of the slide side. -/
def cyclicShiftMirrorMiddleTailΘ₉ (R R' S S' : B) : cyclicShiftMirrorMid S S' R R' ≅ cyclicShiftMirrorOpenWord₅Θ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso ((braidNat (assoc R' S S') (𝟙 R)).symm) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso ((cyclicShiftMirrorKillThetaRRest₂ R R' S S').symm) (braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorKSThetaRFrame R R' S S') (braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorSlideVMid R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ braid ((S ⊗ S') ⊗ R') R) (whiskerRightIso ((assocCounit R (S ⊗ S') R').symm) ((𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso (assocUnit (S ⊗ S') R' R) (braid ((S ⊗ S') ⊗ R') R ≫ assocInv R (S ⊗ S') R' ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) (whiskerRightIso (hexS (S ⊗ S') R' R) (assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) (whiskerRightIso ((blockBraidFrontHalfRHead S R' R S').symm) ((braid (S ⊗ S') R ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) (whiskerRightIso (assocUnit S S' (R ⊗ R')) (blockBraidFront S S' R R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ (braid (S ⊗ S') R ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (cyclicShiftMirrorThetaPBpLHS R R' S S') (assocInv S S' (R ⊗ R') ≫ blockBraidFront S S' R R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ (braid (S ⊗ S') R ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R') ≫ blockBraidFront S S' R R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ (braid (S ⊗ S') R ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftMirrorGBThetaFrame R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R') ≫ blockBraidFront S S' R R') (whiskerRightIso (tensorRightIso₃₃ (hexS S S' R) R') (assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ blockBraidBack S S' R R' ≫ assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R') ≫ blockBraidFront S S' R R' ≫ ((𝟙 S ⊗ₘ braid S' R) ⊗ₘ 𝟙 R') ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ blockBraidBack S S' R R') ((assocUnit R R' (S ⊗ S')).symm) ≪⊗≫
    Iso.refl _

/-- Brick GBΘᵐ (pair 6) is `gbThetaMirror_core`: `cyclicShiftMirrorMiddleTailΘ₈ = cyclicShiftMirrorMiddleTailΘ₉`. -/
theorem middleThetaMirror_tail₉ (R R' S S' : B) : cyclicShiftMirrorMiddleTailΘ₈ R R' S S' = cyclicShiftMirrorMiddleTailΘ₉ R R' S S' := by
  unfold cyclicShiftMirrorMiddleTailΘ₈ cyclicShiftMirrorMiddleTailΘ₉
  rw [gbThetaMirror_core]

/-- `Xᵐ_Θ¹²`: `Xᵐ_Θ¹¹` after pair 6 (GBΘᵐ) — `Yᵐ_Θ` after the Θᵐ-side bricks 1, 2, 5, 6, with pair 3's LHS `cyclicShiftMirrorThetaFPartK` (BB's brick
`thetaFPartKMirror_eq_frame`, Region6fTFBᵐ) and pair 4's LHS `cyclicShiftMirrorThetaPBpLHS` (the brick PB'Θᵐ) as single cells. -/
def cyclicShiftMirrorMiddleΘ₁₂ (R R' S S' : B) : cyclicShiftMirrorOpenWord₀Θ R R' S S' ≅ cyclicShiftMirrorOpenWord₅Θ R R' S S' :=
  cyclicShiftMirrorMiddleHeadΘ₉ R R' S S' ≪≫ cyclicShiftMirrorMiddleTailΘ₉ R R' S S'

/-- `Xᵐ_Θ¹¹ = Xᵐ_Θ¹²`. -/
theorem middleThetaMirror_eq₁₂ (R R' S S' : B) : cyclicShiftMirrorMiddleΘ₁₁ R R' S S' = cyclicShiftMirrorMiddleΘ₁₂ R R' S S' := by
  unfold cyclicShiftMirrorMiddleΘ₁₁ cyclicShiftMirrorMiddleΘ₁₂
  rw [middleThetaMirror_tail₉]

/-- The Θᵐ-half's Stage 2 so far: `cyclicShiftMirrorMiddleΘ = cyclicShiftMirrorMiddleΘ₁₂` (Stage 1, then pairs 3 grouped, 1, 2, the tail regrouped, 5, pair 6's cut, 6). -/
theorem middleThetaMirror_eq_stage2 (R R' S S' : B) : cyclicShiftMirrorMiddleΘ R R' S S' = cyclicShiftMirrorMiddleΘ₁₂ R R' S S' := by
  rw [middleThetaMirror_eq_stage1, middleThetaMirror_eq₆, middleThetaMirror_eq₇, middleThetaMirror_eq₈, middleThetaMirror_eq₉, middleThetaMirror_eq₁₀,
    middleThetaMirror_eq₁₁, middleThetaMirror_eq₁₂]

end BraidedMonoidalBicategory
end Cattrace
