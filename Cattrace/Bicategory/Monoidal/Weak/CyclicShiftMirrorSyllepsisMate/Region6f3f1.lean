import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f3e

/-!
# Region 6f₃f₁ of the MIRROR mate identity: the Mᵐ-half, Stage 2, P2.4aᵐ — slide_Wᵐ's tail split off

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3f1` (md5 f91da123; generator `gen_region6f3f1_mirror.py`). In `cyclicShiftMirrorSlideWHexRest`
the cells on the letters right of the braid — the two fusions to `S ⊗ hexRTgt S' R R'`, `(tlWhisk S (hexR S' R R'))⁻¹`, the fusion with `S ⊗ a•_{R,R',S'}`,
`tlWhisk S μ_Wᵐ` — are interleaved with the slide of `(b_{S',R} ⊗ R') ⊗ S` across `S` (one interchange, as in Region6f3d₁ᵐ; slide_Wᵐ has no second slid `a`).
`cyclicShiftMirrorSlideWHexTail` is the g'ᵐ-side twin of `cyclicShiftMirrorSlideZTail`: its `(tlWhisk S (hexR S' R R'))⁻¹` is the partner of
`blockBraidHalfLToWordL S S' R R'`'s `tensorLeftIso₃₃ S (hexR S' R R')` (GBᵐ).

* `cyclicShiftMirrorSlideWHexTail`, `cyclicShiftMirrorSlideWHexMid`, `slideWHexRestMirror_eq_tail` (one pinned `whisker_exchange`) — PROVED.

Dictionary of this module: the slide-W atoms of Region6e6ᵐ and the W-side letters `x ⊗ₘ 𝟙 S ↦ 𝟙 S ⊗ₘ xᵐ`, `𝟙 S ⊗ₘ y ↦ yᵐ ⊗ₘ 𝟙 S`; `tensorRightComp₃ … S ↦ tensorLeftComp₃ S …`.
The pinned interchange transcribes.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- slide_Wᵐ's tail: the fusions of `S ⊗ hexRTgt S' R R'`'s three letters, `(tlWhisk S (hexR S' R R'))⁻¹`, the fusion with `S ⊗ a•_{R,R',S'}`, `tlWhisk S μ_Wᵐ` — from
`(S ⊗ hexRTgt S' R R')[three letters] ⊙ (S ⊗ a•_{R,R',S'})` to `S ⊗ (a_{S',R,R'} ⊙ b_{S',Wᵐ})` (the mirror of CS's `cyclicShiftSlideWHexTail`, the g'ᵐ-side twin of
`cyclicShiftMirrorSlideZTail`). -/
def cyclicShiftMirrorSlideWHexTail (R R' S S' : B) :
    ((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R'))) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≅ 𝟙 S ⊗ₘ (assoc S' R R' ≫ braid S' (R ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tensorLeftComp₃ S (braid S' R ⊗ₘ 𝟙 R') (assoc R S' R') (𝟙 R ⊗ₘ braid S' R')) (𝟙 S ⊗ₘ assocInv R R' S') ≪⊗≫
    whiskerRightIso (tlWhisk S (hexR S' R R')).symm (𝟙 S ⊗ₘ assocInv R R' S') ≪⊗≫
    tensorLeftComp S (hexRSrc S' R R') (assocInv R R' S') ≪⊗≫
    tlWhisk S (cyclicShiftMirrorSlideWLetter R R' S') ≪⊗≫
    Iso.refl _

/-- slide_Wᵐ's hex form after the preparation and before the tail: the slides of `a•_{R,R',S'} ⊗ S` and of the three letters of `hexRTgt S' R R' ⊗ S` (with their
unfusions) across `S`. -/
def cyclicShiftMirrorSlideWHexMid (R R' S S' : B) :
    ((hexRTgt S' R R' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) ≫ braid ((R ⊗ R') ⊗ S') S ≅ braid ((S' ⊗ R) ⊗ R') S ≫ (((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R'))) ≫ (𝟙 S ⊗ₘ assocInv R R' S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (hexRTgt S' R R' ⊗ₘ 𝟙 S) (braidNat (assocInv R R' S') (𝟙 S)) ≪⊗≫
    whiskerRightIso (whiskerRightIso (tensorRightComp (braid S' R ⊗ₘ 𝟙 R') (assoc R S' R' ≫ (𝟙 R ⊗ₘ braid S' R')) S).symm (braid (R ⊗ (R' ⊗ S')) S)) (𝟙 S ⊗ₘ assocInv R R' S') ≪⊗≫
    whiskerRightIso (whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) (whiskerRightIso (tensorRightComp (assoc R S' R') (𝟙 R ⊗ₘ braid S' R') S).symm (braid (R ⊗ (R' ⊗ S')) S))) (𝟙 S ⊗ₘ assocInv R R' S') ≪⊗≫
    whiskerRightIso (whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) (whiskerLeftIso (assoc R S' R' ⊗ₘ 𝟙 S) (braidNat (𝟙 R ⊗ₘ braid S' R') (𝟙 S)))) (𝟙 S ⊗ₘ assocInv R R' S') ≪⊗≫
    whiskerRightIso (whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) (whiskerRightIso (braidNat (assoc R S' R') (𝟙 S)) (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')))) (𝟙 S ⊗ₘ assocInv R R' S') ≪⊗≫
    whiskerRightIso (whiskerRightIso (braidNat (braid S' R ⊗ₘ 𝟙 R') (𝟙 S)) ((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')))) (𝟙 S ⊗ₘ assocInv R R' S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- The rest of slide_Wᵐ's hex form is the letter slides followed by the tail: the slide of `(b_{S',R} ⊗ R') ⊗ S` passes the first fusion (one pinned interchange). -/
theorem slideWHexRestMirror_eq_tail (R R' S S' : B) :
    cyclicShiftMirrorSlideWHexRest R R' S S' = cyclicShiftMirrorSlideWHexMid R R' S S' ≪⊗≫ whiskerLeftIso (braid ((S' ⊗ R) ⊗ R') S) (cyclicShiftMirrorSlideWHexTail R R' S S') := by
  ext
  simp only [cyclicShiftMirrorSlideWHexRest, cyclicShiftMirrorSlideWHexMid, cyclicShiftMirrorSlideWHexTail, tensorLeftComp₃, squarePaste_hom, bicategoricalIsoComp,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 (((hexRTgt S' R R' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) ≫ braid ((R ⊗ R') ⊗ S') S) ⊗≫
        (hexRTgt S' R R' ⊗ₘ 𝟙 S) ◁ (braidNat (assocInv R R' S') (𝟙 S)).hom ⊗≫
        ((tensorRightComp (braid S' R ⊗ₘ 𝟙 R') (assoc R S' R' ≫ (𝟙 R ⊗ₘ braid S' R')) S).inv ▷ braid (R ⊗ (R' ⊗ S')) S) ▷ (𝟙 S ⊗ₘ assocInv R R' S') ⊗≫
        (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ◁ ((tensorRightComp (assoc R S' R') (𝟙 R ⊗ₘ braid S' R') S).inv ▷ braid (R ⊗ (R' ⊗ S')) S)) ▷ (𝟙 S ⊗ₘ assocInv R R' S') ⊗≫
        (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ◁ ((assoc R S' R' ⊗ₘ 𝟙 S) ◁ (braidNat (𝟙 R ⊗ₘ braid S' R') (𝟙 S)).hom)) ▷ (𝟙 S ⊗ₘ assocInv R R' S') ⊗≫
        (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ◁ ((braidNat (assoc R S' R') (𝟙 S)).hom ▷ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')))) ▷ (𝟙 S ⊗ₘ assocInv R R' S') ⊗≫
        (((((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ braid ((R ⊗ S') ⊗ R') S) ◁ (tensorLeftComp S (assoc R S' R') (𝟙 R ⊗ₘ braid S' R')).hom ≫ (braidNat (braid S' R ⊗ₘ 𝟙 R') (𝟙 S)).hom ▷ (𝟙 S ⊗ₘ (assoc R S' R' ≫ (𝟙 R ⊗ₘ braid S' R')))) ▷ (𝟙 S ⊗ₘ assocInv R R' S')) ⊗≫
        (braid ((S' ⊗ R) ⊗ R') S ◁ (tensorLeftComp S (braid S' R ⊗ₘ 𝟙 R') (assoc R S' R' ≫ (𝟙 R ⊗ₘ braid S' R'))).hom) ▷ (𝟙 S ⊗ₘ assocInv R R' S') ⊗≫
        (braid ((S' ⊗ R) ⊗ R') S ◁ (tlWhisk S (hexR S' R R')).inv) ▷ (𝟙 S ⊗ₘ assocInv R R' S') ⊗≫
        braid ((S' ⊗ R) ⊗ R') S ◁ (tensorLeftComp S (hexRSrc S' R R') (assocInv R R' S')).hom ⊗≫
        braid ((S' ⊗ R) ⊗ R') S ◁ (tlWhisk S (cyclicShiftMirrorSlideWLetter R R' S')).hom ⊗≫
        𝟙 (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ (assoc S' R R' ≫ braid S' (R ⊗ R')))) := by bicategory
    _ = 𝟙 (((hexRTgt S' R R' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) ≫ braid ((R ⊗ R') ⊗ S') S) ⊗≫
        (hexRTgt S' R R' ⊗ₘ 𝟙 S) ◁ (braidNat (assocInv R R' S') (𝟙 S)).hom ⊗≫
        ((tensorRightComp (braid S' R ⊗ₘ 𝟙 R') (assoc R S' R' ≫ (𝟙 R ⊗ₘ braid S' R')) S).inv ▷ braid (R ⊗ (R' ⊗ S')) S) ▷ (𝟙 S ⊗ₘ assocInv R R' S') ⊗≫
        (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ◁ ((tensorRightComp (assoc R S' R') (𝟙 R ⊗ₘ braid S' R') S).inv ▷ braid (R ⊗ (R' ⊗ S')) S)) ▷ (𝟙 S ⊗ₘ assocInv R R' S') ⊗≫
        (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ◁ ((assoc R S' R' ⊗ₘ 𝟙 S) ◁ (braidNat (𝟙 R ⊗ₘ braid S' R') (𝟙 S)).hom)) ▷ (𝟙 S ⊗ₘ assocInv R R' S') ⊗≫
        (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ◁ ((braidNat (assoc R S' R') (𝟙 S)).hom ▷ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')))) ▷ (𝟙 S ⊗ₘ assocInv R R' S') ⊗≫
        (((braidNat (braid S' R ⊗ₘ 𝟙 R') (𝟙 S)).hom ▷ ((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R'))) ≫ (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R'))) ◁ (tensorLeftComp S (assoc R S' R') (𝟙 R ⊗ₘ braid S' R')).hom) ▷ (𝟙 S ⊗ₘ assocInv R R' S')) ⊗≫
        (braid ((S' ⊗ R) ⊗ R') S ◁ (tensorLeftComp S (braid S' R ⊗ₘ 𝟙 R') (assoc R S' R' ≫ (𝟙 R ⊗ₘ braid S' R'))).hom) ▷ (𝟙 S ⊗ₘ assocInv R R' S') ⊗≫
        (braid ((S' ⊗ R) ⊗ R') S ◁ (tlWhisk S (hexR S' R R')).inv) ▷ (𝟙 S ⊗ₘ assocInv R R' S') ⊗≫
        braid ((S' ⊗ R) ⊗ R') S ◁ (tensorLeftComp S (hexRSrc S' R R') (assocInv R R' S')).hom ⊗≫
        braid ((S' ⊗ R) ⊗ R') S ◁ (tlWhisk S (cyclicShiftMirrorSlideWLetter R R' S')).hom ⊗≫
        𝟙 (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ (assoc S' R R' ≫ braid S' (R ⊗ R')))) := by
          rw [whisker_exchange (braidNat (braid S' R ⊗ₘ 𝟙 R') (𝟙 S)).hom (tensorLeftComp S (assoc R S' R') (𝟙 R ⊗ₘ braid S' R')).hom]
    _ = _ := by bicategory

end BraidedMonoidalBicategory
end Cattrace
