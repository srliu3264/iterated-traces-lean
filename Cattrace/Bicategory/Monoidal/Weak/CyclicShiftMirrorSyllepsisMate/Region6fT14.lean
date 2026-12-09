import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT11

/-!
# Region 6f of the MIRROR mate identity, Θᵐ-half, Stage 2, the R side — slide_Vᵐ's tail split off

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CR's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT14` (md5 325e00e7; generator `gen_region6fT14_mirror.py`; the Θᵐ twin of BB's Region6f3d₁ᵐ). In
`cyclicShiftMirrorSlideVHexRest` (Region6fT11ᵐ) the cells acting on the letters right of the braid — the two fusions to `R ⊗ hexSTgt S S' R'`, `(tlWhisk R (hexS S S' R'))⁻¹`,
the fusion with the two `R ⊗ a` and `tlWhisk R μ_Vᵐ` — are interleaved with the slides of `(S ⊗ b_{S',R'}) ⊗ R` and of `a_{S,S',R'} ⊗ R` across `R`, which act on the
letters left of them. Two interchanges separate them: `cyclicShiftMirrorSlideVMid` (the letter slides) followed by `cyclicShiftMirrorSlideVTail` (pair 6's cut against
`blockBraidHalfRToWordR S S' R R'`'s `tensorLeftIso₃₃ R (hexS S S' R')`).

* `cyclicShiftMirrorSlideVTail`, `cyclicShiftMirrorSlideVMid`, `slideVHexRestMirror_eq_tail` (two pinned `whisker_exchange`s) — PROVED.

Dictionary of this module: the two-way slot swap of Region6fT11ᵐ (post-slide letters `x ⊗ R ↦ R ⊗ xᵐ`, `trWhisk x R ↦ tlWhisk R xᵐ`, `tensorRightComp₃ … R ↦ tensorLeftComp₃ R …`)
and the V-side letters.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- slide_Vᵐ's tail: the fusions of `R ⊗ hexSTgt S S' R'`'s three letters, `(tlWhisk R (hexS S S' R'))⁻¹`, the fusion with the two `R ⊗ a`, `tlWhisk R μ_Vᵐ`
— from `(R ⊗ a_{S,S',R'}) ⊙ (R ⊗ hexSTgt S S' R')[three letters] ⊙ (R ⊗ a_{R',S,S'})` to `R ⊗ b_{Vᵐ,R'}` (the three cells of pair 6's cut, GBΘᵐ; the Θᵐ twin of
`cyclicShiftMirrorSlideZTail`; the mirror of CR's `cyclicShiftSlideVTail`). -/
def cyclicShiftMirrorSlideVTail (R R' S S' : B) :
    (𝟙 R ⊗ₘ assoc S S' R') ≫ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≅ (𝟙 R ⊗ₘ braid (S ⊗ S') R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ assoc S S' R') (whiskerRightIso (tensorLeftComp₃ R (𝟙 S ⊗ₘ braid S' R') (assocInv S R' S') (braid S R' ⊗ₘ 𝟙 S')) (𝟙 R ⊗ₘ assoc R' S S')) ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ assoc S S' R') (whiskerRightIso (tlWhisk R (hexS S S' R')).symm (𝟙 R ⊗ₘ assoc R' S S')) ≪⊗≫
    (tensorLeftComp₃ R (assoc S S' R') (hexSSrc S S' R') (assoc R' S S') ≪≫ tlWhisk R (cyclicShiftMirrorThetaSlideVLetter R' S S')) ≪⊗≫
    Iso.refl _

/-- slide_Vᵐ's hex form after the preparation and before the tail: the slides of `a_{R',S,S'} ⊗ R`, of the three letters of `hexSTgt S S' R' ⊗ R` (with their
unfusions), of `(S ⊗ b_{S',R'}) ⊗ R` and of `a_{S,S',R'} ⊗ R` across `R`. -/
def cyclicShiftMirrorSlideVMid (R R' S S' : B) :
    ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ (hexSTgt S S' R' ⊗ₘ 𝟙 R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) ≫ braid (R' ⊗ (S ⊗ S')) R ≅ braid ((S ⊗ S') ⊗ R') R ≫ ((𝟙 R ⊗ₘ assoc S S' R') ≫ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S S' R' ⊗ₘ 𝟙 R) (whiskerLeftIso (hexSTgt S S' R' ⊗ₘ 𝟙 R) (braidNat (assoc R' S S') (𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc S S' R' ⊗ₘ 𝟙 R) (whiskerRightIso (whiskerRightIso (tensorRightComp (𝟙 S ⊗ₘ braid S' R') (assocInv S R' S' ≫ (braid S R' ⊗ₘ 𝟙 S')) R).symm (braid ((R' ⊗ S) ⊗ S') R)) (𝟙 R ⊗ₘ assoc R' S S')) ≪⊗≫
    whiskerLeftIso (assoc S S' R' ⊗ₘ 𝟙 R) (whiskerRightIso (whiskerLeftIso ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) (whiskerRightIso (tensorRightComp (assocInv S R' S') (braid S R' ⊗ₘ 𝟙 S') R).symm (braid ((R' ⊗ S) ⊗ S') R))) (𝟙 R ⊗ₘ assoc R' S S')) ≪⊗≫
    whiskerLeftIso (assoc S S' R' ⊗ₘ 𝟙 R) (whiskerRightIso (whiskerLeftIso ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) (whiskerLeftIso (assocInv S R' S' ⊗ₘ 𝟙 R) (braidNat (braid S R' ⊗ₘ 𝟙 S') (𝟙 R)))) (𝟙 R ⊗ₘ assoc R' S S')) ≪⊗≫
    whiskerLeftIso (assoc S S' R' ⊗ₘ 𝟙 R) (whiskerRightIso (whiskerLeftIso ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) (whiskerRightIso (braidNat (assocInv S R' S') (𝟙 R)) (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')))) (𝟙 R ⊗ₘ assoc R' S S')) ≪⊗≫
    whiskerLeftIso (assoc S S' R' ⊗ₘ 𝟙 R) (whiskerRightIso (whiskerRightIso (braidNat (𝟙 S ⊗ₘ braid S' R') (𝟙 R)) ((𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')))) (𝟙 R ⊗ₘ assoc R' S S')) ≪⊗≫
    whiskerRightIso (braidNat (assoc S S' R') (𝟙 R)) (((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- `cyclicShiftMirrorSlideVHexRest` is the letter slides followed by the tail (two pinned `whisker_exchange`s; coherence). -/
theorem slideVHexRestMirror_eq_tail (R R' S S' : B) :
    cyclicShiftMirrorSlideVHexRest R R' S S' = cyclicShiftMirrorSlideVMid R R' S S' ≪⊗≫ whiskerLeftIso (braid ((S ⊗ S') ⊗ R') R) (cyclicShiftMirrorSlideVTail R R' S S') := by
  ext
  simp only [cyclicShiftMirrorSlideVHexRest, cyclicShiftMirrorSlideVMid, cyclicShiftMirrorSlideVTail, tensorLeftComp₃, squarePaste_hom, bicategoricalIsoComp,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 (((assoc S S' R' ⊗ₘ 𝟙 R) ≫ (hexSTgt S S' R' ⊗ₘ 𝟙 R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) ≫ braid (R' ⊗ (S ⊗ S')) R) ⊗≫
        (assoc S S' R' ⊗ₘ 𝟙 R) ◁ ((hexSTgt S S' R' ⊗ₘ 𝟙 R) ◁ (braidNat (assoc R' S S') (𝟙 R)).hom) ⊗≫
        (assoc S S' R' ⊗ₘ 𝟙 R) ◁ (((tensorRightComp (𝟙 S ⊗ₘ braid S' R') (assocInv S R' S' ≫ (braid S R' ⊗ₘ 𝟙 S')) R).inv ▷ braid ((R' ⊗ S) ⊗ S') R) ▷ (𝟙 R ⊗ₘ assoc R' S S')) ⊗≫
        (assoc S S' R' ⊗ₘ 𝟙 R) ◁ ((((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ◁ ((tensorRightComp (assocInv S R' S') (braid S R' ⊗ₘ 𝟙 S') R).inv ▷ braid ((R' ⊗ S) ⊗ S') R)) ▷ (𝟙 R ⊗ₘ assoc R' S S')) ⊗≫
        (assoc S S' R' ⊗ₘ 𝟙 R) ◁ ((((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ◁ ((assocInv S R' S' ⊗ₘ 𝟙 R) ◁ (braidNat (braid S R' ⊗ₘ 𝟙 S') (𝟙 R)).hom)) ▷ (𝟙 R ⊗ₘ assoc R' S S')) ⊗≫
        (assoc S S' R' ⊗ₘ 𝟙 R) ◁ ((((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ◁ ((braidNat (assocInv S R' S') (𝟙 R)).hom ▷ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')))) ▷ (𝟙 R ⊗ₘ assoc R' S S')) ⊗≫
        (assoc S S' R' ⊗ₘ 𝟙 R) ◁ ((((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ◁ (braid (S ⊗ (R' ⊗ S')) R ◁ (tensorLeftComp R (assocInv S R' S') (braid S R' ⊗ₘ 𝟙 S')).hom)) ▷ (𝟙 R ⊗ₘ assoc R' S S')) ⊗≫
        (assoc S S' R' ⊗ₘ 𝟙 R) ◁ (((braidNat (𝟙 S ⊗ₘ braid S' R') (𝟙 R)).hom ▷ (𝟙 R ⊗ₘ (assocInv S R' S' ≫ (braid S R' ⊗ₘ 𝟙 S')))) ▷ (𝟙 R ⊗ₘ assoc R' S S')) ⊗≫
        (((assoc S S' R' ⊗ₘ 𝟙 R) ≫ braid (S ⊗ (S' ⊗ R')) R) ◁ ((tensorLeftComp R (𝟙 S ⊗ₘ braid S' R') (assocInv S R' S' ≫ (braid S R' ⊗ₘ 𝟙 S'))).hom ▷ (𝟙 R ⊗ₘ assoc R' S S') ≫ (tlWhisk R (hexS S S' R')).inv ▷ (𝟙 R ⊗ₘ assoc R' S S') ≫ (tensorLeftComp R (hexSSrc S S' R') (assoc R' S S')).hom) ≫ (braidNat (assoc S S' R') (𝟙 R)).hom ▷ (𝟙 R ⊗ₘ (hexSSrc S S' R' ≫ assoc R' S S'))) ⊗≫
        braid ((S ⊗ S') ⊗ R') R ◁ (tensorLeftComp R (assoc S S' R') (hexSSrc S S' R' ≫ assoc R' S S')).hom ⊗≫
        braid ((S ⊗ S') ⊗ R') R ◁ (tlWhisk R (cyclicShiftMirrorThetaSlideVLetter R' S S')).hom ⊗≫
        𝟙 (braid ((S ⊗ S') ⊗ R') R ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R')) := by bicategory
    _ = 𝟙 (((assoc S S' R' ⊗ₘ 𝟙 R) ≫ (hexSTgt S S' R' ⊗ₘ 𝟙 R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) ≫ braid (R' ⊗ (S ⊗ S')) R) ⊗≫
        (assoc S S' R' ⊗ₘ 𝟙 R) ◁ ((hexSTgt S S' R' ⊗ₘ 𝟙 R) ◁ (braidNat (assoc R' S S') (𝟙 R)).hom) ⊗≫
        (assoc S S' R' ⊗ₘ 𝟙 R) ◁ (((tensorRightComp (𝟙 S ⊗ₘ braid S' R') (assocInv S R' S' ≫ (braid S R' ⊗ₘ 𝟙 S')) R).inv ▷ braid ((R' ⊗ S) ⊗ S') R) ▷ (𝟙 R ⊗ₘ assoc R' S S')) ⊗≫
        (assoc S S' R' ⊗ₘ 𝟙 R) ◁ ((((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ◁ ((tensorRightComp (assocInv S R' S') (braid S R' ⊗ₘ 𝟙 S') R).inv ▷ braid ((R' ⊗ S) ⊗ S') R)) ▷ (𝟙 R ⊗ₘ assoc R' S S')) ⊗≫
        (assoc S S' R' ⊗ₘ 𝟙 R) ◁ ((((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ◁ ((assocInv S R' S' ⊗ₘ 𝟙 R) ◁ (braidNat (braid S R' ⊗ₘ 𝟙 S') (𝟙 R)).hom)) ▷ (𝟙 R ⊗ₘ assoc R' S S')) ⊗≫
        (assoc S S' R' ⊗ₘ 𝟙 R) ◁ ((((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ◁ ((braidNat (assocInv S R' S') (𝟙 R)).hom ▷ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')))) ▷ (𝟙 R ⊗ₘ assoc R' S S')) ⊗≫
        (assoc S S' R' ⊗ₘ 𝟙 R) ◁ ((((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ◁ (braid (S ⊗ (R' ⊗ S')) R ◁ (tensorLeftComp R (assocInv S R' S') (braid S R' ⊗ₘ 𝟙 S')).hom)) ▷ (𝟙 R ⊗ₘ assoc R' S S')) ⊗≫
        (assoc S S' R' ⊗ₘ 𝟙 R) ◁ (((braidNat (𝟙 S ⊗ₘ braid S' R') (𝟙 R)).hom ▷ (𝟙 R ⊗ₘ (assocInv S R' S' ≫ (braid S R' ⊗ₘ 𝟙 S')))) ▷ (𝟙 R ⊗ₘ assoc R' S S')) ⊗≫
        ((braidNat (assoc S S' R') (𝟙 R)).hom ▷ (((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ (assocInv S R' S' ≫ (braid S R' ⊗ₘ 𝟙 S')))) ≫ (𝟙 R ⊗ₘ assoc R' S S')) ≫ (braid ((S ⊗ S') ⊗ R') R ≫ (𝟙 R ⊗ₘ assoc S S' R')) ◁ ((tensorLeftComp R (𝟙 S ⊗ₘ braid S' R') (assocInv S R' S' ≫ (braid S R' ⊗ₘ 𝟙 S'))).hom ▷ (𝟙 R ⊗ₘ assoc R' S S') ≫ (tlWhisk R (hexS S S' R')).inv ▷ (𝟙 R ⊗ₘ assoc R' S S') ≫ (tensorLeftComp R (hexSSrc S S' R') (assoc R' S S')).hom)) ⊗≫
        braid ((S ⊗ S') ⊗ R') R ◁ (tensorLeftComp R (assoc S S' R') (hexSSrc S S' R' ≫ assoc R' S S')).hom ⊗≫
        braid ((S ⊗ S') ⊗ R') R ◁ (tlWhisk R (cyclicShiftMirrorThetaSlideVLetter R' S S')).hom ⊗≫
        𝟙 (braid ((S ⊗ S') ⊗ R') R ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R')) := by
          rw [whisker_exchange (braidNat (assoc S S' R') (𝟙 R)).hom ((tensorLeftComp R (𝟙 S ⊗ₘ braid S' R') (assocInv S R' S' ≫ (braid S R' ⊗ₘ 𝟙 S'))).hom ▷ (𝟙 R ⊗ₘ assoc R' S S') ≫ (tlWhisk R (hexS S S' R')).inv ▷ (𝟙 R ⊗ₘ assoc R' S S') ≫ (tensorLeftComp R (hexSSrc S S' R') (assoc R' S S')).hom)]
    _ = 𝟙 (((assoc S S' R' ⊗ₘ 𝟙 R) ≫ (hexSTgt S S' R' ⊗ₘ 𝟙 R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) ≫ braid (R' ⊗ (S ⊗ S')) R) ⊗≫
        (assoc S S' R' ⊗ₘ 𝟙 R) ◁ ((hexSTgt S S' R' ⊗ₘ 𝟙 R) ◁ (braidNat (assoc R' S S') (𝟙 R)).hom) ⊗≫
        (assoc S S' R' ⊗ₘ 𝟙 R) ◁ (((tensorRightComp (𝟙 S ⊗ₘ braid S' R') (assocInv S R' S' ≫ (braid S R' ⊗ₘ 𝟙 S')) R).inv ▷ braid ((R' ⊗ S) ⊗ S') R) ▷ (𝟙 R ⊗ₘ assoc R' S S')) ⊗≫
        (assoc S S' R' ⊗ₘ 𝟙 R) ◁ ((((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ◁ ((tensorRightComp (assocInv S R' S') (braid S R' ⊗ₘ 𝟙 S') R).inv ▷ braid ((R' ⊗ S) ⊗ S') R)) ▷ (𝟙 R ⊗ₘ assoc R' S S')) ⊗≫
        (assoc S S' R' ⊗ₘ 𝟙 R) ◁ ((((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ◁ ((assocInv S R' S' ⊗ₘ 𝟙 R) ◁ (braidNat (braid S R' ⊗ₘ 𝟙 S') (𝟙 R)).hom)) ▷ (𝟙 R ⊗ₘ assoc R' S S')) ⊗≫
        (assoc S S' R' ⊗ₘ 𝟙 R) ◁ ((((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ◁ ((braidNat (assocInv S R' S') (𝟙 R)).hom ▷ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')))) ▷ (𝟙 R ⊗ₘ assoc R' S S')) ⊗≫
        (((assoc S S' R' ⊗ₘ 𝟙 R) ≫ (((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ braid (S ⊗ (R' ⊗ S')) R)) ◁ ((tensorLeftComp R (assocInv S R' S') (braid S R' ⊗ₘ 𝟙 S')).hom ▷ (𝟙 R ⊗ₘ assoc R' S S')) ≫ ((assoc S S' R' ⊗ₘ 𝟙 R) ◁ (braidNat (𝟙 S ⊗ₘ braid S' R') (𝟙 R)).hom ⊗≫ (braidNat (assoc S S' R') (𝟙 R)).hom ▷ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) ▷ ((𝟙 R ⊗ₘ (assocInv S R' S' ≫ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ⊗≫
        (braid ((S ⊗ S') ⊗ R') R ≫ (𝟙 R ⊗ₘ assoc S S' R')) ◁ ((tensorLeftComp R (𝟙 S ⊗ₘ braid S' R') (assocInv S R' S' ≫ (braid S R' ⊗ₘ 𝟙 S'))).hom ▷ (𝟙 R ⊗ₘ assoc R' S S') ≫ (tlWhisk R (hexS S S' R')).inv ▷ (𝟙 R ⊗ₘ assoc R' S S') ≫ (tensorLeftComp R (hexSSrc S S' R') (assoc R' S S')).hom) ⊗≫
        braid ((S ⊗ S') ⊗ R') R ◁ (tensorLeftComp R (assoc S S' R') (hexSSrc S S' R' ≫ assoc R' S S')).hom ⊗≫
        braid ((S ⊗ S') ⊗ R') R ◁ (tlWhisk R (cyclicShiftMirrorThetaSlideVLetter R' S S')).hom ⊗≫
        𝟙 (braid ((S ⊗ S') ⊗ R') R ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R')) := by bicategory
    _ = 𝟙 (((assoc S S' R' ⊗ₘ 𝟙 R) ≫ (hexSTgt S S' R' ⊗ₘ 𝟙 R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) ≫ braid (R' ⊗ (S ⊗ S')) R) ⊗≫
        (assoc S S' R' ⊗ₘ 𝟙 R) ◁ ((hexSTgt S S' R' ⊗ₘ 𝟙 R) ◁ (braidNat (assoc R' S S') (𝟙 R)).hom) ⊗≫
        (assoc S S' R' ⊗ₘ 𝟙 R) ◁ (((tensorRightComp (𝟙 S ⊗ₘ braid S' R') (assocInv S R' S' ≫ (braid S R' ⊗ₘ 𝟙 S')) R).inv ▷ braid ((R' ⊗ S) ⊗ S') R) ▷ (𝟙 R ⊗ₘ assoc R' S S')) ⊗≫
        (assoc S S' R' ⊗ₘ 𝟙 R) ◁ ((((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ◁ ((tensorRightComp (assocInv S R' S') (braid S R' ⊗ₘ 𝟙 S') R).inv ▷ braid ((R' ⊗ S) ⊗ S') R)) ▷ (𝟙 R ⊗ₘ assoc R' S S')) ⊗≫
        (assoc S S' R' ⊗ₘ 𝟙 R) ◁ ((((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ◁ ((assocInv S R' S' ⊗ₘ 𝟙 R) ◁ (braidNat (braid S R' ⊗ₘ 𝟙 S') (𝟙 R)).hom)) ▷ (𝟙 R ⊗ₘ assoc R' S S')) ⊗≫
        (assoc S S' R' ⊗ₘ 𝟙 R) ◁ ((((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ◁ ((braidNat (assocInv S R' S') (𝟙 R)).hom ▷ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')))) ▷ (𝟙 R ⊗ₘ assoc R' S S')) ⊗≫
        (((assoc S S' R' ⊗ₘ 𝟙 R) ◁ (braidNat (𝟙 S ⊗ₘ braid S' R') (𝟙 R)).hom ⊗≫ (braidNat (assoc S S' R') (𝟙 R)).hom ▷ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) ▷ (((𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S')) ≫ ((braid ((S ⊗ S') ⊗ R') R ≫ (𝟙 R ⊗ₘ assoc S S' R')) ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) ◁ ((tensorLeftComp R (assocInv S R' S') (braid S R' ⊗ₘ 𝟙 S')).hom ▷ (𝟙 R ⊗ₘ assoc R' S S'))) ⊗≫
        (braid ((S ⊗ S') ⊗ R') R ≫ (𝟙 R ⊗ₘ assoc S S' R')) ◁ ((tensorLeftComp R (𝟙 S ⊗ₘ braid S' R') (assocInv S R' S' ≫ (braid S R' ⊗ₘ 𝟙 S'))).hom ▷ (𝟙 R ⊗ₘ assoc R' S S') ≫ (tlWhisk R (hexS S S' R')).inv ▷ (𝟙 R ⊗ₘ assoc R' S S') ≫ (tensorLeftComp R (hexSSrc S S' R') (assoc R' S S')).hom) ⊗≫
        braid ((S ⊗ S') ⊗ R') R ◁ (tensorLeftComp R (assoc S S' R') (hexSSrc S S' R' ≫ assoc R' S S')).hom ⊗≫
        braid ((S ⊗ S') ⊗ R') R ◁ (tlWhisk R (cyclicShiftMirrorThetaSlideVLetter R' S S')).hom ⊗≫
        𝟙 (braid ((S ⊗ S') ⊗ R') R ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R')) := by
          rw [whisker_exchange ((assoc S S' R' ⊗ₘ 𝟙 R) ◁ (braidNat (𝟙 S ⊗ₘ braid S' R') (𝟙 R)).hom ⊗≫ (braidNat (assoc S S' R') (𝟙 R)).hom ▷ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) ((tensorLeftComp R (assocInv S R' S') (braid S R' ⊗ₘ 𝟙 S')).hom ▷ (𝟙 R ⊗ₘ assoc R' S S'))]
    _ = _ := by bicategory

end BraidedMonoidalBicategory
end Cattrace
