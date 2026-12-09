import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f3c
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f3PBpCore

/-!
# Region 6f₃d₁ of the MIRROR mate identity: the Mᵐ-half, Stage 2, P2.5aᵐ — slide_Zᵐ's tail split off; `cyclicShiftMirrorPBrickPSlide` is the tail between the frames

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3d1` (md5 0cc3b1b6; generator `gen_region6f3d1_mirror.py`). In `cyclicShiftMirrorSlideZHexRest`
the cells acting on the letters right of the braid — the two fusions to `S ⊗ hexRTgt R' S' R`, `(tlWhisk S (hexR R' S' R))⁻¹`, the fusion with the two `S ⊗ a•`
and `tlWhisk S μ_Zᵐ` — are interleaved with the slides of `(b_{R',S'} ⊗ R) ⊗ S` and of `a•_{R',S',R} ⊗ S` across `S`, which act on the letters left of them.
Two interchanges separate them: `cyclicShiftMirrorSlideZMid` (the letter slides) followed by `cyclicShiftMirrorSlideZTail` (BB's cells (2)–(4) of
`cyclicShiftMirrorPBrickPSlide`, verbatim). `pBrickPSlideMirror_eq_tail` identifies the slide side of PB'ᵐ as the tail between the frames `S ⊗ a_{R',S',R}`,
`S ⊗ a_{S',R,R'}` followed by `strandBlockHalfToWord`'s `tensorLeftIso₃₃ S (hexR R' S' R)`.

* `cyclicShiftMirrorSlideZMid`, `cyclicShiftMirrorSlideZTail`, `slideZHexRestMirror_eq_tail` (two pinned `whisker_exchange`s);
* `pBrickPSlideMirror_eq_tail` (coherence) — PROVED.

Dictionary of this module: the slide atoms of Region6e6zᵐ and the PB'ᵐ letters (`x ⊗ₘ 𝟙 S ↦ 𝟙 S ⊗ₘ xᵐ`, `𝟙 S ⊗ₘ y ↦ yᵐ ⊗ₘ 𝟙 S`, `trWhisk e S ↦ tlWhisk S eᵐ`,
`tensorRightComp₃ … S ↦ tensorLeftComp₃ S …`, `tensorRightIso₃₃ (hexS R S' R') S ↦ tensorLeftIso₃₃ S (hexR R' S' R)`); the two pinned interchanges transcribe.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- slide_Zᵐ's tail: the fusions of `S ⊗ hexRTgt R' S' R`'s three letters, `(tlWhisk S (hexR R' S' R))⁻¹`, the fusion with the two `S ⊗ a•`, `tlWhisk S μ_Zᵐ`
— from `(S ⊗ a•_{R',S',R}) ⊙ (S ⊗ hexRTgt R' S' R)[three letters] ⊙ (S ⊗ a•_{S',R,R'})` to `S ⊗ b_{R',Zᵐ}` (BB's cells (2)–(4) of `cyclicShiftMirrorPBrickPSlide`). -/
def cyclicShiftMirrorSlideZTail (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv R' S' R) ≫ ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≅ (𝟙 S ⊗ₘ braid R' (S' ⊗ R)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (𝟙 S ⊗ₘ assocInv R' S' R) (whiskerRightIso (tensorLeftComp₃ S (braid R' S' ⊗ₘ 𝟙 R) (assoc S' R' R) (𝟙 S' ⊗ₘ braid R' R)) (𝟙 S ⊗ₘ assocInv S' R R')) ≪⊗≫
    whiskerLeftIso (𝟙 S ⊗ₘ assocInv R' S' R) (whiskerRightIso (tlWhisk S (hexR R' S' R)).symm (𝟙 S ⊗ₘ assocInv S' R R')) ≪⊗≫
    (tensorLeftComp₃ S (assocInv R' S' R) (hexRSrc R' S' R) (assocInv S' R R') ≪≫ tlWhisk S (cyclicShiftMirrorSlideZLetter R R' S')) ≪⊗≫
    Iso.refl _

/-- slide_Zᵐ's hex form after the preparation and before the tail: the slides of `a•_{S',R,R'} ⊗ S`, of the three letters of `hexRTgt R' S' R ⊗ S` (with their
unfusions), of `(b_{R',S'} ⊗ R) ⊗ S` and of `a•_{R',S',R} ⊗ S` across `S`. -/
def cyclicShiftMirrorSlideZMid (R R' S S' : B) :
    ((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ (hexRTgt R' S' R ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S)) ≫ braid ((S' ⊗ R) ⊗ R') S ≅ braid (R' ⊗ (S' ⊗ R)) S ≫ ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) ≫ (𝟙 S ⊗ₘ assocInv S' R R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' S' R ⊗ₘ 𝟙 S) (whiskerLeftIso (hexRTgt R' S' R ⊗ₘ 𝟙 S) (braidNat (assocInv S' R R') (𝟙 S))) ≪⊗≫
    whiskerLeftIso (assocInv R' S' R ⊗ₘ 𝟙 S) (whiskerRightIso (whiskerRightIso (tensorRightComp (braid R' S' ⊗ₘ 𝟙 R) (assoc S' R' R ≫ (𝟙 S' ⊗ₘ braid R' R)) S).symm (braid (S' ⊗ (R ⊗ R')) S)) (𝟙 S ⊗ₘ assocInv S' R R')) ≪⊗≫
    whiskerLeftIso (assocInv R' S' R ⊗ₘ 𝟙 S) (whiskerRightIso (whiskerLeftIso ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) (whiskerRightIso (tensorRightComp (assoc S' R' R) (𝟙 S' ⊗ₘ braid R' R) S).symm (braid (S' ⊗ (R ⊗ R')) S))) (𝟙 S ⊗ₘ assocInv S' R R')) ≪⊗≫
    whiskerLeftIso (assocInv R' S' R ⊗ₘ 𝟙 S) (whiskerRightIso (whiskerLeftIso ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) (whiskerLeftIso (assoc S' R' R ⊗ₘ 𝟙 S) (braidNat (𝟙 S' ⊗ₘ braid R' R) (𝟙 S)))) (𝟙 S ⊗ₘ assocInv S' R R')) ≪⊗≫
    whiskerLeftIso (assocInv R' S' R ⊗ₘ 𝟙 S) (whiskerRightIso (whiskerLeftIso ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) (whiskerRightIso (braidNat (assoc S' R' R) (𝟙 S)) (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))) (𝟙 S ⊗ₘ assocInv S' R R')) ≪⊗≫
    whiskerLeftIso (assocInv R' S' R ⊗ₘ 𝟙 S) (whiskerRightIso (whiskerRightIso (braidNat (braid R' S' ⊗ₘ 𝟙 R) (𝟙 S)) ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))) (𝟙 S ⊗ₘ assocInv S' R R')) ≪⊗≫
    whiskerRightIso (braidNat (assocInv R' S' R) (𝟙 S)) (((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) ≫ (𝟙 S ⊗ₘ assocInv S' R R')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- The rest of slide_Zᵐ's hex form is the letter slides followed by the tail: the slide of `a•_{R',S',R} ⊗ S` passes the fusion to `S ⊗ hexRTgt`,
`(tlWhisk S (hexR R' S' R))⁻¹` and the fusion `(S ⊗ hexRSrc) ⊙ (S ⊗ a•)`; then the slides of `(b_{R',S'} ⊗ R) ⊗ S` and `a•_{R',S',R} ⊗ S` pass the first fusion
(two pinned interchanges, the mirror of CS's). -/
theorem slideZHexRestMirror_eq_tail (R R' S S' : B) :
    cyclicShiftMirrorSlideZHexRest R R' S S' = cyclicShiftMirrorSlideZMid R R' S S' ≪⊗≫ whiskerLeftIso (braid (R' ⊗ (S' ⊗ R)) S) (cyclicShiftMirrorSlideZTail R R' S S') := by
  ext
  simp only [cyclicShiftMirrorSlideZHexRest, cyclicShiftMirrorSlideZMid, cyclicShiftMirrorSlideZTail, tensorLeftComp₃, squarePaste_hom, bicategoricalIsoComp,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 (((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ (hexRTgt R' S' R ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S)) ≫ braid ((S' ⊗ R) ⊗ R') S) ⊗≫
        (assocInv R' S' R ⊗ₘ 𝟙 S) ◁ ((hexRTgt R' S' R ⊗ₘ 𝟙 S) ◁ (braidNat (assocInv S' R R') (𝟙 S)).hom) ⊗≫
        (assocInv R' S' R ⊗ₘ 𝟙 S) ◁ (((tensorRightComp (braid R' S' ⊗ₘ 𝟙 R) (assoc S' R' R ≫ (𝟙 S' ⊗ₘ braid R' R)) S).inv ▷ braid (S' ⊗ (R ⊗ R')) S) ▷ (𝟙 S ⊗ₘ assocInv S' R R')) ⊗≫
        (assocInv R' S' R ⊗ₘ 𝟙 S) ◁ ((((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ◁ ((tensorRightComp (assoc S' R' R) (𝟙 S' ⊗ₘ braid R' R) S).inv ▷ braid (S' ⊗ (R ⊗ R')) S)) ▷ (𝟙 S ⊗ₘ assocInv S' R R')) ⊗≫
        (assocInv R' S' R ⊗ₘ 𝟙 S) ◁ ((((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ◁ ((assoc S' R' R ⊗ₘ 𝟙 S) ◁ (braidNat (𝟙 S' ⊗ₘ braid R' R) (𝟙 S)).hom)) ▷ (𝟙 S ⊗ₘ assocInv S' R R')) ⊗≫
        (assocInv R' S' R ⊗ₘ 𝟙 S) ◁ ((((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ◁ ((braidNat (assoc S' R' R) (𝟙 S)).hom ▷ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))) ▷ (𝟙 S ⊗ₘ assocInv S' R R')) ⊗≫
        (assocInv R' S' R ⊗ₘ 𝟙 S) ◁ ((((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ◁ (braid ((S' ⊗ R') ⊗ R) S ◁ (tensorLeftComp S (assoc S' R' R) (𝟙 S' ⊗ₘ braid R' R)).hom)) ▷ (𝟙 S ⊗ₘ assocInv S' R R')) ⊗≫
        (assocInv R' S' R ⊗ₘ 𝟙 S) ◁ (((braidNat (braid R' S' ⊗ₘ 𝟙 R) (𝟙 S)).hom ▷ (𝟙 S ⊗ₘ (assoc S' R' R ≫ (𝟙 S' ⊗ₘ braid R' R)))) ▷ (𝟙 S ⊗ₘ assocInv S' R R')) ⊗≫
        (((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ braid ((R' ⊗ S') ⊗ R) S) ◁ ((tensorLeftComp S (braid R' S' ⊗ₘ 𝟙 R) (assoc S' R' R ≫ (𝟙 S' ⊗ₘ braid R' R))).hom ▷ (𝟙 S ⊗ₘ assocInv S' R R') ≫ (tlWhisk S (hexR R' S' R)).inv ▷ (𝟙 S ⊗ₘ assocInv S' R R') ≫ (tensorLeftComp S (hexRSrc R' S' R) (assocInv S' R R')).hom) ≫ (braidNat (assocInv R' S' R) (𝟙 S)).hom ▷ (𝟙 S ⊗ₘ (hexRSrc R' S' R ≫ assocInv S' R R'))) ⊗≫
        braid (R' ⊗ (S' ⊗ R)) S ◁ (tensorLeftComp S (assocInv R' S' R) (hexRSrc R' S' R ≫ assocInv S' R R')).hom ⊗≫
        braid (R' ⊗ (S' ⊗ R)) S ◁ (tlWhisk S (cyclicShiftMirrorSlideZLetter R R' S')).hom ⊗≫
        𝟙 (braid (R' ⊗ (S' ⊗ R)) S ≫ (𝟙 S ⊗ₘ braid R' (S' ⊗ R))) := by bicategory
    _ = 𝟙 (((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ (hexRTgt R' S' R ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S)) ≫ braid ((S' ⊗ R) ⊗ R') S) ⊗≫
        (assocInv R' S' R ⊗ₘ 𝟙 S) ◁ ((hexRTgt R' S' R ⊗ₘ 𝟙 S) ◁ (braidNat (assocInv S' R R') (𝟙 S)).hom) ⊗≫
        (assocInv R' S' R ⊗ₘ 𝟙 S) ◁ (((tensorRightComp (braid R' S' ⊗ₘ 𝟙 R) (assoc S' R' R ≫ (𝟙 S' ⊗ₘ braid R' R)) S).inv ▷ braid (S' ⊗ (R ⊗ R')) S) ▷ (𝟙 S ⊗ₘ assocInv S' R R')) ⊗≫
        (assocInv R' S' R ⊗ₘ 𝟙 S) ◁ ((((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ◁ ((tensorRightComp (assoc S' R' R) (𝟙 S' ⊗ₘ braid R' R) S).inv ▷ braid (S' ⊗ (R ⊗ R')) S)) ▷ (𝟙 S ⊗ₘ assocInv S' R R')) ⊗≫
        (assocInv R' S' R ⊗ₘ 𝟙 S) ◁ ((((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ◁ ((assoc S' R' R ⊗ₘ 𝟙 S) ◁ (braidNat (𝟙 S' ⊗ₘ braid R' R) (𝟙 S)).hom)) ▷ (𝟙 S ⊗ₘ assocInv S' R R')) ⊗≫
        (assocInv R' S' R ⊗ₘ 𝟙 S) ◁ ((((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ◁ ((braidNat (assoc S' R' R) (𝟙 S)).hom ▷ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))) ▷ (𝟙 S ⊗ₘ assocInv S' R R')) ⊗≫
        (assocInv R' S' R ⊗ₘ 𝟙 S) ◁ ((((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ◁ (braid ((S' ⊗ R') ⊗ R) S ◁ (tensorLeftComp S (assoc S' R' R) (𝟙 S' ⊗ₘ braid R' R)).hom)) ▷ (𝟙 S ⊗ₘ assocInv S' R R')) ⊗≫
        (assocInv R' S' R ⊗ₘ 𝟙 S) ◁ (((braidNat (braid R' S' ⊗ₘ 𝟙 R) (𝟙 S)).hom ▷ (𝟙 S ⊗ₘ (assoc S' R' R ≫ (𝟙 S' ⊗ₘ braid R' R)))) ▷ (𝟙 S ⊗ₘ assocInv S' R R')) ⊗≫
        ((braidNat (assocInv R' S' R) (𝟙 S)).hom ▷ (((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ (assoc S' R' R ≫ (𝟙 S' ⊗ₘ braid R' R)))) ≫ (𝟙 S ⊗ₘ assocInv S' R R')) ≫ (braid (R' ⊗ (S' ⊗ R)) S ≫ (𝟙 S ⊗ₘ assocInv R' S' R)) ◁ ((tensorLeftComp S (braid R' S' ⊗ₘ 𝟙 R) (assoc S' R' R ≫ (𝟙 S' ⊗ₘ braid R' R))).hom ▷ (𝟙 S ⊗ₘ assocInv S' R R') ≫ (tlWhisk S (hexR R' S' R)).inv ▷ (𝟙 S ⊗ₘ assocInv S' R R') ≫ (tensorLeftComp S (hexRSrc R' S' R) (assocInv S' R R')).hom)) ⊗≫
        braid (R' ⊗ (S' ⊗ R)) S ◁ (tensorLeftComp S (assocInv R' S' R) (hexRSrc R' S' R ≫ assocInv S' R R')).hom ⊗≫
        braid (R' ⊗ (S' ⊗ R)) S ◁ (tlWhisk S (cyclicShiftMirrorSlideZLetter R R' S')).hom ⊗≫
        𝟙 (braid (R' ⊗ (S' ⊗ R)) S ≫ (𝟙 S ⊗ₘ braid R' (S' ⊗ R))) := by
          rw [whisker_exchange (braidNat (assocInv R' S' R) (𝟙 S)).hom ((tensorLeftComp S (braid R' S' ⊗ₘ 𝟙 R) (assoc S' R' R ≫ (𝟙 S' ⊗ₘ braid R' R))).hom ▷ (𝟙 S ⊗ₘ assocInv S' R R') ≫ (tlWhisk S (hexR R' S' R)).inv ▷ (𝟙 S ⊗ₘ assocInv S' R R') ≫ (tensorLeftComp S (hexRSrc R' S' R) (assocInv S' R R')).hom)]
    _ = 𝟙 (((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ (hexRTgt R' S' R ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S)) ≫ braid ((S' ⊗ R) ⊗ R') S) ⊗≫
        (assocInv R' S' R ⊗ₘ 𝟙 S) ◁ ((hexRTgt R' S' R ⊗ₘ 𝟙 S) ◁ (braidNat (assocInv S' R R') (𝟙 S)).hom) ⊗≫
        (assocInv R' S' R ⊗ₘ 𝟙 S) ◁ (((tensorRightComp (braid R' S' ⊗ₘ 𝟙 R) (assoc S' R' R ≫ (𝟙 S' ⊗ₘ braid R' R)) S).inv ▷ braid (S' ⊗ (R ⊗ R')) S) ▷ (𝟙 S ⊗ₘ assocInv S' R R')) ⊗≫
        (assocInv R' S' R ⊗ₘ 𝟙 S) ◁ ((((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ◁ ((tensorRightComp (assoc S' R' R) (𝟙 S' ⊗ₘ braid R' R) S).inv ▷ braid (S' ⊗ (R ⊗ R')) S)) ▷ (𝟙 S ⊗ₘ assocInv S' R R')) ⊗≫
        (assocInv R' S' R ⊗ₘ 𝟙 S) ◁ ((((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ◁ ((assoc S' R' R ⊗ₘ 𝟙 S) ◁ (braidNat (𝟙 S' ⊗ₘ braid R' R) (𝟙 S)).hom)) ▷ (𝟙 S ⊗ₘ assocInv S' R R')) ⊗≫
        (assocInv R' S' R ⊗ₘ 𝟙 S) ◁ ((((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ◁ ((braidNat (assoc S' R' R) (𝟙 S)).hom ▷ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))) ▷ (𝟙 S ⊗ₘ assocInv S' R R')) ⊗≫
        (((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ (((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ braid ((S' ⊗ R') ⊗ R) S)) ◁ ((tensorLeftComp S (assoc S' R' R) (𝟙 S' ⊗ₘ braid R' R)).hom ▷ (𝟙 S ⊗ₘ assocInv S' R R')) ≫ ((assocInv R' S' R ⊗ₘ 𝟙 S) ◁ (braidNat (braid R' S' ⊗ₘ 𝟙 R) (𝟙 S)).hom ⊗≫ (braidNat (assocInv R' S' R) (𝟙 S)).hom ▷ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R))) ▷ ((𝟙 S ⊗ₘ (assoc S' R' R ≫ (𝟙 S' ⊗ₘ braid R' R))) ≫ (𝟙 S ⊗ₘ assocInv S' R R'))) ⊗≫
        (braid (R' ⊗ (S' ⊗ R)) S ≫ (𝟙 S ⊗ₘ assocInv R' S' R)) ◁ ((tensorLeftComp S (braid R' S' ⊗ₘ 𝟙 R) (assoc S' R' R ≫ (𝟙 S' ⊗ₘ braid R' R))).hom ▷ (𝟙 S ⊗ₘ assocInv S' R R') ≫ (tlWhisk S (hexR R' S' R)).inv ▷ (𝟙 S ⊗ₘ assocInv S' R R') ≫ (tensorLeftComp S (hexRSrc R' S' R) (assocInv S' R R')).hom) ⊗≫
        braid (R' ⊗ (S' ⊗ R)) S ◁ (tensorLeftComp S (assocInv R' S' R) (hexRSrc R' S' R ≫ assocInv S' R R')).hom ⊗≫
        braid (R' ⊗ (S' ⊗ R)) S ◁ (tlWhisk S (cyclicShiftMirrorSlideZLetter R R' S')).hom ⊗≫
        𝟙 (braid (R' ⊗ (S' ⊗ R)) S ≫ (𝟙 S ⊗ₘ braid R' (S' ⊗ R))) := by bicategory
    _ = 𝟙 (((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ (hexRTgt R' S' R ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S)) ≫ braid ((S' ⊗ R) ⊗ R') S) ⊗≫
        (assocInv R' S' R ⊗ₘ 𝟙 S) ◁ ((hexRTgt R' S' R ⊗ₘ 𝟙 S) ◁ (braidNat (assocInv S' R R') (𝟙 S)).hom) ⊗≫
        (assocInv R' S' R ⊗ₘ 𝟙 S) ◁ (((tensorRightComp (braid R' S' ⊗ₘ 𝟙 R) (assoc S' R' R ≫ (𝟙 S' ⊗ₘ braid R' R)) S).inv ▷ braid (S' ⊗ (R ⊗ R')) S) ▷ (𝟙 S ⊗ₘ assocInv S' R R')) ⊗≫
        (assocInv R' S' R ⊗ₘ 𝟙 S) ◁ ((((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ◁ ((tensorRightComp (assoc S' R' R) (𝟙 S' ⊗ₘ braid R' R) S).inv ▷ braid (S' ⊗ (R ⊗ R')) S)) ▷ (𝟙 S ⊗ₘ assocInv S' R R')) ⊗≫
        (assocInv R' S' R ⊗ₘ 𝟙 S) ◁ ((((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ◁ ((assoc S' R' R ⊗ₘ 𝟙 S) ◁ (braidNat (𝟙 S' ⊗ₘ braid R' R) (𝟙 S)).hom)) ▷ (𝟙 S ⊗ₘ assocInv S' R R')) ⊗≫
        (assocInv R' S' R ⊗ₘ 𝟙 S) ◁ ((((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ◁ ((braidNat (assoc S' R' R) (𝟙 S)).hom ▷ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))) ▷ (𝟙 S ⊗ₘ assocInv S' R R')) ⊗≫
        (((assocInv R' S' R ⊗ₘ 𝟙 S) ◁ (braidNat (braid R' S' ⊗ₘ 𝟙 R) (𝟙 S)).hom ⊗≫ (braidNat (assocInv R' S' R) (𝟙 S)).hom ▷ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R))) ▷ (((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) ≫ (𝟙 S ⊗ₘ assocInv S' R R')) ≫ ((braid (R' ⊗ (S' ⊗ R)) S ≫ (𝟙 S ⊗ₘ assocInv R' S' R)) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R))) ◁ ((tensorLeftComp S (assoc S' R' R) (𝟙 S' ⊗ₘ braid R' R)).hom ▷ (𝟙 S ⊗ₘ assocInv S' R R'))) ⊗≫
        (braid (R' ⊗ (S' ⊗ R)) S ≫ (𝟙 S ⊗ₘ assocInv R' S' R)) ◁ ((tensorLeftComp S (braid R' S' ⊗ₘ 𝟙 R) (assoc S' R' R ≫ (𝟙 S' ⊗ₘ braid R' R))).hom ▷ (𝟙 S ⊗ₘ assocInv S' R R') ≫ (tlWhisk S (hexR R' S' R)).inv ▷ (𝟙 S ⊗ₘ assocInv S' R R') ≫ (tensorLeftComp S (hexRSrc R' S' R) (assocInv S' R R')).hom) ⊗≫
        braid (R' ⊗ (S' ⊗ R)) S ◁ (tensorLeftComp S (assocInv R' S' R) (hexRSrc R' S' R ≫ assocInv S' R R')).hom ⊗≫
        braid (R' ⊗ (S' ⊗ R)) S ◁ (tlWhisk S (cyclicShiftMirrorSlideZLetter R R' S')).hom ⊗≫
        𝟙 (braid (R' ⊗ (S' ⊗ R)) S ≫ (𝟙 S ⊗ₘ braid R' (S' ⊗ R))) := by
          rw [whisker_exchange ((assocInv R' S' R ⊗ₘ 𝟙 S) ◁ (braidNat (braid R' S' ⊗ₘ 𝟙 R) (𝟙 S)).hom ⊗≫ (braidNat (assocInv R' S' R) (𝟙 S)).hom ▷ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R))) ((tensorLeftComp S (assoc S' R' R) (𝟙 S' ⊗ₘ braid R' R)).hom ▷ (𝟙 S ⊗ₘ assocInv S' R R'))]
    _ = _ := by bicategory

set_option maxHeartbeats 1000000 in
/-- BB's slide side of PB'ᵐ is slide_Zᵐ's tail between the frames `S ⊗ a_{R',S',R}`, `S ⊗ a_{S',R,R'}`, then `strandBlockHalfToWord`'s
`tensorLeftIso₃₃ S (hexR R' S' R)` (coherence). -/
theorem pBrickPSlideMirror_eq_tail (R R' S S' : B) :
    cyclicShiftMirrorPBrickPSlide R R' S S' =
      Iso.refl _ ≪⊗≫ whiskerLeftIso (𝟙 S ⊗ₘ assoc R' S' R) (whiskerRightIso (cyclicShiftMirrorSlideZTail R R' S S') (𝟙 S ⊗ₘ assoc S' R R')) ≪⊗≫
        tensorLeftIso₃₃ S (hexR R' S' R) ≪⊗≫ Iso.refl _ := by
  ext
  simp only [cyclicShiftMirrorPBrickPSlide, cyclicShiftMirrorSlideZTail, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
