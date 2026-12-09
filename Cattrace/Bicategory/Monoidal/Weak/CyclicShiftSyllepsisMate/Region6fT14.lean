import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT11
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3PBpCore

/-!
# Region 6f, Θ-half, Stage 2, the R side — slide_V's tail split off

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; CS's DESIGN57.md §7.5.D''Θ, pair 6; the twin of CS's Region6f3d₁,
transcribed letter for letter: `hexS R S' R'` ↦ `hexR R' S' S`, `a_{R,S',R'}, a_{R',R,S'}` ↦ `a•_{R',S',S}, a•_{S',S,R'}`, `S ⊗ −`/`− ⊗ S` ↦ `R ⊗ −`/`− ⊗ R`,
`μ_Z` ↦ `μ_V = cyclicShiftThetaSlideVLetter R' S S'`). In `cyclicShiftSlideVHexRest` (Region6fT11) the cells acting on the letters right of the braid — the two
fusions to `hexRTgt R' S' S ⊗ R`, `(trWhisk (hexR R' S' S) R)⁻¹`, the fusion with the two `a• ⊗ R` and `trWhisk μ_V R` — are interleaved with the slides of
`R ⊗ (b_{R',S'} ⊗ S)` and of `R ⊗ a•_{R',S',S}` across `R`, which act on the letters left of them. Two interchanges separate them: `cyclicShiftSlideVMid`
(the letter slides) followed by `cyclicShiftSlideVTail` (pair 6's cut against `blockBraidHalfLToWordL R' R S' S`'s `tensorRightIso₃₃ (hexR R' S' S) R`).

* `cyclicShiftSlideVTail`, `cyclicShiftSlideVMid`, `slideVHexRest_eq_tail` (two pinned `whisker_exchange`s) — PROVED.

Mirror (BB): the same at the mirrored letters.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- slide_V's tail: the fusions of `hexRTgt R' S' S ⊗ R`'s three letters, `(trWhisk (hexR R' S' S) R)⁻¹`, the fusion with the two `a• ⊗ R`, `trWhisk μ_V R`
— from `(a•_{R',S',S} ⊗ R) ⊙ (hexRTgt R' S' S ⊗ R)[three letters] ⊙ (a•_{S',S,R'} ⊗ R)` to `b_{R',V} ⊗ R` (the three cells of pair 6's cut, GBΘ; the twin of
`cyclicShiftSlideZTail`). -/
def cyclicShiftSlideVTail (R R' S S' : B) :
    (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≅ (braid R' (S' ⊗ S) ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' S' S ⊗ₘ 𝟙 R) (whiskerRightIso (tensorRightComp₃ (braid R' S' ⊗ₘ 𝟙 S) (assoc S' R' S) (𝟙 S' ⊗ₘ braid R' S) R) (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv R' S' S ⊗ₘ 𝟙 R) (whiskerRightIso (trWhisk (hexR R' S' S) R).symm (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    (tensorRightComp₃ (assocInv R' S' S) (hexRSrc R' S' S) (assocInv S' S R') R ≪≫ trWhisk (cyclicShiftThetaSlideVLetter R' S S') R) ≪⊗≫
    Iso.refl _

/-- slide_V's hex form after the preparation and before the tail: the slides of `R ⊗ a•_{S',S,R'}`, of the three letters of `R ⊗ hexRTgt R' S' S` (with their
unfusions), of `R ⊗ (b_{R',S'} ⊗ S)` and of `R ⊗ a•_{R',S',S}` across `R`. -/
def cyclicShiftSlideVMid (R R' S S' : B) :
    ((𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ hexRTgt R' S' S) ≫ (𝟙 R ⊗ₘ assocInv S' S R')) ≫ braid R ((S' ⊗ S) ⊗ R') ≅ braid R (R' ⊗ (S' ⊗ S)) ≫ ((assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ assocInv R' S' S) (whiskerLeftIso (𝟙 R ⊗ₘ hexRTgt R' S' S) (braidNat (𝟙 R) (assocInv S' S R'))) ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ assocInv R' S' S) (whiskerRightIso (whiskerRightIso (tensorLeftComp R (braid R' S' ⊗ₘ 𝟙 S) (assoc S' R' S ≫ (𝟙 S' ⊗ₘ braid R' S))).symm (braid R (S' ⊗ (S ⊗ R')))) (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ assocInv R' S' S) (whiskerRightIso (whiskerLeftIso (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (tensorLeftComp R (assoc S' R' S) (𝟙 S' ⊗ₘ braid R' S)).symm (braid R (S' ⊗ (S ⊗ R'))))) (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ assocInv R' S' S) (whiskerRightIso (whiskerLeftIso (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) (whiskerLeftIso (𝟙 R ⊗ₘ assoc S' R' S) (braidNat (𝟙 R) (𝟙 S' ⊗ₘ braid R' S)))) (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ assocInv R' S' S) (whiskerRightIso (whiskerLeftIso (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (braidNat (𝟙 R) (assoc S' R' S)) ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R))) (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ assocInv R' S' S) (whiskerRightIso (whiskerRightIso (braidNat (𝟙 R) (braid R' S' ⊗ₘ 𝟙 S)) ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R))) (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (braidNat (𝟙 R) (assocInv R' S' S)) ((((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- The rest of slide_V's hex form is the letter slides followed by the tail: the slide of `S ⊗ a_{R,S',R'}` passes the fusion to `hexSTgt ⊗ S`,
`(trWhisk (hexR R' S' S) R)⁻¹` and the fusion `(hexRSrc ⊗ R) ⊙ (a• ⊗ R)`; then the slides of `R ⊗ (b_{R',S'} ⊗ S)` and `R ⊗ a•_{R',S',S}` pass the first fusion. -/
theorem slideVHexRest_eq_tail (R R' S S' : B) :
    cyclicShiftSlideVHexRest R R' S S' = cyclicShiftSlideVMid R R' S S' ≪⊗≫ whiskerLeftIso (braid R (R' ⊗ (S' ⊗ S))) (cyclicShiftSlideVTail R R' S S') := by
  ext
  simp only [cyclicShiftSlideVHexRest, cyclicShiftSlideVMid, cyclicShiftSlideVTail, tensorRightComp₃, squarePaste_hom, bicategoricalIsoComp,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 (((𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ hexRTgt R' S' S) ≫ (𝟙 R ⊗ₘ assocInv S' S R')) ≫ braid R ((S' ⊗ S) ⊗ R')) ⊗≫
        (𝟙 R ⊗ₘ assocInv R' S' S) ◁ ((𝟙 R ⊗ₘ hexRTgt R' S' S) ◁ (braidNat (𝟙 R) (assocInv S' S R')).hom) ⊗≫
        (𝟙 R ⊗ₘ assocInv R' S' S) ◁ (((tensorLeftComp R (braid R' S' ⊗ₘ 𝟙 S) (assoc S' R' S ≫ (𝟙 S' ⊗ₘ braid R' S))).inv ▷ braid R (S' ⊗ (S ⊗ R'))) ▷ (assocInv S' S R' ⊗ₘ 𝟙 R)) ⊗≫
        (𝟙 R ⊗ₘ assocInv R' S' S) ◁ (((𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ◁ ((tensorLeftComp R (assoc S' R' S) (𝟙 S' ⊗ₘ braid R' S)).inv ▷ braid R (S' ⊗ (S ⊗ R')))) ▷ (assocInv S' S R' ⊗ₘ 𝟙 R)) ⊗≫
        (𝟙 R ⊗ₘ assocInv R' S' S) ◁ (((𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ◁ ((𝟙 R ⊗ₘ assoc S' R' S) ◁ (braidNat (𝟙 R) (𝟙 S' ⊗ₘ braid R' S)).hom)) ▷ (assocInv S' S R' ⊗ₘ 𝟙 R)) ⊗≫
        (𝟙 R ⊗ₘ assocInv R' S' S) ◁ (((𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ◁ ((braidNat (𝟙 R) (assoc S' R' S)).hom ▷ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R))) ▷ (assocInv S' S R' ⊗ₘ 𝟙 R)) ⊗≫
        (𝟙 R ⊗ₘ assocInv R' S' S) ◁ (((𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ◁ (braid R ((S' ⊗ R') ⊗ S) ◁ (tensorRightComp (assoc S' R' S) (𝟙 S' ⊗ₘ braid R' S) R).hom)) ▷ (assocInv S' S R' ⊗ₘ 𝟙 R)) ⊗≫
        (𝟙 R ⊗ₘ assocInv R' S' S) ◁ (((braidNat (𝟙 R) (braid R' S' ⊗ₘ 𝟙 S)).hom ▷ ((assoc S' R' S ≫ (𝟙 S' ⊗ₘ braid R' S)) ⊗ₘ 𝟙 R)) ▷ (assocInv S' S R' ⊗ₘ 𝟙 R)) ⊗≫
        (((𝟙 R ⊗ₘ assocInv R' S' S) ≫ braid R ((R' ⊗ S') ⊗ S)) ◁ ((tensorRightComp (braid R' S' ⊗ₘ 𝟙 S) (assoc S' R' S ≫ (𝟙 S' ⊗ₘ braid R' S)) R).hom ▷ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ (trWhisk (hexR R' S' S) R).inv ▷ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ (tensorRightComp (hexRSrc R' S' S) (assocInv S' S R') R).hom) ≫ (braidNat (𝟙 R) (assocInv R' S' S)).hom ▷ ((hexRSrc R' S' S ≫ assocInv S' S R') ⊗ₘ 𝟙 R)) ⊗≫
        braid R (R' ⊗ (S' ⊗ S)) ◁ (tensorRightComp (assocInv R' S' S) (hexRSrc R' S' S ≫ assocInv S' S R') R).hom ⊗≫
        braid R (R' ⊗ (S' ⊗ S)) ◁ (trWhisk (cyclicShiftThetaSlideVLetter R' S S') R).hom ⊗≫
        𝟙 (braid R (R' ⊗ (S' ⊗ S)) ≫ (braid R' (S' ⊗ S) ⊗ₘ 𝟙 R)) := by bicategory
    _ = 𝟙 (((𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ hexRTgt R' S' S) ≫ (𝟙 R ⊗ₘ assocInv S' S R')) ≫ braid R ((S' ⊗ S) ⊗ R')) ⊗≫
        (𝟙 R ⊗ₘ assocInv R' S' S) ◁ ((𝟙 R ⊗ₘ hexRTgt R' S' S) ◁ (braidNat (𝟙 R) (assocInv S' S R')).hom) ⊗≫
        (𝟙 R ⊗ₘ assocInv R' S' S) ◁ (((tensorLeftComp R (braid R' S' ⊗ₘ 𝟙 S) (assoc S' R' S ≫ (𝟙 S' ⊗ₘ braid R' S))).inv ▷ braid R (S' ⊗ (S ⊗ R'))) ▷ (assocInv S' S R' ⊗ₘ 𝟙 R)) ⊗≫
        (𝟙 R ⊗ₘ assocInv R' S' S) ◁ (((𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ◁ ((tensorLeftComp R (assoc S' R' S) (𝟙 S' ⊗ₘ braid R' S)).inv ▷ braid R (S' ⊗ (S ⊗ R')))) ▷ (assocInv S' S R' ⊗ₘ 𝟙 R)) ⊗≫
        (𝟙 R ⊗ₘ assocInv R' S' S) ◁ (((𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ◁ ((𝟙 R ⊗ₘ assoc S' R' S) ◁ (braidNat (𝟙 R) (𝟙 S' ⊗ₘ braid R' S)).hom)) ▷ (assocInv S' S R' ⊗ₘ 𝟙 R)) ⊗≫
        (𝟙 R ⊗ₘ assocInv R' S' S) ◁ (((𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ◁ ((braidNat (𝟙 R) (assoc S' R' S)).hom ▷ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R))) ▷ (assocInv S' S R' ⊗ₘ 𝟙 R)) ⊗≫
        (𝟙 R ⊗ₘ assocInv R' S' S) ◁ (((𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ◁ (braid R ((S' ⊗ R') ⊗ S) ◁ (tensorRightComp (assoc S' R' S) (𝟙 S' ⊗ₘ braid R' S) R).hom)) ▷ (assocInv S' S R' ⊗ₘ 𝟙 R)) ⊗≫
        (𝟙 R ⊗ₘ assocInv R' S' S) ◁ (((braidNat (𝟙 R) (braid R' S' ⊗ₘ 𝟙 S)).hom ▷ ((assoc S' R' S ≫ (𝟙 S' ⊗ₘ braid R' S)) ⊗ₘ 𝟙 R)) ▷ (assocInv S' S R' ⊗ₘ 𝟙 R)) ⊗≫
        ((braidNat (𝟙 R) (assocInv R' S' S)).hom ▷ ((((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ ((assoc S' R' S ≫ (𝟙 S' ⊗ₘ braid R' S)) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≫ (braid R (R' ⊗ (S' ⊗ S)) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) ◁ ((tensorRightComp (braid R' S' ⊗ₘ 𝟙 S) (assoc S' R' S ≫ (𝟙 S' ⊗ₘ braid R' S)) R).hom ▷ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ (trWhisk (hexR R' S' S) R).inv ▷ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ (tensorRightComp (hexRSrc R' S' S) (assocInv S' S R') R).hom)) ⊗≫
        braid R (R' ⊗ (S' ⊗ S)) ◁ (tensorRightComp (assocInv R' S' S) (hexRSrc R' S' S ≫ assocInv S' S R') R).hom ⊗≫
        braid R (R' ⊗ (S' ⊗ S)) ◁ (trWhisk (cyclicShiftThetaSlideVLetter R' S S') R).hom ⊗≫
        𝟙 (braid R (R' ⊗ (S' ⊗ S)) ≫ (braid R' (S' ⊗ S) ⊗ₘ 𝟙 R)) := by
          rw [whisker_exchange (braidNat (𝟙 R) (assocInv R' S' S)).hom ((tensorRightComp (braid R' S' ⊗ₘ 𝟙 S) (assoc S' R' S ≫ (𝟙 S' ⊗ₘ braid R' S)) R).hom ▷ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ (trWhisk (hexR R' S' S) R).inv ▷ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ (tensorRightComp (hexRSrc R' S' S) (assocInv S' S R') R).hom)]
    _ = 𝟙 (((𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ hexRTgt R' S' S) ≫ (𝟙 R ⊗ₘ assocInv S' S R')) ≫ braid R ((S' ⊗ S) ⊗ R')) ⊗≫
        (𝟙 R ⊗ₘ assocInv R' S' S) ◁ ((𝟙 R ⊗ₘ hexRTgt R' S' S) ◁ (braidNat (𝟙 R) (assocInv S' S R')).hom) ⊗≫
        (𝟙 R ⊗ₘ assocInv R' S' S) ◁ (((tensorLeftComp R (braid R' S' ⊗ₘ 𝟙 S) (assoc S' R' S ≫ (𝟙 S' ⊗ₘ braid R' S))).inv ▷ braid R (S' ⊗ (S ⊗ R'))) ▷ (assocInv S' S R' ⊗ₘ 𝟙 R)) ⊗≫
        (𝟙 R ⊗ₘ assocInv R' S' S) ◁ (((𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ◁ ((tensorLeftComp R (assoc S' R' S) (𝟙 S' ⊗ₘ braid R' S)).inv ▷ braid R (S' ⊗ (S ⊗ R')))) ▷ (assocInv S' S R' ⊗ₘ 𝟙 R)) ⊗≫
        (𝟙 R ⊗ₘ assocInv R' S' S) ◁ (((𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ◁ ((𝟙 R ⊗ₘ assoc S' R' S) ◁ (braidNat (𝟙 R) (𝟙 S' ⊗ₘ braid R' S)).hom)) ▷ (assocInv S' S R' ⊗ₘ 𝟙 R)) ⊗≫
        (𝟙 R ⊗ₘ assocInv R' S' S) ◁ (((𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ◁ ((braidNat (𝟙 R) (assoc S' R' S)).hom ▷ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R))) ▷ (assocInv S' S R' ⊗ₘ 𝟙 R)) ⊗≫
        (((𝟙 R ⊗ₘ assocInv R' S' S) ≫ ((𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ braid R ((S' ⊗ R') ⊗ S))) ◁ ((tensorRightComp (assoc S' R' S) (𝟙 S' ⊗ₘ braid R' S) R).hom ▷ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≫ ((𝟙 R ⊗ₘ assocInv R' S' S) ◁ (braidNat (𝟙 R) (braid R' S' ⊗ₘ 𝟙 S)).hom ⊗≫ (braidNat (𝟙 R) (assocInv R' S' S)).hom ▷ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ▷ (((assoc S' R' S ≫ (𝟙 S' ⊗ₘ braid R' S)) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ⊗≫
        (braid R (R' ⊗ (S' ⊗ S)) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) ◁ ((tensorRightComp (braid R' S' ⊗ₘ 𝟙 S) (assoc S' R' S ≫ (𝟙 S' ⊗ₘ braid R' S)) R).hom ▷ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ (trWhisk (hexR R' S' S) R).inv ▷ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ (tensorRightComp (hexRSrc R' S' S) (assocInv S' S R') R).hom) ⊗≫
        braid R (R' ⊗ (S' ⊗ S)) ◁ (tensorRightComp (assocInv R' S' S) (hexRSrc R' S' S ≫ assocInv S' S R') R).hom ⊗≫
        braid R (R' ⊗ (S' ⊗ S)) ◁ (trWhisk (cyclicShiftThetaSlideVLetter R' S S') R).hom ⊗≫
        𝟙 (braid R (R' ⊗ (S' ⊗ S)) ≫ (braid R' (S' ⊗ S) ⊗ₘ 𝟙 R)) := by bicategory
    _ = 𝟙 (((𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ hexRTgt R' S' S) ≫ (𝟙 R ⊗ₘ assocInv S' S R')) ≫ braid R ((S' ⊗ S) ⊗ R')) ⊗≫
        (𝟙 R ⊗ₘ assocInv R' S' S) ◁ ((𝟙 R ⊗ₘ hexRTgt R' S' S) ◁ (braidNat (𝟙 R) (assocInv S' S R')).hom) ⊗≫
        (𝟙 R ⊗ₘ assocInv R' S' S) ◁ (((tensorLeftComp R (braid R' S' ⊗ₘ 𝟙 S) (assoc S' R' S ≫ (𝟙 S' ⊗ₘ braid R' S))).inv ▷ braid R (S' ⊗ (S ⊗ R'))) ▷ (assocInv S' S R' ⊗ₘ 𝟙 R)) ⊗≫
        (𝟙 R ⊗ₘ assocInv R' S' S) ◁ (((𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ◁ ((tensorLeftComp R (assoc S' R' S) (𝟙 S' ⊗ₘ braid R' S)).inv ▷ braid R (S' ⊗ (S ⊗ R')))) ▷ (assocInv S' S R' ⊗ₘ 𝟙 R)) ⊗≫
        (𝟙 R ⊗ₘ assocInv R' S' S) ◁ (((𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ◁ ((𝟙 R ⊗ₘ assoc S' R' S) ◁ (braidNat (𝟙 R) (𝟙 S' ⊗ₘ braid R' S)).hom)) ▷ (assocInv S' S R' ⊗ₘ 𝟙 R)) ⊗≫
        (𝟙 R ⊗ₘ assocInv R' S' S) ◁ (((𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ◁ ((braidNat (𝟙 R) (assoc S' R' S)).hom ▷ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R))) ▷ (assocInv S' S R' ⊗ₘ 𝟙 R)) ⊗≫
        (((𝟙 R ⊗ₘ assocInv R' S' S) ◁ (braidNat (𝟙 R) (braid R' S' ⊗ₘ 𝟙 S)).hom ⊗≫ (braidNat (𝟙 R) (assocInv R' S' S)).hom ▷ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ▷ (((assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≫ ((braid R (R' ⊗ (S' ⊗ S)) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ◁ ((tensorRightComp (assoc S' R' S) (𝟙 S' ⊗ₘ braid R' S) R).hom ▷ (assocInv S' S R' ⊗ₘ 𝟙 R))) ⊗≫
        (braid R (R' ⊗ (S' ⊗ S)) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) ◁ ((tensorRightComp (braid R' S' ⊗ₘ 𝟙 S) (assoc S' R' S ≫ (𝟙 S' ⊗ₘ braid R' S)) R).hom ▷ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ (trWhisk (hexR R' S' S) R).inv ▷ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ (tensorRightComp (hexRSrc R' S' S) (assocInv S' S R') R).hom) ⊗≫
        braid R (R' ⊗ (S' ⊗ S)) ◁ (tensorRightComp (assocInv R' S' S) (hexRSrc R' S' S ≫ assocInv S' S R') R).hom ⊗≫
        braid R (R' ⊗ (S' ⊗ S)) ◁ (trWhisk (cyclicShiftThetaSlideVLetter R' S S') R).hom ⊗≫
        𝟙 (braid R (R' ⊗ (S' ⊗ S)) ≫ (braid R' (S' ⊗ S) ⊗ₘ 𝟙 R)) := by
          rw [whisker_exchange ((𝟙 R ⊗ₘ assocInv R' S' S) ◁ (braidNat (𝟙 R) (braid R' S' ⊗ₘ 𝟙 S)).hom ⊗≫ (braidNat (𝟙 R) (assocInv R' S' S)).hom ▷ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ((tensorRightComp (assoc S' R' S) (𝟙 S' ⊗ₘ braid R' S) R).hom ▷ (assocInv S' S R' ⊗ₘ 𝟙 R))]
    _ = _ := by bicategory


end BraidedMonoidalBicategory
end Cattrace
