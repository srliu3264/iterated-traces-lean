import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3c
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3PBpCore

/-!
# Region 6f₃d₁: the M-half, Stage 2, P2.5a — slide_Z's tail split off; CR's `cyclicShiftPBrickPSlide` is the tail between the frames

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-11-18; DESIGN57.md §7.5.D''''). In `cyclicShiftSlideZHexRest` the cells
acting on the letters right of the braid — the two fusions to `hexSTgt R S' R' ⊗ S`, `(trWhisk (hexS R S' R') S)⁻¹`, the fusion with the two `a ⊗ S`
and `trWhisk μ_Z S` — are interleaved with the slides of `S ⊗ (R ⊗ b_{S',R'})` and of `S ⊗ a_{R,S',R'}` across `S`, which act on the letters left of
them. Two interchanges separate them: `cyclicShiftSlideZMid` (the letter slides) followed by `cyclicShiftSlideZTail` (CR's cells (2)–(4) of
`cyclicShiftPBrickPSlide`, verbatim). `pBrickPSlide_eq_tail` identifies CR's slide side of PB' as the tail between the frames `a•_{R,S',R'} ⊗ S`,
`a•_{R',R,S'} ⊗ S` followed by `blockStrandHalfToWord`'s `tensorRightIso₃₃ (hexS R S' R') S`.

* `cyclicShiftSlideZMid`, `cyclicShiftSlideZTail`, `slideZHexRest_eq_tail` (two pinned `whisker_exchange`s);
* `pBrickPSlide_eq_tail` (coherence) — PROVED.

Region6f3d₂ moves the tail cell of `Y_M` past `Φ₂`, the kill's rest, B5's units and `blockStrandHexToHalf` to `blockStrandHalfToWord`, where it
becomes CR's `cyclicShiftPBrickPSlide` whiskered. Mirror (BB) / Θ-half (CR): the same split at the mirrored / Θ letters.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- slide_Z's tail: the fusions of `hexSTgt R S' R' ⊗ S`'s three letters, `(trWhisk (hexS R S' R') S)⁻¹`, the fusion with the two `a ⊗ S`, `trWhisk μ_Z S`
— from `(a_{R,S',R'} ⊗ S) ⊙ (hexSTgt R S' R' ⊗ S)[three letters] ⊙ (a_{R',R,S'} ⊗ S)` to `b_{Z,R'} ⊗ S` (CR's cells (2)–(4) of `cyclicShiftPBrickPSlide`). -/
def cyclicShiftSlideZTail (R R' S S' : B) :
    (assoc R S' R' ⊗ₘ 𝟙 S) ≫ (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≫ (assoc R' R S' ⊗ₘ 𝟙 S) ≅ (braid (R ⊗ S') R' ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' R' ⊗ₘ 𝟙 S) (whiskerRightIso (tensorRightComp₃ (𝟙 R ⊗ₘ braid S' R') (assocInv R R' S') (braid R R' ⊗ₘ 𝟙 S') S) (assoc R' R S' ⊗ₘ 𝟙 S)) ≪⊗≫
    whiskerLeftIso (assoc R S' R' ⊗ₘ 𝟙 S) (whiskerRightIso (trWhisk (hexS R S' R') S).symm (assoc R' R S' ⊗ₘ 𝟙 S)) ≪⊗≫
    (tensorRightComp₃ (assoc R S' R') (hexSSrc R S' R') (assoc R' R S') S ≪≫ trWhisk (cyclicShiftSlideZLetter R R' S') S) ≪⊗≫
    Iso.refl _

/-- slide_Z's hex form after the preparation and before the tail: the slides of `S ⊗ a_{R',R,S'}`, of the three letters of `S ⊗ hexSTgt R S' R'` (with their
unfusions), of `S ⊗ (R ⊗ b_{S',R'})` and of `S ⊗ a_{R,S',R'}` across `S`. -/
def cyclicShiftSlideZMid (R R' S S' : B) :
    ((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ hexSTgt R S' R') ≫ (𝟙 S ⊗ₘ assoc R' R S')) ≫ braid S (R' ⊗ (R ⊗ S')) ≅ braid S ((R ⊗ S') ⊗ R') ≫ ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≫ (assoc R' R S' ⊗ₘ 𝟙 S)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (𝟙 S ⊗ₘ assoc R S' R') (whiskerLeftIso (𝟙 S ⊗ₘ hexSTgt R S' R') (braidNat (𝟙 S) (assoc R' R S'))) ≪⊗≫
    whiskerLeftIso (𝟙 S ⊗ₘ assoc R S' R') (whiskerRightIso (whiskerRightIso (tensorLeftComp S (𝟙 R ⊗ₘ braid S' R') (assocInv R R' S' ≫ (braid R R' ⊗ₘ 𝟙 S'))).symm (braid S ((R' ⊗ R) ⊗ S'))) (assoc R' R S' ⊗ₘ 𝟙 S)) ≪⊗≫
    whiskerLeftIso (𝟙 S ⊗ₘ assoc R S' R') (whiskerRightIso (whiskerLeftIso (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) (whiskerRightIso (tensorLeftComp S (assocInv R R' S') (braid R R' ⊗ₘ 𝟙 S')).symm (braid S ((R' ⊗ R) ⊗ S')))) (assoc R' R S' ⊗ₘ 𝟙 S)) ≪⊗≫
    whiskerLeftIso (𝟙 S ⊗ₘ assoc R S' R') (whiskerRightIso (whiskerLeftIso (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) (whiskerLeftIso (𝟙 S ⊗ₘ assocInv R R' S') (braidNat (𝟙 S) (braid R R' ⊗ₘ 𝟙 S')))) (assoc R' R S' ⊗ₘ 𝟙 S)) ≪⊗≫
    whiskerLeftIso (𝟙 S ⊗ₘ assoc R S' R') (whiskerRightIso (whiskerLeftIso (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) (whiskerRightIso (braidNat (𝟙 S) (assocInv R R' S')) ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))) (assoc R' R S' ⊗ₘ 𝟙 S)) ≪⊗≫
    whiskerLeftIso (𝟙 S ⊗ₘ assoc R S' R') (whiskerRightIso (whiskerRightIso (braidNat (𝟙 S) (𝟙 R ⊗ₘ braid S' R')) ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))) (assoc R' R S' ⊗ₘ 𝟙 S)) ≪⊗≫
    whiskerRightIso (braidNat (𝟙 S) (assoc R S' R')) ((((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≫ (assoc R' R S' ⊗ₘ 𝟙 S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- The rest of slide_Z's hex form is the letter slides followed by the tail: the slide of `S ⊗ a_{R,S',R'}` passes the fusion to `hexSTgt ⊗ S`,
`(trWhisk (hexS R S' R') S)⁻¹` and the fusion `(hexSSrc ⊗ S) ⊙ (a ⊗ S)`; then the slides of `S ⊗ (R ⊗ b_{S',R'})` and `S ⊗ a_{R,S',R'}` pass the first fusion. -/
theorem slideZHexRest_eq_tail (R R' S S' : B) :
    cyclicShiftSlideZHexRest R R' S S' = cyclicShiftSlideZMid R R' S S' ≪⊗≫ whiskerLeftIso (braid S ((R ⊗ S') ⊗ R')) (cyclicShiftSlideZTail R R' S S') := by
  ext
  simp only [cyclicShiftSlideZHexRest, cyclicShiftSlideZMid, cyclicShiftSlideZTail, tensorRightComp₃, squarePaste_hom, bicategoricalIsoComp,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 (((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ hexSTgt R S' R') ≫ (𝟙 S ⊗ₘ assoc R' R S')) ≫ braid S (R' ⊗ (R ⊗ S'))) ⊗≫
        (𝟙 S ⊗ₘ assoc R S' R') ◁ ((𝟙 S ⊗ₘ hexSTgt R S' R') ◁ (braidNat (𝟙 S) (assoc R' R S')).hom) ⊗≫
        (𝟙 S ⊗ₘ assoc R S' R') ◁ (((tensorLeftComp S (𝟙 R ⊗ₘ braid S' R') (assocInv R R' S' ≫ (braid R R' ⊗ₘ 𝟙 S'))).inv ▷ braid S ((R' ⊗ R) ⊗ S')) ▷ (assoc R' R S' ⊗ₘ 𝟙 S)) ⊗≫
        (𝟙 S ⊗ₘ assoc R S' R') ◁ (((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ◁ ((tensorLeftComp S (assocInv R R' S') (braid R R' ⊗ₘ 𝟙 S')).inv ▷ braid S ((R' ⊗ R) ⊗ S'))) ▷ (assoc R' R S' ⊗ₘ 𝟙 S)) ⊗≫
        (𝟙 S ⊗ₘ assoc R S' R') ◁ (((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ◁ ((𝟙 S ⊗ₘ assocInv R R' S') ◁ (braidNat (𝟙 S) (braid R R' ⊗ₘ 𝟙 S')).hom)) ▷ (assoc R' R S' ⊗ₘ 𝟙 S)) ⊗≫
        (𝟙 S ⊗ₘ assoc R S' R') ◁ (((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ◁ ((braidNat (𝟙 S) (assocInv R R' S')).hom ▷ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))) ▷ (assoc R' R S' ⊗ₘ 𝟙 S)) ⊗≫
        (𝟙 S ⊗ₘ assoc R S' R') ◁ (((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ◁ (braid S (R ⊗ (R' ⊗ S')) ◁ (tensorRightComp (assocInv R R' S') (braid R R' ⊗ₘ 𝟙 S') S).hom)) ▷ (assoc R' R S' ⊗ₘ 𝟙 S)) ⊗≫
        (𝟙 S ⊗ₘ assoc R S' R') ◁ (((braidNat (𝟙 S) (𝟙 R ⊗ₘ braid S' R')).hom ▷ ((assocInv R R' S' ≫ (braid R R' ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 S)) ▷ (assoc R' R S' ⊗ₘ 𝟙 S)) ⊗≫
        (((𝟙 S ⊗ₘ assoc R S' R') ≫ braid S (R ⊗ (S' ⊗ R'))) ◁ ((tensorRightComp (𝟙 R ⊗ₘ braid S' R') (assocInv R R' S' ≫ (braid R R' ⊗ₘ 𝟙 S')) S).hom ▷ (assoc R' R S' ⊗ₘ 𝟙 S) ≫ (trWhisk (hexS R S' R') S).inv ▷ (assoc R' R S' ⊗ₘ 𝟙 S) ≫ (tensorRightComp (hexSSrc R S' R') (assoc R' R S') S).hom) ≫ (braidNat (𝟙 S) (assoc R S' R')).hom ▷ ((hexSSrc R S' R' ≫ assoc R' R S') ⊗ₘ 𝟙 S)) ⊗≫
        braid S ((R ⊗ S') ⊗ R') ◁ (tensorRightComp (assoc R S' R') (hexSSrc R S' R' ≫ assoc R' R S') S).hom ⊗≫
        braid S ((R ⊗ S') ⊗ R') ◁ (trWhisk (cyclicShiftSlideZLetter R R' S') S).hom ⊗≫
        𝟙 (braid S ((R ⊗ S') ⊗ R') ≫ (braid (R ⊗ S') R' ⊗ₘ 𝟙 S)) := by bicategory
    _ = 𝟙 (((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ hexSTgt R S' R') ≫ (𝟙 S ⊗ₘ assoc R' R S')) ≫ braid S (R' ⊗ (R ⊗ S'))) ⊗≫
        (𝟙 S ⊗ₘ assoc R S' R') ◁ ((𝟙 S ⊗ₘ hexSTgt R S' R') ◁ (braidNat (𝟙 S) (assoc R' R S')).hom) ⊗≫
        (𝟙 S ⊗ₘ assoc R S' R') ◁ (((tensorLeftComp S (𝟙 R ⊗ₘ braid S' R') (assocInv R R' S' ≫ (braid R R' ⊗ₘ 𝟙 S'))).inv ▷ braid S ((R' ⊗ R) ⊗ S')) ▷ (assoc R' R S' ⊗ₘ 𝟙 S)) ⊗≫
        (𝟙 S ⊗ₘ assoc R S' R') ◁ (((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ◁ ((tensorLeftComp S (assocInv R R' S') (braid R R' ⊗ₘ 𝟙 S')).inv ▷ braid S ((R' ⊗ R) ⊗ S'))) ▷ (assoc R' R S' ⊗ₘ 𝟙 S)) ⊗≫
        (𝟙 S ⊗ₘ assoc R S' R') ◁ (((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ◁ ((𝟙 S ⊗ₘ assocInv R R' S') ◁ (braidNat (𝟙 S) (braid R R' ⊗ₘ 𝟙 S')).hom)) ▷ (assoc R' R S' ⊗ₘ 𝟙 S)) ⊗≫
        (𝟙 S ⊗ₘ assoc R S' R') ◁ (((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ◁ ((braidNat (𝟙 S) (assocInv R R' S')).hom ▷ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))) ▷ (assoc R' R S' ⊗ₘ 𝟙 S)) ⊗≫
        (𝟙 S ⊗ₘ assoc R S' R') ◁ (((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ◁ (braid S (R ⊗ (R' ⊗ S')) ◁ (tensorRightComp (assocInv R R' S') (braid R R' ⊗ₘ 𝟙 S') S).hom)) ▷ (assoc R' R S' ⊗ₘ 𝟙 S)) ⊗≫
        (𝟙 S ⊗ₘ assoc R S' R') ◁ (((braidNat (𝟙 S) (𝟙 R ⊗ₘ braid S' R')).hom ▷ ((assocInv R R' S' ≫ (braid R R' ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 S)) ▷ (assoc R' R S' ⊗ₘ 𝟙 S)) ⊗≫
        ((braidNat (𝟙 S) (assoc R S' R')).hom ▷ ((((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ ((assocInv R R' S' ≫ (braid R R' ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 S)) ≫ (assoc R' R S' ⊗ₘ 𝟙 S)) ≫ (braid S ((R ⊗ S') ⊗ R') ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ◁ ((tensorRightComp (𝟙 R ⊗ₘ braid S' R') (assocInv R R' S' ≫ (braid R R' ⊗ₘ 𝟙 S')) S).hom ▷ (assoc R' R S' ⊗ₘ 𝟙 S) ≫ (trWhisk (hexS R S' R') S).inv ▷ (assoc R' R S' ⊗ₘ 𝟙 S) ≫ (tensorRightComp (hexSSrc R S' R') (assoc R' R S') S).hom)) ⊗≫
        braid S ((R ⊗ S') ⊗ R') ◁ (tensorRightComp (assoc R S' R') (hexSSrc R S' R' ≫ assoc R' R S') S).hom ⊗≫
        braid S ((R ⊗ S') ⊗ R') ◁ (trWhisk (cyclicShiftSlideZLetter R R' S') S).hom ⊗≫
        𝟙 (braid S ((R ⊗ S') ⊗ R') ≫ (braid (R ⊗ S') R' ⊗ₘ 𝟙 S)) := by
          rw [whisker_exchange (braidNat (𝟙 S) (assoc R S' R')).hom ((tensorRightComp (𝟙 R ⊗ₘ braid S' R') (assocInv R R' S' ≫ (braid R R' ⊗ₘ 𝟙 S')) S).hom ▷ (assoc R' R S' ⊗ₘ 𝟙 S) ≫ (trWhisk (hexS R S' R') S).inv ▷ (assoc R' R S' ⊗ₘ 𝟙 S) ≫ (tensorRightComp (hexSSrc R S' R') (assoc R' R S') S).hom)]
    _ = 𝟙 (((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ hexSTgt R S' R') ≫ (𝟙 S ⊗ₘ assoc R' R S')) ≫ braid S (R' ⊗ (R ⊗ S'))) ⊗≫
        (𝟙 S ⊗ₘ assoc R S' R') ◁ ((𝟙 S ⊗ₘ hexSTgt R S' R') ◁ (braidNat (𝟙 S) (assoc R' R S')).hom) ⊗≫
        (𝟙 S ⊗ₘ assoc R S' R') ◁ (((tensorLeftComp S (𝟙 R ⊗ₘ braid S' R') (assocInv R R' S' ≫ (braid R R' ⊗ₘ 𝟙 S'))).inv ▷ braid S ((R' ⊗ R) ⊗ S')) ▷ (assoc R' R S' ⊗ₘ 𝟙 S)) ⊗≫
        (𝟙 S ⊗ₘ assoc R S' R') ◁ (((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ◁ ((tensorLeftComp S (assocInv R R' S') (braid R R' ⊗ₘ 𝟙 S')).inv ▷ braid S ((R' ⊗ R) ⊗ S'))) ▷ (assoc R' R S' ⊗ₘ 𝟙 S)) ⊗≫
        (𝟙 S ⊗ₘ assoc R S' R') ◁ (((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ◁ ((𝟙 S ⊗ₘ assocInv R R' S') ◁ (braidNat (𝟙 S) (braid R R' ⊗ₘ 𝟙 S')).hom)) ▷ (assoc R' R S' ⊗ₘ 𝟙 S)) ⊗≫
        (𝟙 S ⊗ₘ assoc R S' R') ◁ (((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ◁ ((braidNat (𝟙 S) (assocInv R R' S')).hom ▷ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))) ▷ (assoc R' R S' ⊗ₘ 𝟙 S)) ⊗≫
        (((𝟙 S ⊗ₘ assoc R S' R') ≫ ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ braid S (R ⊗ (R' ⊗ S')))) ◁ ((tensorRightComp (assocInv R R' S') (braid R R' ⊗ₘ 𝟙 S') S).hom ▷ (assoc R' R S' ⊗ₘ 𝟙 S)) ≫ ((𝟙 S ⊗ₘ assoc R S' R') ◁ (braidNat (𝟙 S) (𝟙 R ⊗ₘ braid S' R')).hom ⊗≫ (braidNat (𝟙 S) (assoc R S' R')).hom ▷ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S)) ▷ (((assocInv R R' S' ≫ (braid R R' ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 S) ≫ (assoc R' R S' ⊗ₘ 𝟙 S))) ⊗≫
        (braid S ((R ⊗ S') ⊗ R') ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ◁ ((tensorRightComp (𝟙 R ⊗ₘ braid S' R') (assocInv R R' S' ≫ (braid R R' ⊗ₘ 𝟙 S')) S).hom ▷ (assoc R' R S' ⊗ₘ 𝟙 S) ≫ (trWhisk (hexS R S' R') S).inv ▷ (assoc R' R S' ⊗ₘ 𝟙 S) ≫ (tensorRightComp (hexSSrc R S' R') (assoc R' R S') S).hom) ⊗≫
        braid S ((R ⊗ S') ⊗ R') ◁ (tensorRightComp (assoc R S' R') (hexSSrc R S' R' ≫ assoc R' R S') S).hom ⊗≫
        braid S ((R ⊗ S') ⊗ R') ◁ (trWhisk (cyclicShiftSlideZLetter R R' S') S).hom ⊗≫
        𝟙 (braid S ((R ⊗ S') ⊗ R') ≫ (braid (R ⊗ S') R' ⊗ₘ 𝟙 S)) := by bicategory
    _ = 𝟙 (((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ hexSTgt R S' R') ≫ (𝟙 S ⊗ₘ assoc R' R S')) ≫ braid S (R' ⊗ (R ⊗ S'))) ⊗≫
        (𝟙 S ⊗ₘ assoc R S' R') ◁ ((𝟙 S ⊗ₘ hexSTgt R S' R') ◁ (braidNat (𝟙 S) (assoc R' R S')).hom) ⊗≫
        (𝟙 S ⊗ₘ assoc R S' R') ◁ (((tensorLeftComp S (𝟙 R ⊗ₘ braid S' R') (assocInv R R' S' ≫ (braid R R' ⊗ₘ 𝟙 S'))).inv ▷ braid S ((R' ⊗ R) ⊗ S')) ▷ (assoc R' R S' ⊗ₘ 𝟙 S)) ⊗≫
        (𝟙 S ⊗ₘ assoc R S' R') ◁ (((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ◁ ((tensorLeftComp S (assocInv R R' S') (braid R R' ⊗ₘ 𝟙 S')).inv ▷ braid S ((R' ⊗ R) ⊗ S'))) ▷ (assoc R' R S' ⊗ₘ 𝟙 S)) ⊗≫
        (𝟙 S ⊗ₘ assoc R S' R') ◁ (((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ◁ ((𝟙 S ⊗ₘ assocInv R R' S') ◁ (braidNat (𝟙 S) (braid R R' ⊗ₘ 𝟙 S')).hom)) ▷ (assoc R' R S' ⊗ₘ 𝟙 S)) ⊗≫
        (𝟙 S ⊗ₘ assoc R S' R') ◁ (((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ◁ ((braidNat (𝟙 S) (assocInv R R' S')).hom ▷ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))) ▷ (assoc R' R S' ⊗ₘ 𝟙 S)) ⊗≫
        (((𝟙 S ⊗ₘ assoc R S' R') ◁ (braidNat (𝟙 S) (𝟙 R ⊗ₘ braid S' R')).hom ⊗≫ (braidNat (𝟙 S) (assoc R S' R')).hom ▷ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S)) ▷ (((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≫ (assoc R' R S' ⊗ₘ 𝟙 S)) ≫ ((braid S ((R ⊗ S') ⊗ R') ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S)) ◁ ((tensorRightComp (assocInv R R' S') (braid R R' ⊗ₘ 𝟙 S') S).hom ▷ (assoc R' R S' ⊗ₘ 𝟙 S))) ⊗≫
        (braid S ((R ⊗ S') ⊗ R') ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ◁ ((tensorRightComp (𝟙 R ⊗ₘ braid S' R') (assocInv R R' S' ≫ (braid R R' ⊗ₘ 𝟙 S')) S).hom ▷ (assoc R' R S' ⊗ₘ 𝟙 S) ≫ (trWhisk (hexS R S' R') S).inv ▷ (assoc R' R S' ⊗ₘ 𝟙 S) ≫ (tensorRightComp (hexSSrc R S' R') (assoc R' R S') S).hom) ⊗≫
        braid S ((R ⊗ S') ⊗ R') ◁ (tensorRightComp (assoc R S' R') (hexSSrc R S' R' ≫ assoc R' R S') S).hom ⊗≫
        braid S ((R ⊗ S') ⊗ R') ◁ (trWhisk (cyclicShiftSlideZLetter R R' S') S).hom ⊗≫
        𝟙 (braid S ((R ⊗ S') ⊗ R') ≫ (braid (R ⊗ S') R' ⊗ₘ 𝟙 S)) := by
          rw [whisker_exchange ((𝟙 S ⊗ₘ assoc R S' R') ◁ (braidNat (𝟙 S) (𝟙 R ⊗ₘ braid S' R')).hom ⊗≫ (braidNat (𝟙 S) (assoc R S' R')).hom ▷ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S)) ((tensorRightComp (assocInv R R' S') (braid R R' ⊗ₘ 𝟙 S') S).hom ▷ (assoc R' R S' ⊗ₘ 𝟙 S))]
    _ = _ := by bicategory

set_option maxHeartbeats 1000000 in
/-- CR's slide side of PB' is slide_Z's tail between the frames `a•_{R,S',R'} ⊗ S`, `a•_{R',R,S'} ⊗ S`, then `blockStrandHalfToWord`'s
`tensorRightIso₃₃ (hexS R S' R') S` (coherence). -/
theorem pBrickPSlide_eq_tail (R R' S S' : B) :
    cyclicShiftPBrickPSlide R R' S S' =
      Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv R S' R' ⊗ₘ 𝟙 S) (whiskerRightIso (cyclicShiftSlideZTail R R' S S') (assocInv R' R S' ⊗ₘ 𝟙 S)) ≪⊗≫
        tensorRightIso₃₃ (hexS R S' R') S ≪⊗≫ Iso.refl _ := by
  ext
  simp only [cyclicShiftPBrickPSlide, cyclicShiftSlideZTail, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
