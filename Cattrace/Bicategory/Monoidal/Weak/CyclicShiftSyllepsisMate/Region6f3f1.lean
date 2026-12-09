import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3e

/-!
# Region 6f₃f₁: the M-half, Stage 2, P2.4a — slide_W's tail split off

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-11-18; DESIGN57.md §7.5.D'''' GB). In `cyclicShiftSlideWHexRest` the cells on
the letters right of the braid — the two fusions to `hexSTgt R' R S' ⊗ S`, `(trWhisk (hexS R' R S') S)⁻¹`, the fusion with `a_{S',R',R} ⊗ S`, `trWhisk μ_W S` — are
interleaved with the slide of `S ⊗ (R' ⊗ b_{R,S'})` across `S` (one interchange, as in Region6f3d₁; slide_W has no second slid `a`, so one interchange only).
`cyclicShiftSlideWHexTail` is the g'-side twin of `cyclicShiftSlideZTail`: its `(trWhisk (hexS R' R S') S)⁻¹` is the partner of `blockBraidHalfRToWordR R' R S' S`'s
`tensorRightIso₃₃ (hexS R' R S') S` (GB).

* `cyclicShiftSlideWHexTail`, `cyclicShiftSlideWHexMid`, `slideWHexRest_eq_tail` (one pinned `whisker_exchange`) — PROVED.

Mirror (BB) / Θ-half (CR, pair 6 of §7.5.D''Θ with `hexR`): the same split.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- slide_W's tail: the fusions of `hexSTgt R' R S' ⊗ S`'s three letters, `(trWhisk (hexS R' R S') S)⁻¹`, the fusion with `a_{S',R',R} ⊗ S`, `trWhisk μ_W S` — from
`(hexSTgt R' R S' ⊗ S)[three letters] ⊙ (a_{S',R',R} ⊗ S)` to `(a•_{R',R,S'} ⊙ b_{W,S'}) ⊗ S`. -/
def cyclicShiftSlideWHexTail (R R' S S' : B) :
    (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≅ (assocInv R' R S' ≫ braid (R' ⊗ R) S') ⊗ₘ 𝟙 S :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tensorRightComp₃ (𝟙 R' ⊗ₘ braid R S') (assocInv R' S' R) (braid R' S' ⊗ₘ 𝟙 R) S) (assoc S' R' R ⊗ₘ 𝟙 S) ≪⊗≫
    whiskerRightIso (trWhisk (hexS R' R S') S).symm (assoc S' R' R ⊗ₘ 𝟙 S) ≪⊗≫
    tensorRightComp (hexSSrc R' R S') (assoc S' R' R) S ≪⊗≫
    trWhisk (cyclicShiftSlideWLetter R R' S') S ≪⊗≫
    Iso.refl _

/-- slide_W's hex form after the preparation and before the tail: the slides of `S ⊗ a_{S',R',R}` and of the three letters of `S ⊗ hexSTgt R' R S'` (with their
unfusions) across `S`. -/
def cyclicShiftSlideWHexMid (R R' S S' : B) :
    ((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R)) ≫ braid S (S' ⊗ (R' ⊗ R)) ≅ braid S (R' ⊗ (R ⊗ S')) ≫ ((((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (𝟙 S ⊗ₘ hexSTgt R' R S') (braidNat (𝟙 S) (assoc S' R' R)) ≪⊗≫
    whiskerRightIso (whiskerRightIso (tensorLeftComp S (𝟙 R' ⊗ₘ braid R S') (assocInv R' S' R ≫ (braid R' S' ⊗ₘ 𝟙 R))).symm (braid S ((S' ⊗ R') ⊗ R))) (assoc S' R' R ⊗ₘ 𝟙 S) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) (whiskerRightIso (tensorLeftComp S (assocInv R' S' R) (braid R' S' ⊗ₘ 𝟙 R)).symm (braid S ((S' ⊗ R') ⊗ R)))) (assoc S' R' R ⊗ₘ 𝟙 S) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) (whiskerLeftIso (𝟙 S ⊗ₘ assocInv R' S' R) (braidNat (𝟙 S) (braid R' S' ⊗ₘ 𝟙 R)))) (assoc S' R' R ⊗ₘ 𝟙 S) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) (whiskerRightIso (braidNat (𝟙 S) (assocInv R' S' R)) ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S))) (assoc S' R' R ⊗ₘ 𝟙 S) ≪⊗≫
    whiskerRightIso (whiskerRightIso (braidNat (𝟙 S) (𝟙 R' ⊗ₘ braid R S')) ((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S))) (assoc S' R' R ⊗ₘ 𝟙 S) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- The rest of slide_W's hex form is the letter slides followed by the tail: the slide of `S ⊗ (R' ⊗ b_{R,S'})` passes the first fusion. -/
theorem slideWHexRest_eq_tail (R R' S S' : B) :
    cyclicShiftSlideWHexRest R R' S S' = cyclicShiftSlideWHexMid R R' S S' ≪⊗≫ whiskerLeftIso (braid S (R' ⊗ (R ⊗ S'))) (cyclicShiftSlideWHexTail R R' S S') := by
  ext
  simp only [cyclicShiftSlideWHexRest, cyclicShiftSlideWHexMid, cyclicShiftSlideWHexTail, tensorRightComp₃, squarePaste_hom, bicategoricalIsoComp,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 (((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R)) ≫ braid S (S' ⊗ (R' ⊗ R))) ⊗≫
        (𝟙 S ⊗ₘ hexSTgt R' R S') ◁ (braidNat (𝟙 S) (assoc S' R' R)).hom ⊗≫
        ((tensorLeftComp S (𝟙 R' ⊗ₘ braid R S') (assocInv R' S' R ≫ (braid R' S' ⊗ₘ 𝟙 R))).inv ▷ braid S ((S' ⊗ R') ⊗ R)) ▷ (assoc S' R' R ⊗ₘ 𝟙 S) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ◁ ((tensorLeftComp S (assocInv R' S' R) (braid R' S' ⊗ₘ 𝟙 R)).inv ▷ braid S ((S' ⊗ R') ⊗ R))) ▷ (assoc S' R' R ⊗ₘ 𝟙 S) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ◁ ((𝟙 S ⊗ₘ assocInv R' S' R) ◁ (braidNat (𝟙 S) (braid R' S' ⊗ₘ 𝟙 R)).hom)) ▷ (assoc S' R' R ⊗ₘ 𝟙 S) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ◁ ((braidNat (𝟙 S) (assocInv R' S' R)).hom ▷ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S))) ▷ (assoc S' R' R ⊗ₘ 𝟙 S) ⊗≫
        ((((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ braid S (R' ⊗ (S' ⊗ R))) ◁ (tensorRightComp (assocInv R' S' R) (braid R' S' ⊗ₘ 𝟙 R) S).hom ≫ (braidNat (𝟙 S) (𝟙 R' ⊗ₘ braid R S')).hom ▷ ((assocInv R' S' R ≫ (braid R' S' ⊗ₘ 𝟙 R)) ⊗ₘ 𝟙 S)) ▷ (assoc S' R' R ⊗ₘ 𝟙 S)) ⊗≫
        (braid S (R' ⊗ (R ⊗ S')) ◁ (tensorRightComp (𝟙 R' ⊗ₘ braid R S') (assocInv R' S' R ≫ (braid R' S' ⊗ₘ 𝟙 R)) S).hom) ▷ (assoc S' R' R ⊗ₘ 𝟙 S) ⊗≫
        (braid S (R' ⊗ (R ⊗ S')) ◁ (trWhisk (hexS R' R S') S).inv) ▷ (assoc S' R' R ⊗ₘ 𝟙 S) ⊗≫
        braid S (R' ⊗ (R ⊗ S')) ◁ (tensorRightComp (hexSSrc R' R S') (assoc S' R' R) S).hom ⊗≫
        braid S (R' ⊗ (R ⊗ S')) ◁ (trWhisk (cyclicShiftSlideWLetter R R' S') S).hom ⊗≫
        𝟙 (braid S (R' ⊗ (R ⊗ S')) ≫ ((assocInv R' R S' ≫ braid (R' ⊗ R) S') ⊗ₘ 𝟙 S)) := by bicategory
    _ = 𝟙 (((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R)) ≫ braid S (S' ⊗ (R' ⊗ R))) ⊗≫
        (𝟙 S ⊗ₘ hexSTgt R' R S') ◁ (braidNat (𝟙 S) (assoc S' R' R)).hom ⊗≫
        ((tensorLeftComp S (𝟙 R' ⊗ₘ braid R S') (assocInv R' S' R ≫ (braid R' S' ⊗ₘ 𝟙 R))).inv ▷ braid S ((S' ⊗ R') ⊗ R)) ▷ (assoc S' R' R ⊗ₘ 𝟙 S) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ◁ ((tensorLeftComp S (assocInv R' S' R) (braid R' S' ⊗ₘ 𝟙 R)).inv ▷ braid S ((S' ⊗ R') ⊗ R))) ▷ (assoc S' R' R ⊗ₘ 𝟙 S) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ◁ ((𝟙 S ⊗ₘ assocInv R' S' R) ◁ (braidNat (𝟙 S) (braid R' S' ⊗ₘ 𝟙 R)).hom)) ▷ (assoc S' R' R ⊗ₘ 𝟙 S) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ◁ ((braidNat (𝟙 S) (assocInv R' S' R)).hom ▷ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S))) ▷ (assoc S' R' R ⊗ₘ 𝟙 S) ⊗≫
        (((braidNat (𝟙 S) (𝟙 R' ⊗ₘ braid R S')).hom ▷ ((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) ≫ (braid S (R' ⊗ (R ⊗ S')) ≫ ((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S)) ◁ (tensorRightComp (assocInv R' S' R) (braid R' S' ⊗ₘ 𝟙 R) S).hom) ▷ (assoc S' R' R ⊗ₘ 𝟙 S)) ⊗≫
        (braid S (R' ⊗ (R ⊗ S')) ◁ (tensorRightComp (𝟙 R' ⊗ₘ braid R S') (assocInv R' S' R ≫ (braid R' S' ⊗ₘ 𝟙 R)) S).hom) ▷ (assoc S' R' R ⊗ₘ 𝟙 S) ⊗≫
        (braid S (R' ⊗ (R ⊗ S')) ◁ (trWhisk (hexS R' R S') S).inv) ▷ (assoc S' R' R ⊗ₘ 𝟙 S) ⊗≫
        braid S (R' ⊗ (R ⊗ S')) ◁ (tensorRightComp (hexSSrc R' R S') (assoc S' R' R) S).hom ⊗≫
        braid S (R' ⊗ (R ⊗ S')) ◁ (trWhisk (cyclicShiftSlideWLetter R R' S') S).hom ⊗≫
        𝟙 (braid S (R' ⊗ (R ⊗ S')) ≫ ((assocInv R' R S' ≫ braid (R' ⊗ R) S') ⊗ₘ 𝟙 S)) := by
          rw [whisker_exchange (braidNat (𝟙 S) (𝟙 R' ⊗ₘ braid R S')).hom (tensorRightComp (assocInv R' S' R) (braid R' S' ⊗ₘ 𝟙 R) S).hom]
    _ = _ := by bicategory

end BraidedMonoidalBicategory
end Cattrace
