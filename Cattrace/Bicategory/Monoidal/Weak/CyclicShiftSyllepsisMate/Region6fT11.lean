import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT6
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3c

/-!
# Region 6f, Θ-half, Stage 2, the R side's splits — slide_V's preparation exposed; `K_R` split

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; CS's DESIGN57.md §7.5.D''Θ, pairs 4–6; the twins of CS's Region6f3c
and of the `K_L` split of Region6fT7, on `X_Θ`'s tail). Inside `cyclicShiftThetaSlideVHex` (R6, slide_V at strand level; Region6eT12) the first four cells —
`(tlWhisk R μ_V)⁻¹`, two unfusions, `tlWhisk R (hexR R' S' S)` — prepare the letter `R ⊗ b_{R',V}` before any strand of `R` slides; only the slide of
`R ⊗ a•_{S',S,R'}` is interleaved, and `squarePaste_whiskerRight_trans` (generic, Region6f3c) puts it after. The strand-level kill
`cyclicShiftKillThetaR : (R ⊗ b_{V,R'}) ⊙ (R ⊗ b_{R',V}) ≅ 𝟙` (Region6d) opens its first letter with cells (1), (3), (4) before anything touches `R ⊗ b_{R',V}`;
read backwards (the un-kill R7⁻¹ of `X_Θ`'s tail) that block is the closing of `R ⊗ b_{V,R'}` — pair 4's cell (PB'Θ) — and the rest's cells (5)⁻¹, (2)⁻¹ the
closing of `R ⊗ b_{R',V}` — pair 5's cell (KSΘR), whose partner is the preparation.

* `cyclicShiftSlideVPrep`, `cyclicShiftSlideVHexRest`, `slideVHex_eq_prep` (one generic interchange, coherence);
* `cyclicShiftKillThetaROpenCore` (cells (1), (3), (4)), `cyclicShiftKillThetaRRest` ((2), (5), (6), (7)), `killThetaR_split` (two pinned
  `whisker_exchange`s: cell (2) past (3), then past (4)).

Region6fT12 regroups the tail with these. Mirror (BB): the same at the mirrored letters.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- slide_V's letter preparation: `(tlWhisk R μ_V)⁻¹`, the two unfusions, `tlWhisk R (hexR R' S' S)` — from `R ⊗ b_{R',V}` to
`(R ⊗ a•_{R',S',S}) ⊙ (R ⊗ hexRTgt R' S' S) ⊙ (R ⊗ a•_{S',S,R'})` (`V = S' ⊗ S`). The partner of the un-kill's closing of `R ⊗ b_{R',V}` (pair 5, KSΘR);
the twin of `cyclicShiftSlideZPrep`. -/
def cyclicShiftSlideVPrep (R R' S S' : B) :
    (𝟙 R ⊗ₘ braid R' (S' ⊗ S)) ≅ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ hexRTgt R' S' S) ≫ (𝟙 R ⊗ₘ assocInv S' S R') :=
  (tlWhisk R (cyclicShiftThetaSlideVLetter R' S S')).symm ≪≫
    (tensorLeftComp R (assocInv R' S' S) (hexRSrc R' S' S ≫ assocInv S' S R')).symm ≪≫
    whiskerLeftIso (𝟙 R ⊗ₘ assocInv R' S' S)
      ((tensorLeftComp R (hexRSrc R' S' S) (assocInv S' S R')).symm ≪≫ whiskerRightIso (tlWhisk R (hexR R' S' S)) (𝟙 R ⊗ₘ assocInv S' S R'))

/-- `cyclicShiftThetaSlideVHex` after the preparation: the slides of the letters of `R ⊗ hexRTgt R' S' S`, of `R ⊗ a•_{S',S,R'}` and `R ⊗ a•_{R',S',S}` across `R`,
the fusions, `(trWhisk (hexR R' S' S) R)⁻¹` and `trWhisk μ_V R` — the same cells as in `cyclicShiftThetaSlideVHex`. -/
def cyclicShiftSlideVHexRest (R R' S S' : B) :
    ((𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ hexRTgt R' S' S) ≫ (𝟙 R ⊗ₘ assocInv S' S R')) ≫ braid R ((S' ⊗ S) ⊗ R') ≅ braid R (R' ⊗ (S' ⊗ S)) ≫ (braid R' (S' ⊗ S) ⊗ₘ 𝟙 R) :=
  squarePaste (braidNat (𝟙 R) (assocInv R' S' S))
      (squarePaste
          (              (whiskerRightIso (tensorLeftComp R (braid R' S' ⊗ₘ 𝟙 S) (assoc S' R' S ≫ (𝟙 S' ⊗ₘ braid R' S))).symm (braid R (S' ⊗ (S ⊗ R'))) ≪≫
                squarePaste (braidNat (𝟙 R) (braid R' S' ⊗ₘ 𝟙 S))
                  (whiskerRightIso (tensorLeftComp R (assoc S' R' S) (𝟙 S' ⊗ₘ braid R' S)).symm (braid R (S' ⊗ (S ⊗ R'))) ≪≫
                    squarePaste (braidNat (𝟙 R) (assoc S' R' S)) (braidNat (𝟙 R) (𝟙 S' ⊗ₘ braid R' S)) ≪≫
                    whiskerLeftIso (braid R ((S' ⊗ R') ⊗ S)) (tensorRightComp (assoc S' R' S) (𝟙 S' ⊗ₘ braid R' S) R)) ≪≫
                whiskerLeftIso (braid R ((R' ⊗ S') ⊗ S)) (tensorRightComp (braid R' S' ⊗ₘ 𝟙 S) (assoc S' R' S ≫ (𝟙 S' ⊗ₘ braid R' S)) R)) ≪≫
              whiskerLeftIso (braid R ((R' ⊗ S') ⊗ S)) (trWhisk (hexR R' S' S) R).symm)
          (braidNat (𝟙 R) (assocInv S' S R')) ≪≫
        whiskerLeftIso (braid R ((R' ⊗ S') ⊗ S)) (tensorRightComp (hexRSrc R' S' S) (assocInv S' S R') R)) ≪≫
    whiskerLeftIso (braid R (R' ⊗ (S' ⊗ S))) (tensorRightComp (assocInv R' S' S) (hexRSrc R' S' S ≫ assocInv S' S R') R) ≪≫
    whiskerLeftIso (braid R (R' ⊗ (S' ⊗ S))) (trWhisk (cyclicShiftThetaSlideVLetter R' S S') R)

set_option maxHeartbeats 1000000 in
/-- slide_V's hex form is the preparation (whiskered by the braid) followed by the rest: one interchange of `tlWhisk R (hexR R' S' S)` with the slide of
`R ⊗ a•_{S',S,R'}` (`squarePaste_whiskerRight_trans`), then coherence. -/
theorem slideVHex_eq_prep (R R' S S' : B) :
    cyclicShiftThetaSlideVHex R R' S S' =
      whiskerRightIso (cyclicShiftSlideVPrep R R' S S') (braid R ((S' ⊗ S) ⊗ R')) ≪≫ cyclicShiftSlideVHexRest R R' S S' := by
  unfold cyclicShiftThetaSlideVHex
  rw [squarePaste_whiskerRight_trans]
  ext
  simp only [cyclicShiftSlideVPrep, cyclicShiftSlideVHexRest, squarePaste_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory



/-- `K_R`'s opening of the letter `R ⊗ b_{V,R'}` (`V = S' ⊗ S`): the unit `(R ⊗ a•_{R',S',S}) ⊙ (R ⊗ a_{R',S',S})` inserted after, the unit
`(R ⊗ a_{S',S,R'}) ⊙ (R ⊗ a•_{S',S,R'})` inserted before, then `R ⊗ S_{S',S,R'}` opens `(R ⊗ a•) ⊙ (R ⊗ b_{V,R'}) ⊙ (R ⊗ a•)` (cells (1), (3), (4) of
`cyclicShiftKillThetaR`; the twin of `cyclicShiftKillThetaLOpenCore`). Inverted, it is the un-kill's closing of `R ⊗ b_{V,R'}` — pair 4's cell (PB'Θ). -/
def cyclicShiftKillThetaROpenCore (R R' S S' : B) :
    (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≅ (𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ braid (S' ⊗ S) R') (whiskerLeftEquivCounit R (assocCounit R' S' S)).symm ≪⊗≫
    whiskerRightIso (whiskerLeftEquivCounit R (assocUnit S' S R').symm).symm ((𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ assoc S' S R') (whiskerRightIso (tensorLeftIso₃₃ R (hexS S' S R')) (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    Iso.refl _

/-- `K_R` after the opening of `R ⊗ b_{V,R'}`: the unit at the end, `R ⊗ R_{R',S',S}` opens `R ⊗ b_{R',V}`, the four strand-level cells kill, the unit
closes (cells (2), (5), (6), (7) of `cyclicShiftKillThetaR`). Inverted, its cells (5)⁻¹, (2)⁻¹ are the un-kill's closing of `R ⊗ b_{R',V}` — pair 5's cell (KSΘR). -/
def cyclicShiftKillThetaRRest (R R' S S' : B) :
    ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≫ (𝟙 R ⊗ₘ braid R' (S' ⊗ S)) ≅ 𝟙 (R ⊗ ((S' ⊗ S) ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ braid R' (S' ⊗ S))) (whiskerLeftEquivCounit R (assocUnit S' S R').symm).symm ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) (whiskerRightIso (tensorLeftIso₃₃ R (hexR R' S' S)) (𝟙 R ⊗ₘ assocInv S' S R')) ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ assoc S' S R') (whiskerRightIso (syllepsisHexSStrandsW R S' S R') (𝟙 R ⊗ₘ assocInv S' S R')) ≪⊗≫
    whiskerLeftEquivCounit R (assocUnit S' S R').symm ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- The split: cell (2) of `cyclicShiftKillThetaR` (the unit at the end) commutes past cells (3) and (4) (disjoint letters). -/
theorem killThetaR_split (R R' S S' : B) :
    cyclicShiftKillThetaR R R' S S' =
      whiskerRightIso (cyclicShiftKillThetaROpenCore R R' S S') (𝟙 R ⊗ₘ braid R' (S' ⊗ S)) ≪⊗≫ cyclicShiftKillThetaRRest R R' S S' := by
  ext
  simp only [cyclicShiftKillThetaR, cyclicShiftKillThetaROpenCore, cyclicShiftKillThetaRRest, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 ((𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ (𝟙 R ⊗ₘ braid R' (S' ⊗ S))) ⊗≫
        (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ◁ ((whiskerLeftEquivCounit R (assocCounit R' S' S)).inv ▷ (𝟙 R ⊗ₘ braid R' (S' ⊗ S))) ⊗≫
        (((𝟙 (R ⊗ ((S' ⊗ S) ⊗ R'))) ≫ ((𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ◁ ((𝟙 R ⊗ₘ braid R' (S' ⊗ S)) ◁ (whiskerLeftEquivCounit R (assocUnit S' S R').symm).inv) ≫ ((whiskerLeftEquivCounit R (assocUnit S' S R').symm).inv ▷ ((𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ▷ ((𝟙 R ⊗ₘ braid R' (S' ⊗ S)) ≫ ((𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ assocInv S' S R')))) ⊗≫
        (𝟙 R ⊗ₘ assoc S' S R') ◁ ((tensorLeftIso₃₃ R (hexS S' S R')).hom ▷ ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ braid R' (S' ⊗ S)) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ assocInv S' S R'))) ⊗≫
        ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ◁ ((tensorLeftIso₃₃ R (hexR R' S' S)).hom ▷ (𝟙 R ⊗ₘ assocInv S' S R')) ⊗≫
        (𝟙 R ⊗ₘ assoc S' S R') ◁ ((syllepsisHexSStrandsW R S' S R').hom ▷ (𝟙 R ⊗ₘ assocInv S' S R')) ⊗≫
        (whiskerLeftEquivCounit R (assocUnit S' S R').symm).hom ⊗≫ 𝟙 (𝟙 (R ⊗ ((S' ⊗ S) ⊗ R'))) := by
        bicategory
    _ = 𝟙 ((𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ (𝟙 R ⊗ₘ braid R' (S' ⊗ S))) ⊗≫
        (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ◁ ((whiskerLeftEquivCounit R (assocCounit R' S' S)).inv ▷ (𝟙 R ⊗ₘ braid R' (S' ⊗ S))) ⊗≫
        (((whiskerLeftEquivCounit R (assocUnit S' S R').symm).inv ▷ ((𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ▷ ((𝟙 R ⊗ₘ braid R' (S' ⊗ S)) ≫ 𝟙 (R ⊗ ((S' ⊗ S) ⊗ R'))) ≫ (((𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ assocInv S' S R')) ≫ ((𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ◁ ((𝟙 R ⊗ₘ braid R' (S' ⊗ S)) ◁ (whiskerLeftEquivCounit R (assocUnit S' S R').symm).inv)) ⊗≫
        (𝟙 R ⊗ₘ assoc S' S R') ◁ ((tensorLeftIso₃₃ R (hexS S' S R')).hom ▷ ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ braid R' (S' ⊗ S)) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ assocInv S' S R'))) ⊗≫
        ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ◁ ((tensorLeftIso₃₃ R (hexR R' S' S)).hom ▷ (𝟙 R ⊗ₘ assocInv S' S R')) ⊗≫
        (𝟙 R ⊗ₘ assoc S' S R') ◁ ((syllepsisHexSStrandsW R S' S R').hom ▷ (𝟙 R ⊗ₘ assocInv S' S R')) ⊗≫
        (whiskerLeftEquivCounit R (assocUnit S' S R').symm).hom ⊗≫ 𝟙 (𝟙 (R ⊗ ((S' ⊗ S) ⊗ R'))) := by
        rw [whisker_exchange]
    _ = 𝟙 ((𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ (𝟙 R ⊗ₘ braid R' (S' ⊗ S))) ⊗≫
        (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ◁ ((whiskerLeftEquivCounit R (assocCounit R' S' S)).inv ▷ (𝟙 R ⊗ₘ braid R' (S' ⊗ S))) ⊗≫
        ((whiskerLeftEquivCounit R (assocUnit S' S R').symm).inv ▷ ((𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ▷ (𝟙 R ⊗ₘ braid R' (S' ⊗ S)) ⊗≫
        (((𝟙 R ⊗ₘ assoc S' S R') ≫ (((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ (𝟙 R ⊗ₘ assocInv R' S' S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ◁ ((𝟙 R ⊗ₘ braid R' (S' ⊗ S)) ◁ (whiskerLeftEquivCounit R (assocUnit S' S R').symm).inv) ≫ ((𝟙 R ⊗ₘ assoc S' S R') ◁ ((tensorLeftIso₃₃ R (hexS S' S R')).hom ▷ (𝟙 R ⊗ₘ assoc R' S' S))) ▷ ((𝟙 R ⊗ₘ braid R' (S' ⊗ S)) ≫ ((𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ assocInv S' S R')))) ⊗≫
        ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ◁ ((tensorLeftIso₃₃ R (hexR R' S' S)).hom ▷ (𝟙 R ⊗ₘ assocInv S' S R')) ⊗≫
        (𝟙 R ⊗ₘ assoc S' S R') ◁ ((syllepsisHexSStrandsW R S' S R').hom ▷ (𝟙 R ⊗ₘ assocInv S' S R')) ⊗≫
        (whiskerLeftEquivCounit R (assocUnit S' S R').symm).hom ⊗≫ 𝟙 (𝟙 (R ⊗ ((S' ⊗ S) ⊗ R'))) := by
        bicategory
    _ = 𝟙 ((𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ (𝟙 R ⊗ₘ braid R' (S' ⊗ S))) ⊗≫
        (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ◁ ((whiskerLeftEquivCounit R (assocCounit R' S' S)).inv ▷ (𝟙 R ⊗ₘ braid R' (S' ⊗ S))) ⊗≫
        ((whiskerLeftEquivCounit R (assocUnit S' S R').symm).inv ▷ ((𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ▷ (𝟙 R ⊗ₘ braid R' (S' ⊗ S)) ⊗≫
        (((𝟙 R ⊗ₘ assoc S' S R') ◁ ((tensorLeftIso₃₃ R (hexS S' S R')).hom ▷ (𝟙 R ⊗ₘ assoc R' S' S))) ▷ ((𝟙 R ⊗ₘ braid R' (S' ⊗ S)) ≫ 𝟙 (R ⊗ ((S' ⊗ S) ⊗ R'))) ≫ ((𝟙 R ⊗ₘ assoc S' S R') ≫ (((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ◁ ((𝟙 R ⊗ₘ braid R' (S' ⊗ S)) ◁ (whiskerLeftEquivCounit R (assocUnit S' S R').symm).inv)) ⊗≫
        ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ◁ ((tensorLeftIso₃₃ R (hexR R' S' S)).hom ▷ (𝟙 R ⊗ₘ assocInv S' S R')) ⊗≫
        (𝟙 R ⊗ₘ assoc S' S R') ◁ ((syllepsisHexSStrandsW R S' S R').hom ▷ (𝟙 R ⊗ₘ assocInv S' S R')) ⊗≫
        (whiskerLeftEquivCounit R (assocUnit S' S R').symm).hom ⊗≫ 𝟙 (𝟙 (R ⊗ ((S' ⊗ S) ⊗ R'))) := by
        rw [whisker_exchange]
    _ = _ := by bicategory

end BraidedMonoidalBicategory
end Cattrace
