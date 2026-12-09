import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT13
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT14
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3d2

/-!
# Region 6f, Θ-half, Stage 2, move S2.4Θ — pair 6's cut: slide_V's tail brought to `g'`'s second stage

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; CS's DESIGN57.md §7.5.D''Θ, pair 6, GBΘ; the twin of CS's
Region6f3d₂ on the un-kill side). After brick KSΘR (Region6fT13) `X_Θ`'s tail reads: slide_V's letter slides, slide_V's TAIL (the fusions, `(trWhisk (hexR R' S' S) R)⁻¹`,
`trWhisk μ_V R` — to `b_{R',V} ⊗ R`), R5 inverted, B4's four units, `ε⁻¹_{W,S',S}`, pair 4's LHS, then `g'`'s second stage `blockBraidHalfLToWordL R' R S' S`:
`(pentVar₄ R' S' S R)⁻¹` on `a•_{R',V,R}` (producing the left frame `a_{R',S',S} ⊗ R`), `tensorRightIso₃₃ (hexR R' S' S) R` on
`(a_{R',S',S} ⊗ R) ⊙ (b_{R',V} ⊗ R) ⊙ (a_{S',S,R'} ⊗ R)` (the right frame from B4's unit `η_{S',S,R'} ⊗ R`), `tensorLeftIso₃₃ R' (hexR R S' S)` (Stage 3). Three
interchanges (`whiskerIso_exchange_left_right`): slide_V's tail passes R5⁻¹ and B4's units 1, 2 (`cyclicShiftThetaTailLeft₁`); the tail with B4's units 3, 4
(`cyclicShiftThetaTailB4`) passes `ε⁻¹_{W,S',S}` and pair 4's LHS (`cyclicShiftThetaTailLeft₂`); B4's unit 4 passes `(pentVar₄)⁻¹ ; ₃₃` (`cyclicShiftThetaPentOpen`).
The cut `cyclicShiftGBThetaSlide` — slide_V's tail, `η_{S',S,R'} ⊗ R`, `(pentVar₄ R' S' S R)⁻¹`, `tensorRightIso₃₃ (hexR R' S' S) R` — is then one cell; its frame
side `cyclicShiftGBThetaFrame` is `(pentVar₄ R' S' S R)⁻¹` followed by the cancellation of `(a_{R',S',S} ⊗ R) ⊙ (a•_{R',S',S} ⊗ R)` by
`whiskerRightEquivCounit (assocUnit R' S' S).symm R` — no hexagon (the brick `gbTheta_core`, Region6fT16).

* `cyclicShiftThetaTailLeft₁`, `cyclicShiftThetaTailLeft₂`, `cyclicShiftThetaTailB4`, `middleΘ_tail₄_regroup` (`slideVHexRest_eq_tail`; coherence);
* `cyclicShiftMiddleTailΘ₅`, `middleΘ_tail₅`; `middleΘ_tail₅_regroup`, `cyclicShiftMiddleTailΘ₆`, `middleΘ_tail₆`; `cyclicShiftThetaPentOpen`,
  `middleΘ_tail₆_regroup`, `cyclicShiftMiddleTailΘ₇`, `middleΘ_tail₇` (the three interchanges);
* `cyclicShiftGBThetaSlide`, `cyclicShiftGBThetaFrame`, `cyclicShiftMiddleTailΘ₈`, `middleΘ_tail₈` (coherence); `cyclicShiftMiddleΘ₁₁ :=
  cyclicShiftMiddleHeadΘ₉ ≪≫ cyclicShiftMiddleTailΘ₈`, `middleΘ_eq₁₁ : cyclicShiftMiddleΘ₁₀ = cyclicShiftMiddleΘ₁₁` — PROVED.

Mirror (BB): the same at the mirrored letters.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The cells of `X_Θ`'s tail between slide_V's tail and B4's third unit that act on the letters LEFT of `b_{R',V} ⊗ R`: R5 inverted (its two
cancellations and `R_{R,R',V}`) and B4's first two units — from `a_{R,S',Q} ⊙ (R ⊗ a•_{S',S,R'}) ⊙ [R ⊗ b_{V,R'} opened] ⊙ b_{R,R'⊗V}` to
`… ⊙ a•_{R,R',V} ⊙ (b_{R,R'} ⊗ V) ⊙ Front' ⊙ a_{R',Z,S} ⊙ (R' ⊗ a_{R,S',S}) ⊙ (R' ⊗ b_{R,V}) ⊙ a•_{R',V,R}`. -/
def cyclicShiftThetaTailLeft₁ (R R' S S' : B) : ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≫ (braid R (R' ⊗ (S' ⊗ S)))) ≅ ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≫ (assocInv R R' (S' ⊗ S)) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (blockBraidFront R' R S' S) ≫ (assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ braid R (S' ⊗ S)) ≫ (assocInv R' (S' ⊗ S) R)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≫ (braid R (R' ⊗ (S' ⊗ S)))) (assocUnit R' (S' ⊗ S) R) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≫ (𝟙 R ⊗ₘ assoc R' S' S))) (whiskerRightIso (assocCounit R R' (S' ⊗ S)).symm ((braid R (R' ⊗ (S' ⊗ S))) ≫ (assoc R' (S' ⊗ S) R) ≫ (assocInv R' (S' ⊗ S) R))) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≫ (assocInv R R' (S' ⊗ S))) (whiskerRightIso (hexR R R' (S' ⊗ S)) (assocInv R' (S' ⊗ S) R)) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≫ (assocInv R R' (S' ⊗ S)) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (assoc R' R (S' ⊗ S)))
      (whiskerRightIso (whiskerLeftEquivCounit R' (assocCounit R S' S)).symm ((𝟙 R' ⊗ₘ braid R (S' ⊗ S)) ≫ (assocInv R' (S' ⊗ S) R))) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≫ (assocInv R R' (S' ⊗ S)) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (assoc R' R (S' ⊗ S)) ≫ (𝟙 R' ⊗ₘ assocInv R S' S))
      (whiskerRightIso (assocCounit R' (R ⊗ S') S).symm ((𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ braid R (S' ⊗ S)) ≫ (assocInv R' (S' ⊗ S) R))) ≪⊗≫
    Iso.refl _

/-- `ε⁻¹_{W,S',S}` and pair 4's LHS, on the letters left of `b_{R',V} ⊗ R`. -/
def cyclicShiftThetaTailLeft₂ (R R' S S' : B) : ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≫ (assocInv R R' (S' ⊗ S)) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (blockBraidFront R' R S' S) ≫ (assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ braid R (S' ⊗ S)) ≫ (assocInv R' (S' ⊗ S) R)) ≅ ((assoc R S' (S ⊗ R')) ≫ blockStrandWord R S' S R' ≫ (assoc (R' ⊗ R) S' S) ≫ (blockBraidFront R' R S' S) ≫ (assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ braid R (S' ⊗ S)) ≫ (assocInv R' (S' ⊗ S) R)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≫ (assocInv R R' (S' ⊗ S)) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)))
      (whiskerRightIso (assocCounit (R' ⊗ R) S' S).symm ((blockBraidFront R' R S' S) ≫ (assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ braid R (S' ⊗ S)) ≫ (assocInv R' (S' ⊗ S) R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaPBpLHS R R' S S') ((assoc (R' ⊗ R) S' S) ≫ (blockBraidFront R' R S' S) ≫ (assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ braid R (S' ⊗ S)) ≫ (assocInv R' (S' ⊗ S) R))) ≪⊗≫
    Iso.refl _

/-- slide_V's tail with B4's third and fourth units, on the letters right of `a•_{R',V,R}`: from `[slide_V's prepared letters] ⊙ a_{V,R',R}` to
`(b_{R',V} ⊗ R) ⊙ (a_{S',S,R'} ⊗ R) ⊙ a_{S',Q,R} ⊙ Back'`. -/
def cyclicShiftThetaTailB4 (R R' S S' : B) : ((assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≫ (assoc (S' ⊗ S) R' R) ≅ (braid R' (S' ⊗ S) ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assoc S' (S ⊗ R') R) ≫ (blockBraidBack R' R S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftSlideVTail R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (braid R' (S' ⊗ S) ⊗ₘ 𝟙 R) (whiskerRightIso (whiskerRightEquivCounit (assocUnit S' S R').symm R).symm (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso ((braid R' (S' ⊗ S) ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) (whiskerRightIso (assocUnit S' (S ⊗ R') R) ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- `X_Θ`'s tail after brick KSΘR regrouped for pair 6: slide_V's letter slides, then slide_V's tail followed by the left cells `cyclicShiftThetaTailLeft₁`
(the first exchange group), B4's units 3, 4, the left cells `cyclicShiftThetaTailLeft₂`, `g'`'s second stage (`slideVHexRest_eq_tail`; coherence). -/
theorem middleΘ_tail₄_regroup (R R' S S' : B) :
    cyclicShiftMiddleTailΘ₄ R R' S S' =
      Iso.refl _ ≪⊗≫
        whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (braidNat (𝟙 R) (assocInv S' S R')).symm (assoc (S' ⊗ S) R' R)) ≪⊗≫
        whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (cyclicShiftKillThetaRRest₂ R R' S S').symm ((braid R ((S' ⊗ S) ⊗ R')) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
        whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) (whiskerRightIso (cyclicShiftKSThetaRFrame R R' S S') ((braid R ((S' ⊗ S) ⊗ R')) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
        whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≫ (𝟙 R ⊗ₘ assoc R' S' S))) (whiskerRightIso (cyclicShiftSlideVMid R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
        (whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≫ (braid R (R' ⊗ (S' ⊗ S)))) (whiskerRightIso (cyclicShiftSlideVTail R R' S S') (assoc (S' ⊗ S) R' R)) ≪≫
          whiskerRightIso (cyclicShiftThetaTailLeft₁ R R' S S') ((braid R' (S' ⊗ S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
        whiskerLeftIso (((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≫ (assocInv R R' (S' ⊗ S)) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (blockBraidFront R' R S' S) ≫ (assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ braid R (S' ⊗ S)) ≫ (assocInv R' (S' ⊗ S) R)) ≫ (braid R' (S' ⊗ S) ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerRightEquivCounit (assocUnit S' S R').symm R).symm (assoc (S' ⊗ S) R' R)) ≪⊗≫
        whiskerLeftIso (((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≫ (assocInv R R' (S' ⊗ S)) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (blockBraidFront R' R S' S) ≫ (assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ braid R (S' ⊗ S)) ≫ (assocInv R' (S' ⊗ S) R)) ≫ (braid R' (S' ⊗ S) ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) (whiskerRightIso (assocUnit S' (S ⊗ R') R) ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
        whiskerRightIso (cyclicShiftThetaTailLeft₂ R R' S S') ((braid R' (S' ⊗ S) ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assoc S' (S ⊗ R') R) ≫ (blockBraidBack R' R S' S)) ≪⊗≫
        whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ blockStrandWord R S' S R' ≫ (assoc (R' ⊗ R) S' S))
          (whiskerLeftIso (blockBraidFront R' R S' S) (whiskerRightIso (blockBraidHalfLToWordL R' R S' S) (blockBraidBack R' R S' S))) ≪⊗≫
        Iso.refl _ := by
  unfold cyclicShiftMiddleTailΘ₄ cyclicShiftThetaTailRight₂ cyclicShiftThetaB4Units cyclicShiftThetaTailLeft₁ cyclicShiftThetaTailLeft₂
  rw [slideVHexRest_eq_tail]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `X_Θ`'s tail with slide_V's tail moved past the left cells `cyclicShiftThetaTailLeft₁`. -/
def cyclicShiftMiddleTailΘ₅ (R R' S S' : B) : cyclicShiftMid S S' R R' ≅ cyclicShiftOpenWord₅Θ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (braidNat (𝟙 R) (assocInv S' S R')).symm (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (cyclicShiftKillThetaRRest₂ R R' S S').symm ((braid R ((S' ⊗ S) ⊗ R')) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) (whiskerRightIso (cyclicShiftKSThetaRFrame R R' S S') ((braid R ((S' ⊗ S) ⊗ R')) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≫ (𝟙 R ⊗ₘ assoc R' S' S))) (whiskerRightIso (cyclicShiftSlideVMid R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    (whiskerRightIso (cyclicShiftThetaTailLeft₁ R R' S S') (((assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≫ (assoc (S' ⊗ S) R' R)) ≪≫
      whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≫ (assocInv R R' (S' ⊗ S)) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (blockBraidFront R' R S' S) ≫ (assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ braid R (S' ⊗ S)) ≫ (assocInv R' (S' ⊗ S) R)) (whiskerRightIso (cyclicShiftSlideVTail R R' S S') (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso (((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≫ (assocInv R R' (S' ⊗ S)) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (blockBraidFront R' R S' S) ≫ (assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ braid R (S' ⊗ S)) ≫ (assocInv R' (S' ⊗ S) R)) ≫ (braid R' (S' ⊗ S) ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerRightEquivCounit (assocUnit S' S R').symm R).symm (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≫ (assocInv R R' (S' ⊗ S)) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (blockBraidFront R' R S' S) ≫ (assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ braid R (S' ⊗ S)) ≫ (assocInv R' (S' ⊗ S) R)) ≫ (braid R' (S' ⊗ S) ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) (whiskerRightIso (assocUnit S' (S ⊗ R') R) ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaTailLeft₂ R R' S S') ((braid R' (S' ⊗ S) ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assoc S' (S ⊗ R') R) ≫ (blockBraidBack R' R S' S)) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ blockStrandWord R S' S R' ≫ (assoc (R' ⊗ R) S' S))
      (whiskerLeftIso (blockBraidFront R' R S' S) (whiskerRightIso (blockBraidHalfLToWordL R' R S' S) (blockBraidBack R' R S' S))) ≪⊗≫
    Iso.refl _

/-- S2.4Θ, first interchange: slide_V's tail passes the left cells `cyclicShiftThetaTailLeft₁`. -/
theorem middleΘ_tail₅ (R R' S S' : B) : cyclicShiftMiddleTailΘ₄ R R' S S' = cyclicShiftMiddleTailΘ₅ R R' S S' := by
  unfold cyclicShiftMiddleTailΘ₅
  rw [middleΘ_tail₄_regroup, whiskerIso_exchange_left_right]

set_option maxHeartbeats 1000000 in
/-- `cyclicShiftMiddleTailΘ₅` regrouped: slide_V's tail with B4's units 3, 4 as one iso (`cyclicShiftThetaTailB4`) followed by the left cells
`cyclicShiftThetaTailLeft₂` (the second exchange group; coherence). -/
theorem middleΘ_tail₅_regroup (R R' S S' : B) :
    cyclicShiftMiddleTailΘ₅ R R' S S' =
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (braidNat (𝟙 R) (assocInv S' S R')).symm (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (cyclicShiftKillThetaRRest₂ R R' S S').symm ((braid R ((S' ⊗ S) ⊗ R')) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) (whiskerRightIso (cyclicShiftKSThetaRFrame R R' S S') ((braid R ((S' ⊗ S) ⊗ R')) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≫ (𝟙 R ⊗ₘ assoc R' S' S))) (whiskerRightIso (cyclicShiftSlideVMid R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaTailLeft₁ R R' S S') (((assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≫ (assoc (S' ⊗ S) R' R)) ≪⊗≫
    (whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≫ (assocInv R R' (S' ⊗ S)) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (blockBraidFront R' R S' S) ≫ (assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ braid R (S' ⊗ S)) ≫ (assocInv R' (S' ⊗ S) R)) (cyclicShiftThetaTailB4 R R' S S') ≪≫
      whiskerRightIso (cyclicShiftThetaTailLeft₂ R R' S S') ((braid R' (S' ⊗ S) ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assoc S' (S ⊗ R') R) ≫ (blockBraidBack R' R S' S))) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ blockStrandWord R S' S R' ≫ (assoc (R' ⊗ R) S' S))
      (whiskerLeftIso (blockBraidFront R' R S' S) (whiskerRightIso (blockBraidHalfLToWordL R' R S' S) (blockBraidBack R' R S' S))) ≪⊗≫
    Iso.refl _ := by
  unfold cyclicShiftMiddleTailΘ₅ cyclicShiftThetaTailB4
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `X_Θ`'s tail with slide_V's tail and B4's units 3, 4 moved past `ε⁻¹_{W,S',S}` and pair 4's LHS: they now sit right before `g'`'s second stage. -/
def cyclicShiftMiddleTailΘ₆ (R R' S S' : B) : cyclicShiftMid S S' R R' ≅ cyclicShiftOpenWord₅Θ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (braidNat (𝟙 R) (assocInv S' S R')).symm (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (cyclicShiftKillThetaRRest₂ R R' S S').symm ((braid R ((S' ⊗ S) ⊗ R')) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) (whiskerRightIso (cyclicShiftKSThetaRFrame R R' S S') ((braid R ((S' ⊗ S) ⊗ R')) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≫ (𝟙 R ⊗ₘ assoc R' S' S))) (whiskerRightIso (cyclicShiftSlideVMid R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaTailLeft₁ R R' S S') (((assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≫ (assoc (S' ⊗ S) R' R)) ≪⊗≫
    (whiskerRightIso (cyclicShiftThetaTailLeft₂ R R' S S') (((assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≫ (assoc (S' ⊗ S) R' R)) ≪≫
      whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ blockStrandWord R S' S R' ≫ (assoc (R' ⊗ R) S' S) ≫ (blockBraidFront R' R S' S) ≫ (assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ braid R (S' ⊗ S)) ≫ (assocInv R' (S' ⊗ S) R)) (cyclicShiftThetaTailB4 R R' S S')) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ blockStrandWord R S' S R' ≫ (assoc (R' ⊗ R) S' S))
      (whiskerLeftIso (blockBraidFront R' R S' S) (whiskerRightIso (blockBraidHalfLToWordL R' R S' S) (blockBraidBack R' R S' S))) ≪⊗≫
    Iso.refl _

/-- S2.4Θ, second interchange. -/
theorem middleΘ_tail₆ (R R' S S' : B) : cyclicShiftMiddleTailΘ₅ R R' S S' = cyclicShiftMiddleTailΘ₆ R R' S S' := by
  unfold cyclicShiftMiddleTailΘ₆
  rw [middleΘ_tail₅_regroup, whiskerIso_exchange_left_right]

/-- `g'`'s second stage without its third cell: `(pentVar₄ R' S' S R)⁻¹` on `a•_{R',V,R}`, then `tensorRightIso₃₃ (hexR R' S' S) R` — on the letters
`… ⊙ a•_{R',V,R} ⊙ (b_{R',V} ⊗ R) ⊙ (a_{S',S,R'} ⊗ R)`. -/
def cyclicShiftThetaPentOpen (R R' S S' : B) :
    ((assoc R S' (S ⊗ R')) ≫ blockStrandWord R S' S R' ≫ (assoc (R' ⊗ R) S' S) ≫ (blockBraidFront R' R S' S) ≫ (assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ braid R (S' ⊗ S)) ≫ (assocInv R' (S' ⊗ S) R)) ≫ (braid R' (S' ⊗ S) ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅ ((assoc R S' (S ⊗ R')) ≫ blockStrandWord R S' S R' ≫ (assoc (R' ⊗ R) S' S) ≫ (blockBraidFront R' R S' S) ≫ (assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ braid R (S' ⊗ S))) ≫ ((𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ blockStrandWord R S' S R' ≫ (assoc (R' ⊗ R) S' S) ≫ (blockBraidFront R' R S' S) ≫ (assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ braid R (S' ⊗ S))) (whiskerRightIso (pentVar₄ R' S' S R).symm ((braid R' (S' ⊗ S) ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((assoc R S' (S ⊗ R')) ≫ blockStrandWord R S' S R' ≫ (assoc (R' ⊗ R) S' S) ≫ (blockBraidFront R' R S' S) ≫ (assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ braid R (S' ⊗ S))) ≫ ((𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R)) (tensorRightIso₃₃ (hexR R' S' S) R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- `cyclicShiftMiddleTailΘ₆` regrouped: slide_V's tail, B4's unit 3, then B4's unit 4 followed by `cyclicShiftThetaPentOpen` (the third exchange group),
then `g'`'s third cell (`blockBraidHalfLToWordL` unfolded; coherence). -/
theorem middleΘ_tail₆_regroup (R R' S S' : B) :
    cyclicShiftMiddleTailΘ₆ R R' S S' =
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (braidNat (𝟙 R) (assocInv S' S R')).symm (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (cyclicShiftKillThetaRRest₂ R R' S S').symm ((braid R ((S' ⊗ S) ⊗ R')) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) (whiskerRightIso (cyclicShiftKSThetaRFrame R R' S S') ((braid R ((S' ⊗ S) ⊗ R')) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≫ (𝟙 R ⊗ₘ assoc R' S' S))) (whiskerRightIso (cyclicShiftSlideVMid R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaTailLeft₁ R R' S S') (((assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≫ (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaTailLeft₂ R R' S S') (((assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≫ (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ blockStrandWord R S' S R' ≫ (assoc (R' ⊗ R) S' S) ≫ (blockBraidFront R' R S' S) ≫ (assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ braid R (S' ⊗ S)) ≫ (assocInv R' (S' ⊗ S) R)) (whiskerRightIso (cyclicShiftSlideVTail R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (((assoc R S' (S ⊗ R')) ≫ blockStrandWord R S' S R' ≫ (assoc (R' ⊗ R) S' S) ≫ (blockBraidFront R' R S' S) ≫ (assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ braid R (S' ⊗ S)) ≫ (assocInv R' (S' ⊗ S) R)) ≫ (braid R' (S' ⊗ S) ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerRightEquivCounit (assocUnit S' S R').symm R).symm (assoc (S' ⊗ S) R' R)) ≪⊗≫
    (whiskerLeftIso (((assoc R S' (S ⊗ R')) ≫ blockStrandWord R S' S R' ≫ (assoc (R' ⊗ R) S' S) ≫ (blockBraidFront R' R S' S) ≫ (assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ braid R (S' ⊗ S)) ≫ (assocInv R' (S' ⊗ S) R)) ≫ (braid R' (S' ⊗ S) ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) (whiskerRightIso (assocUnit S' (S ⊗ R') R) ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ S) R' R))) ≪≫
      whiskerRightIso (cyclicShiftThetaPentOpen R R' S S') (((assoc S' (S ⊗ R') R) ≫ (assocInv S' (S ⊗ R') R)) ≫ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ S) R' R)))) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ blockStrandWord R S' S R' ≫ (assoc (R' ⊗ R) S' S) ≫ (blockBraidFront R' R S' S) ≫ (assoc R' (R ⊗ S') S))
      (whiskerRightIso (tensorLeftIso₃₃ R' (hexR R S' S)) (assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assoc S' (S ⊗ R') R) ≫ (blockBraidBack R' R S' S))) ≪⊗≫
    Iso.refl _ := by
  unfold cyclicShiftMiddleTailΘ₆ cyclicShiftThetaTailB4 cyclicShiftThetaPentOpen blockBraidHalfLToWordL
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `X_Θ`'s tail with B4's fourth unit moved past `(pentVar₄ R' S' S R)⁻¹` and `tensorRightIso₃₃ (hexR R' S' S) R`: pair 6's cut is adjacent. -/
def cyclicShiftMiddleTailΘ₇ (R R' S S' : B) : cyclicShiftMid S S' R R' ≅ cyclicShiftOpenWord₅Θ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (braidNat (𝟙 R) (assocInv S' S R')).symm (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (cyclicShiftKillThetaRRest₂ R R' S S').symm ((braid R ((S' ⊗ S) ⊗ R')) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) (whiskerRightIso (cyclicShiftKSThetaRFrame R R' S S') ((braid R ((S' ⊗ S) ⊗ R')) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≫ (𝟙 R ⊗ₘ assoc R' S' S))) (whiskerRightIso (cyclicShiftSlideVMid R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaTailLeft₁ R R' S S') (((assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≫ (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaTailLeft₂ R R' S S') (((assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≫ (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ blockStrandWord R S' S R' ≫ (assoc (R' ⊗ R) S' S) ≫ (blockBraidFront R' R S' S) ≫ (assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ braid R (S' ⊗ S)) ≫ (assocInv R' (S' ⊗ S) R)) (whiskerRightIso (cyclicShiftSlideVTail R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (((assoc R S' (S ⊗ R')) ≫ blockStrandWord R S' S R' ≫ (assoc (R' ⊗ R) S' S) ≫ (blockBraidFront R' R S' S) ≫ (assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ braid R (S' ⊗ S)) ≫ (assocInv R' (S' ⊗ S) R)) ≫ (braid R' (S' ⊗ S) ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerRightEquivCounit (assocUnit S' S R').symm R).symm (assoc (S' ⊗ S) R' R)) ≪⊗≫
    (whiskerRightIso (cyclicShiftThetaPentOpen R R' S S') (𝟙 ((S' ⊗ (S ⊗ R')) ⊗ R) ≫ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ S) R' R))) ≪≫
      whiskerLeftIso (((assoc R S' (S ⊗ R')) ≫ blockStrandWord R S' S R' ≫ (assoc (R' ⊗ R) S' S) ≫ (blockBraidFront R' R S' S) ≫ (assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ braid R (S' ⊗ S))) ≫ ((𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R))) (whiskerRightIso (assocUnit S' (S ⊗ R') R) ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ S) R' R)))) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ blockStrandWord R S' S R' ≫ (assoc (R' ⊗ R) S' S) ≫ (blockBraidFront R' R S' S) ≫ (assoc R' (R ⊗ S') S))
      (whiskerRightIso (tensorLeftIso₃₃ R' (hexR R S' S)) (assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assoc S' (S ⊗ R') R) ≫ (blockBraidBack R' R S' S))) ≪⊗≫
    Iso.refl _

/-- S2.4Θ, third interchange: B4's fourth unit passes `g'`'s first two second-stage cells. -/
theorem middleΘ_tail₇ (R R' S S' : B) : cyclicShiftMiddleTailΘ₆ R R' S S' = cyclicShiftMiddleTailΘ₇ R R' S S' := by
  unfold cyclicShiftMiddleTailΘ₇
  rw [middleΘ_tail₆_regroup, whiskerIso_exchange_left_right]

/-- The slide side of brick GBΘ (pair 6) on the right factor `… ⊗ R`: slide_V's tail (to `b_{R',V} ⊗ R`), B4's unit `η_{S',S,R'} ⊗ R` (the right frame),
`(pentVar₄ R' S' S R)⁻¹` on `a•_{R',V,R}` (producing the left frame `a_{R',S',S} ⊗ R`), then `blockBraidHalfLToWordL R' R S' S`'s opening
`tensorRightIso₃₃ (hexR R' S' S) R` — from `a•_{R',V,R} ⊙ (a•_{R',S',S} ⊗ R) ⊙ (hexRTgt R' S' S ⊗ R)[three letters] ⊙ (a•_{S',S,R'} ⊗ R)` to
`(R' ⊗ a_{S',S,R}) ⊙ a•_{R',S',S⊗R} ⊙ a•_{R'⊗S',S,R} ⊙ (hexRTgt R' S' S ⊗ R)[three letters] ⊙ (a•_{S',S,R'} ⊗ R)`. -/
def cyclicShiftGBThetaSlide (R R' S S' : B) :
    (assocInv R' (S' ⊗ S) R) ≫ ((assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≅ ((𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ S) R) (cyclicShiftSlideVTail R R' S S') ≪⊗≫
    whiskerLeftIso ((assocInv R' (S' ⊗ S) R) ≫ (braid R' (S' ⊗ S) ⊗ₘ 𝟙 R)) (whiskerRightEquivCounit (assocUnit S' S R').symm R).symm ≪⊗≫
    whiskerRightIso (pentVar₄ R' S' S R).symm ((braid R' (S' ⊗ S) ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R) (whiskerRightIso (tensorRightIso₃₃ (hexR R' S' S) R) (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    Iso.refl _

/-- The frame side of brick GBΘ: `(pentVar₄ R' S' S R)⁻¹` on `a•_{R',V,R}`, then its `a_{R',S',S} ⊗ R` cancels the slide's `a•_{R',S',S} ⊗ R` by the
right-whiskered `whiskerRightEquivCounit (assocUnit R' S' S).symm R` — no hexagon. -/
def cyclicShiftGBThetaFrame (R R' S S' : B) :
    (assocInv R' (S' ⊗ S) R) ≫ ((assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≅ ((𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (pentVar₄ R' S' S R).symm ((assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R) (whiskerRightIso (whiskerRightEquivCounit (assocUnit R' S' S).symm R) ((((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

/-- `X_Θ`'s tail with pair 6's cut as ONE cell, `cyclicShiftGBThetaSlide`. -/
def cyclicShiftMiddleTailΘ₈ (R R' S S' : B) : cyclicShiftMid S S' R R' ≅ cyclicShiftOpenWord₅Θ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (braidNat (𝟙 R) (assocInv S' S R')).symm (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (cyclicShiftKillThetaRRest₂ R R' S S').symm ((braid R ((S' ⊗ S) ⊗ R')) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) (whiskerRightIso (cyclicShiftKSThetaRFrame R R' S S') ((braid R ((S' ⊗ S) ⊗ R')) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≫ (𝟙 R ⊗ₘ assoc R' S' S))) (whiskerRightIso (cyclicShiftSlideVMid R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaTailLeft₁ R R' S S') (((assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≫ (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaTailLeft₂ R R' S S') (((assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≫ (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ blockStrandWord R S' S R' ≫ (assoc (R' ⊗ R) S' S) ≫ (blockBraidFront R' R S' S) ≫ (assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ braid R (S' ⊗ S))) (whiskerRightIso (cyclicShiftGBThetaSlide R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (((assoc R S' (S ⊗ R')) ≫ blockStrandWord R S' S R' ≫ (assoc (R' ⊗ R) S' S) ≫ (blockBraidFront R' R S' S) ≫ (assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ braid R (S' ⊗ S))) ≫ ((𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R))) (whiskerRightIso (assocUnit S' (S ⊗ R') R) ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ blockStrandWord R S' S R' ≫ (assoc (R' ⊗ R) S' S) ≫ (blockBraidFront R' R S' S) ≫ (assoc R' (R ⊗ S') S))
      (whiskerRightIso (tensorLeftIso₃₃ R' (hexR R S' S)) (assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assoc S' (S ⊗ R') R) ≫ (blockBraidBack R' R S' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- `cyclicShiftMiddleTailΘ₇ = cyclicShiftMiddleTailΘ₈` (coherence). -/
theorem middleΘ_tail₈ (R R' S S' : B) : cyclicShiftMiddleTailΘ₇ R R' S S' = cyclicShiftMiddleTailΘ₈ R R' S S' := by
  unfold cyclicShiftMiddleTailΘ₇ cyclicShiftMiddleTailΘ₈ cyclicShiftGBThetaSlide cyclicShiftThetaPentOpen
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `X_Θ¹¹`: `X_Θ¹⁰` with pair 6's cut as one cell. -/
def cyclicShiftMiddleΘ₁₁ (R R' S S' : B) : cyclicShiftOpenWord₀Θ R R' S S' ≅ cyclicShiftOpenWord₅Θ R R' S S' :=
  cyclicShiftMiddleHeadΘ₉ R R' S S' ≪≫ cyclicShiftMiddleTailΘ₈ R R' S S'

/-- `X_Θ¹⁰ = X_Θ¹¹`. -/
theorem middleΘ_eq₁₁ (R R' S S' : B) : cyclicShiftMiddleΘ₁₀ R R' S S' = cyclicShiftMiddleΘ₁₁ R R' S S' := by
  unfold cyclicShiftMiddleΘ₁₀ cyclicShiftMiddleΘ₁₁
  rw [middleΘ_tail₅, middleΘ_tail₆, middleΘ_tail₇, middleΘ_tail₈]

end BraidedMonoidalBicategory
end Cattrace
