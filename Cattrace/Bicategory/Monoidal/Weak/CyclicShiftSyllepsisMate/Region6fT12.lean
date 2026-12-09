import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT10
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT11
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3d2

/-!
# Region 6f, Θ-half, Stage 2, move S2.3Θ — `X_Θ`'s tail regrouped: pair 5's cut, pair 4's LHS `cyclicShiftThetaPBpLHS`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; CS's DESIGN57.md §7.5.D''Θ, pairs 4 and 5; the twin of CS's
Region6f3e). `X_Θ`'s tail (`cyclicShiftMiddleTailΘ₂`, Region6fT6) reads: R8⁻¹, the un-kill R7⁻¹ (`cyclicShiftKillThetaR` inverted), slide_V at strand level
(R6), R5 inverted, B4's four units, `ε⁻¹_{W,S',S}`, `blockStrandNestedRest R S' S R'` (P opened through the nested route's second stage), `g'`'s second stage
(`blockBraidHalfLToWordL R' R S' S`). With the splits of Region6fT11 the un-kill is `(cyclicShiftKillThetaRRest)⁻¹ ; (cyclicShiftKillThetaROpenCore)⁻¹ ▷ …`:
cells (7)⁻¹, (6)⁻¹ (`cyclicShiftKillThetaRRest₂`⁻¹), then (5)⁻¹, (2)⁻¹ (`cyclicShiftKillThetaROpenRV`⁻¹, closing `R ⊗ b_{R',V}`), then (4)⁻¹, (3)⁻¹, (1)⁻¹
(closing `R ⊗ b_{V,R'}`). Everything from slide_V's preparation to `ε⁻¹_{W,S',S}` acts on the letters RIGHT of the `R ⊗ b_{V,R'}` block
(`cyclicShiftThetaTailRight`); ONE interchange (`whiskerIso_exchange_left_right`) moves the closing of `R ⊗ b_{V,R'}` past them, to `blockStrandNestedRest`:
pair 5's cut `(5)⁻¹ ; (2)⁻¹ ; slide_V's preparation` becomes adjacent (`cyclicShiftKSThetaRSlide`), and pair 4's cut `(4)⁻¹ ; (3)⁻¹ ; (1)⁻¹ ; NestedRest`
(`cyclicShiftThetaPBpLHS`, RB's brick PB'Θ is about it).

* `cyclicShiftKillThetaROpenRV` (cells (2), (5)), `cyclicShiftKillThetaRRest₂` ((6), (7)), `killThetaRRest_split` (coherence);
* `cyclicShiftThetaB4Units` (S1.4Θ's four units as one iso), `cyclicShiftThetaTailRight` (the right cells), `middleΘ_tail₂_regroup`;
* `cyclicShiftThetaTailRight₂` (the right cells after the preparation), `cyclicShiftKSThetaRSlide` (pair 5's cut: `(cyclicShiftKillThetaROpenRV)⁻¹ ≪≫
  (R ⊗ a_{R',S',S}) ◁ cyclicShiftSlideVPrep`), **`cyclicShiftThetaPBpLHS`** (pair 4's LHS: `(R ⊗ a•_{S',S,R'}) ◁ (cyclicShiftKillThetaROpenCore)⁻¹ ▷
  (a•_{R,R',V} ⊙ (b_{R,R'} ⊗ V) ⊙ a•_{W,S',S}) ≪≫ blockStrandNestedRest R S' S R'` — its hexagons `(tensorLeftIso₃₃ R (hexS S' S R'))⁻¹` and R4 cancel, the
  frames are the un-kill's units (3)⁻¹ = `whiskerLeftEquivCounit R (assocUnit S' S R').symm`, (1)⁻¹ = `whiskerLeftEquivCounit R (assocCounit R' S' S)`, R2, R3 =
  `(pentRev R R' S' S)⁻¹`, R5);
* `cyclicShiftMiddleTailΘ₃`, `middleΘ_tail₃ : cyclicShiftMiddleTailΘ₂ = cyclicShiftMiddleTailΘ₃` (the interchange); `cyclicShiftMiddleΘ₉ :=
  cyclicShiftMiddleHeadΘ₉ ≪≫ cyclicShiftMiddleTailΘ₃`, `middleΘ_eq₉ : cyclicShiftMiddleΘ₈ = cyclicShiftMiddleΘ₉` — PROVED.

Next: brick KSΘR (`ksThetaR_core`, pair 5) and pair 6 (slide_V's tail against `blockBraidHalfLToWordL R' R S' S`'s `tensorRightIso₃₃ (hexR R' S' S) R`).
Mirror (BB): the same at the mirrored letters.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]


/-- `K_R`'s cells (2) and (5) on the letters `(R ⊗ a_{R',S',S}) ⊙ (R ⊗ b_{R',V})`: the unit `(R ⊗ a_{S',S,R'}) ⊙ (R ⊗ a•_{S',S,R'})` inserted after, then
`R ⊗ R_{R',S',S}` opens `(R ⊗ a) ⊙ (R ⊗ b_{R',V}) ⊙ (R ⊗ a)`. Inverted: the un-kill's closing of `R ⊗ b_{R',V}` (pair 5's cell). -/
def cyclicShiftKillThetaROpenRV (R R' S S' : B) :
    (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ braid R' (S' ⊗ S)) ≅ ((𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S))) ≫ (𝟙 R ⊗ₘ assocInv S' S R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ braid R' (S' ⊗ S))) (whiskerLeftEquivCounit R (assocUnit S' S R').symm).symm ≪⊗≫
    whiskerRightIso (tensorLeftIso₃₃ R (hexR R' S' S)) (𝟙 R ⊗ₘ assocInv S' S R') ≪⊗≫
    Iso.refl _

/-- `K_R`'s cells (6), (7): the four strand-level cancellations and the closing unit. -/
def cyclicShiftKillThetaRRest₂ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≫ (((𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S))) ≫ (𝟙 R ⊗ₘ assocInv S' S R')) ≅ 𝟙 (R ⊗ ((S' ⊗ S) ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ assoc S' S R') (whiskerRightIso (syllepsisHexSStrandsW R S' S R') (𝟙 R ⊗ₘ assocInv S' S R')) ≪⊗≫
    whiskerLeftEquivCounit R (assocUnit S' S R').symm ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- `K_R`'s rest is cells (2), (5) on `(R ⊗ a_{R',S',S}) ⊙ (R ⊗ b_{R',V})`, then cells (6), (7) (coherence). -/
theorem killThetaRRest_split (R R' S S' : B) :
    cyclicShiftKillThetaRRest R R' S S' =
      Iso.refl _ ≪⊗≫ whiskerLeftIso ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) (cyclicShiftKillThetaROpenRV R R' S S') ≪⊗≫
        cyclicShiftKillThetaRRest₂ R R' S S' ≪⊗≫ Iso.refl _ := by
  ext
  simp only [cyclicShiftKillThetaRRest, cyclicShiftKillThetaROpenRV, cyclicShiftKillThetaRRest₂, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- B4's four units of `X_Θ`'s tail (S1.4Θ, Region6fT6), on the g'-letters `a_{R',R,V} ⊙ hexSTgt R' R V ⊙ a_{V,R',R}`: `R' ⊗ ε⁻¹_{R,S',S}`,
`ε⁻¹_{R',Z,S}`, `η_{S',S,R'} ⊗ R`, `η_{S',Q,R}` — to `Front' ⊙ HalfL' ⊙ Back'`. -/
def cyclicShiftThetaB4Units (R R' S S' : B) :
    (assoc R' R (S' ⊗ S) ≫ hexSTgt R' R (S' ⊗ S)) ≫ (assoc (S' ⊗ S) R' R) ≅ (blockBraidFront R' R S' S ≫ blockBraidHalfL R' R S' S ≫ blockBraidBack R' R S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' R (S' ⊗ S)) (whiskerRightIso (whiskerLeftEquivCounit R' (assocCounit R S' S)).symm (hexSTgt R' R (S' ⊗ S) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso (assoc R' R (S' ⊗ S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S))
      (whiskerRightIso (assocCounit R' (R ⊗ S') S).symm ((𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso (blockBraidFront R' R S' S ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S))
      (whiskerRightIso (whiskerRightEquivCounit (assocUnit S' S R').symm R).symm (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (blockBraidFront R' R S' S ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S) ≫ (assoc S' S R' ⊗ₘ 𝟙 R))
      (whiskerRightIso (assocUnit S' (S ⊗ R') R) ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
    Iso.refl _

/-- The cells of `X_Θ`'s tail on the letters RIGHT of the un-kill's block `R ⊗ b_{V,R'}`, from `R ⊗ b_{R',V}` on: slide_V's preparation (pair 5's cell), the rest
of slide_V's hex form (its letter slides and its tail — pair 6's cell), R5 inverted (`R_{R,R',V}` with its two cancellations), B4's four units, `ε⁻¹_{W,S',S}`.
The twin of `cyclicShiftRCoreSuffix`. -/
def cyclicShiftThetaTailRight (R R' S S' : B) :
    (𝟙 R ⊗ₘ braid R' (S' ⊗ S)) ≫ (braid R ((S' ⊗ S) ⊗ R')) ≫ (assoc (S' ⊗ S) R' R) ≅ (assocInv R R' (S' ⊗ S)) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (assocInv (R' ⊗ R) S' S) ≫ (assoc (R' ⊗ R) S' S) ≫ (blockBraidFront R' R S' S ≫ blockBraidHalfL R' R S' S ≫ blockBraidBack R' R S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftSlideVPrep R R' S S') ((braid R ((S' ⊗ S) ⊗ R')) ≫ (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftSlideVHexRest R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (braid R (R' ⊗ (S' ⊗ S))) (whiskerRightIso (assocUnit R' (S' ⊗ S) R) ((braid R' (S' ⊗ S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerRightIso (assocCounit R R' (S' ⊗ S)).symm ((braid R (R' ⊗ (S' ⊗ S))) ≫ assoc R' (S' ⊗ S) R ≫ assocInv R' (S' ⊗ S) R ≫ (braid R' (S' ⊗ S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assocInv R R' (S' ⊗ S)) (whiskerRightIso (hexR R R' (S' ⊗ S)) (assocInv R' (S' ⊗ S) R ≫ (braid R' (S' ⊗ S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso ((assocInv R R' (S' ⊗ S)) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) (cyclicShiftThetaB4Units R R' S S') ≪⊗≫
    whiskerLeftIso ((assocInv R R' (S' ⊗ S)) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) (whiskerRightIso (assocCounit (R' ⊗ R) S' S).symm (blockBraidFront R' R S' S ≫ blockBraidHalfL R' R S' S ≫ blockBraidBack R' R S' S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- `X_Θ`'s tail regrouped: R8⁻¹, the un-kill's cells (7)⁻¹, (6)⁻¹, then (5)⁻¹, (2)⁻¹ (pair 5's closing of `R ⊗ b_{R',V}`), then the un-kill's closing
of `R ⊗ b_{V,R'}` (cells (4)⁻¹, (3)⁻¹, (1)⁻¹ — pair 4's) followed by the right cells, then `blockStrandNestedRest` and `g'`'s second stage
(`killThetaR_split`, `killThetaRRest_split`, `slideVHex_eq_prep`; coherence). -/
theorem middleΘ_tail₂_regroup (R R' S S' : B) :
    cyclicShiftMiddleTailΘ₂ R R' S S' =
      Iso.refl _ ≪⊗≫
        whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (braidNat (𝟙 R) (assocInv S' S R')).symm (assoc (S' ⊗ S) R' R)) ≪⊗≫
        whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (cyclicShiftKillThetaRRest₂ R R' S S').symm ((braid R ((S' ⊗ S) ⊗ R')) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
        whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) (whiskerRightIso (cyclicShiftKillThetaROpenRV R R' S S').symm ((braid R ((S' ⊗ S) ⊗ R')) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
        whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R'))
          (whiskerRightIso (cyclicShiftKillThetaROpenCore R R' S S').symm ((𝟙 R ⊗ₘ braid R' (S' ⊗ S)) ≫ (braid R ((S' ⊗ S) ⊗ R')) ≫ (assoc (S' ⊗ S) R' R)) ≪≫
            whiskerLeftIso (𝟙 R ⊗ₘ braid (S' ⊗ S) R') (cyclicShiftThetaTailRight R R' S S')) ≪⊗≫
        whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (blockStrandNestedRest R S' S R') ((assoc (R' ⊗ R) S' S) ≫ (blockBraidFront R' R S' S ≫ blockBraidHalfL R' R S' S ≫ blockBraidBack R' R S' S))) ≪⊗≫
        whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ blockStrandWord R S' S R' ≫ (assoc (R' ⊗ R) S' S))
          (whiskerLeftIso (blockBraidFront R' R S' S) (whiskerRightIso (blockBraidHalfLToWordL R' R S' S) (blockBraidBack R' R S' S))) ≪⊗≫
        Iso.refl _ := by
  unfold cyclicShiftMiddleTailΘ₂ cyclicShiftThetaRRest₄ cyclicShiftThetaTailRight cyclicShiftThetaB4Units
  rw [slideVHex_eq_prep, killThetaR_split, killThetaRRest_split]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The right cells after slide_V's preparation: the rest of slide_V's hex form, R5 inverted, B4's four units, `ε⁻¹_{W,S',S}`. -/
def cyclicShiftThetaTailRight₂ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ hexRTgt R' S' S) ≫ (𝟙 R ⊗ₘ assocInv S' S R')) ≫ (braid R ((S' ⊗ S) ⊗ R')) ≫ (assoc (S' ⊗ S) R' R) ≅ ((assocInv R R' (S' ⊗ S)) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (assocInv (R' ⊗ R) S' S) ≫ (assoc (R' ⊗ R) S' S) ≫ (blockBraidFront R' R S' S ≫ blockBraidHalfL R' R S' S ≫ blockBraidBack R' R S' S)) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftSlideVHexRest R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (braid R (R' ⊗ (S' ⊗ S))) (whiskerRightIso (assocUnit R' (S' ⊗ S) R) ((braid R' (S' ⊗ S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerRightIso (assocCounit R R' (S' ⊗ S)).symm ((braid R (R' ⊗ (S' ⊗ S))) ≫ assoc R' (S' ⊗ S) R ≫ assocInv R' (S' ⊗ S) R ≫ (braid R' (S' ⊗ S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assocInv R R' (S' ⊗ S)) (whiskerRightIso (hexR R R' (S' ⊗ S)) (assocInv R' (S' ⊗ S) R ≫ (braid R' (S' ⊗ S) ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso ((assocInv R R' (S' ⊗ S)) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) (cyclicShiftThetaB4Units R R' S S') ≪⊗≫
    whiskerLeftIso ((assocInv R R' (S' ⊗ S)) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) (whiskerRightIso (assocCounit (R' ⊗ R) S' S).symm (blockBraidFront R' R S' S ≫ blockBraidHalfL R' R S' S ≫ blockBraidBack R' R S' S)) ≪⊗≫
    Iso.refl _

/-- The slide side of brick KSΘR (pair 5): the un-kill's closing of `R ⊗ b_{R',V}` (`K_R`'s cells (5)⁻¹, (2)⁻¹) followed by slide_V's preparation, on the
letters `(R ⊗ hexRTgt R' S' S)[three letters] ⊙ (R ⊗ a•_{S',S,R'})` — to `(R ⊗ a_{R',S',S}) ⊙ (R ⊗ a•_{R',S',S}) ⊙ (R ⊗ hexRTgt R' S' S) ⊙ (R ⊗ a•_{S',S,R'})`. -/
def cyclicShiftKSThetaRSlide (R R' S S' : B) :
    ((𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S))) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≅ (𝟙 R ⊗ₘ assoc R' S' S) ≫ ((𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ hexRTgt R' S' S) ≫ (𝟙 R ⊗ₘ assocInv S' S R')) :=
  (cyclicShiftKillThetaROpenRV R R' S S').symm ≪≫ whiskerLeftIso (𝟙 R ⊗ₘ assoc R' S' S) (cyclicShiftSlideVPrep R R' S S')

/-- Pair 4's LHS (PB'Θ, for RB): the un-kill's closing of `R ⊗ b_{V,R'}` (`K_R`'s cells (4)⁻¹, (3)⁻¹, (1)⁻¹ — `(cyclicShiftKillThetaROpenCore)⁻¹`) under
`(R ⊗ a•_{S',S,R'}) ◁ − ▷ (a•_{R,R',V} ⊙ (b_{R,R'} ⊗ V) ⊙ a•_{W,S',S})`, then `blockStrandNestedRest R S' S R'` (R2, R3 = `pentRev R R' S' S`⁻¹, R4 =
`tensorLeftIso₃₃ R (hexS S' S R')`, R5). The hexagons `(tensorLeftIso₃₃ R (hexS S' S R'))⁻¹` and R4 cancel; the frames are the un-kill's units (3)⁻¹, (1)⁻¹,
R2, R3, R5 (DESIGN57 §7.5.D''Θ, pair 4; the twin of `cyclicShiftPBLHS`). -/
def cyclicShiftThetaPBpLHS (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≫ (assocInv R R' (S' ⊗ S)) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (assocInv (R' ⊗ R) S' S) ≅ blockStrandWord R S' S R' :=
  whiskerLeftIso (𝟙 R ⊗ₘ assocInv S' S R') (whiskerRightIso (cyclicShiftKillThetaROpenCore R R' S S').symm ((assocInv R R' (S' ⊗ S)) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (assocInv (R' ⊗ R) S' S))) ≪≫
    blockStrandNestedRest R S' S R'

/-- `X_Θ`'s tail with pair 5's cut, pair 4's LHS and the right cells as single cells. -/
def cyclicShiftMiddleTailΘ₃ (R R' S S' : B) :
    cyclicShiftMid S S' R R' ≅ cyclicShiftOpenWord₅Θ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (braidNat (𝟙 R) (assocInv S' S R')).symm (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (cyclicShiftKillThetaRRest₂ R R' S S').symm ((braid R ((S' ⊗ S) ⊗ R')) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) (whiskerRightIso (cyclicShiftKSThetaRSlide R R' S S') ((braid R ((S' ⊗ S) ⊗ R')) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≫ (𝟙 R ⊗ₘ assoc R' S' S))) (cyclicShiftThetaTailRight₂ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaPBpLHS R R' S S') ((assoc (R' ⊗ R) S' S) ≫ (blockBraidFront R' R S' S ≫ blockBraidHalfL R' R S' S ≫ blockBraidBack R' R S' S))) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ blockStrandWord R S' S R' ≫ (assoc (R' ⊗ R) S' S))
      (whiskerLeftIso (blockBraidFront R' R S' S) (whiskerRightIso (blockBraidHalfLToWordL R' R S' S) (blockBraidBack R' R S' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- S2.3Θ: the un-kill's closing of `R ⊗ b_{V,R'}` passes the right cells (one interchange, `whiskerIso_exchange_left_right`): pair 5's cut becomes
adjacent to slide_V's preparation and pair 4's LHS adjacent to `blockStrandNestedRest`. -/
theorem middleΘ_tail₃ (R R' S S' : B) : cyclicShiftMiddleTailΘ₂ R R' S S' = cyclicShiftMiddleTailΘ₃ R R' S S' := by
  rw [middleΘ_tail₂_regroup, ← whiskerIso_exchange_left_right]
  unfold cyclicShiftMiddleTailΘ₃ cyclicShiftKSThetaRSlide cyclicShiftThetaPBpLHS cyclicShiftThetaTailRight cyclicShiftThetaTailRight₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `X_Θ⁹`: `X_Θ⁸` with the tail regrouped — pair 5's cut and pair 4's LHS as single cells. -/
def cyclicShiftMiddleΘ₉ (R R' S S' : B) : cyclicShiftOpenWord₀Θ R R' S S' ≅ cyclicShiftOpenWord₅Θ R R' S S' :=
  cyclicShiftMiddleHeadΘ₉ R R' S S' ≪≫ cyclicShiftMiddleTailΘ₃ R R' S S'

/-- `X_Θ⁸ = X_Θ⁹`. -/
theorem middleΘ_eq₉ (R R' S S' : B) : cyclicShiftMiddleΘ₈ R R' S S' = cyclicShiftMiddleΘ₉ R R' S S' := by
  unfold cyclicShiftMiddleΘ₈ cyclicShiftMiddleΘ₉
  rw [middleΘ_tail₃]

end BraidedMonoidalBicategory
end Cattrace
