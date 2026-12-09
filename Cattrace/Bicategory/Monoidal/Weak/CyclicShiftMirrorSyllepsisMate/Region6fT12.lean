import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT10
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT11
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f3d2

/-!
# Region 6f of the MIRROR mate identity, Θᵐ-half, Stage 2, move S2.3Θᵐ — `Xᵐ_Θ`'s tail regrouped: pair 5's cut, pair 4's LHS `cyclicShiftMirrorThetaPBpLHS`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CR's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT12` (md5 67a7b72f; generator `gen_region6fT12_mirror.py`; the Θᵐ twin of BB's Region6f3eᵐ).
`Xᵐ_Θ`'s tail (`cyclicShiftMirrorMiddleTailΘ₂`, Region6fT6ᵐ) reads: R8ᵐ⁻¹, the un-kill (`cyclicShiftMirrorKillThetaR` inverted), slide_Vᵐ at strand level, R5ᵐ inverted,
B4ᵐ's cells, `η_{S,S',Wᵐ}`, `strandBlockNestedRest R' S S' R`, `g'ᵐ`'s second stage (`blockBraidHalfRToWordR S S' R R'`). With the splits of Region6fT11ᵐ the un-kill is
`(cyclicShiftMirrorKillThetaRRest)⁻¹ ; (cyclicShiftMirrorKillThetaROpenCore)⁻¹ ▷ …`: cells (7)⁻¹, (6)⁻¹, then (5)⁻¹, (2)⁻¹ (closing `b_{Vᵐ,R'} ⊗ R`), then (4)⁻¹, (3)⁻¹, (1)⁻¹
(closing `b_{R',Vᵐ} ⊗ R`). Everything from slide_Vᵐ's preparation to `η_{S,S',Wᵐ}` acts on the letters RIGHT of the `b_{R',Vᵐ} ⊗ R` block (`cyclicShiftMirrorThetaTailRight`);
ONE interchange moves the closing of `b_{R',Vᵐ} ⊗ R` past them, to `strandBlockNestedRest`: pair 5's cut becomes adjacent (`cyclicShiftMirrorKSThetaRSlide`), and pair 4's
cut `(4)⁻¹ ; (3)⁻¹ ; (1)⁻¹ ; NestedRest` is `cyclicShiftMirrorThetaPBpLHS`, the statement the brick PB'Θᵐ is about.

ASYMMETRY of this module (the B1/B4 ↔ B2/B3 exchange of the mirror, Region6fT6ᵐ): CR's `cyclicShiftThetaB4Units` packages B4's FOUR UNITS; the mirror's B4ᵐ cells are
the two MATES `blockBraidHalfRBackTail S R' R S'`, `blockBraidFrontHalfRHead S R' R S'` (inverted, under `▷ a•_{R,R',Vᵐ}`) and the unit `η⁻¹_{R,R',Vᵐ}` — packaged here as
`cyclicShiftMirrorThetaB4Cells` with CR's statement shape, cut from the landed text of `cyclicShiftMirrorMiddleTailΘ₂`; the regroup unfolds it on both sides.

* `cyclicShiftMirrorKillThetaROpenRV` (cells (2), (5)), `cyclicShiftMirrorKillThetaRRest₂` ((6), (7)), `killThetaRMirrorRest_split` (coherence);
* `cyclicShiftMirrorThetaB4Cells`, `cyclicShiftMirrorThetaTailRight` (the right cells), `middleThetaMirror_tail₂_regroup`;
* `cyclicShiftMirrorThetaTailRight₂`, `cyclicShiftMirrorKSThetaRSlide` (pair 5's cut), **`cyclicShiftMirrorThetaPBpLHS`** (pair 4's LHS);
* `cyclicShiftMirrorMiddleTailΘ₃`, `middleThetaMirror_tail₃ : cyclicShiftMirrorMiddleTailΘ₂ = cyclicShiftMirrorMiddleTailΘ₃` (the interchange); `cyclicShiftMirrorMiddleΘ₉ :=
  cyclicShiftMirrorMiddleHeadΘ₉ ≪≫ cyclicShiftMirrorMiddleTailΘ₃`, `middleThetaMirror_eq₉ : cyclicShiftMirrorMiddleΘ₈ = cyclicShiftMirrorMiddleΘ₉` — PROVED.

Dictionary of this module: as Region6fT11ᵐ (the two-way slot swap, the V-side letters), the g'ᵐ-letters at `Vᵐ` (`hexSTgt R' R V ↦ hexRTgt Vᵐ R R'`, `assoc V R' R ↦
assocInv R R' Vᵐ`, `b_{R,R'} ⊗ V ↦ Vᵐ ⊗ b_{R',R}`) and the B4 surgery above.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `K_Rᵐ`'s cells (2) and (5) on the letters `(a•_{S,S',R'} ⊗ R) ⊙ (b_{Vᵐ,R'} ⊗ R)` (`Vᵐ = S ⊗ S'`): the unit `(a_{R',S,S'} ⊙ a•_{R',S,S'}) ⊗ R` inserted after, then
`S_{S,S',R'} ⊗ R` opens `(a• ⊗ R) ⊙ (b_{Vᵐ,R'} ⊗ R) ⊙ (a• ⊗ R)`. Inverted: the un-kill's closing of `b_{Vᵐ,R'} ⊗ R` — pair 5's cell. -/
def cyclicShiftMirrorKillThetaROpenRV (R R' S S' : B) :
    (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ (braid (S ⊗ S') R' ⊗ₘ 𝟙 R) ≅ (((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ ((braid S R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R)) ≫ (assoc R' S S' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ (braid (S ⊗ S') R' ⊗ₘ 𝟙 R)) (whiskerRightEquivCounit (assocCounit R' S S') R).symm ≪⊗≫
    whiskerRightIso (tensorRightIso₃₃ (hexS S S' R') R) (assoc R' S S' ⊗ₘ 𝟙 R) ≪⊗≫
    Iso.refl _

/-- `K_Rᵐ`'s cells (6), (7): the four strand-level cancellations and the closing unit. -/
def cyclicShiftMirrorKillThetaRRest₂ (R R' S S' : B) :
    ((assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≫ ((((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ ((braid S R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R)) ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) ≅ 𝟙 ((R' ⊗ (S ⊗ S')) ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' S S' ⊗ₘ 𝟙 R) (whiskerRightIso (syllepsisHexRStrandsWR R' S S' R) (assoc R' S S' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightEquivCounit (assocCounit R' S S') R ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- `K_Rᵐ`'s rest is cells (2), (5) on `(a•_{S,S',R'} ⊗ R) ⊙ (b_{Vᵐ,R'} ⊗ R)`, then cells (6), (7) (coherence). -/
theorem killThetaRMirrorRest_split (R R' S S' : B) :
    cyclicShiftMirrorKillThetaRRest R R' S S' =
      Iso.refl _ ≪⊗≫ whiskerLeftIso ((assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) (cyclicShiftMirrorKillThetaROpenRV R R' S S') ≪⊗≫
        cyclicShiftMirrorKillThetaRRest₂ R R' S S' ≪⊗≫ Iso.refl _ := by
  ext
  simp only [cyclicShiftMirrorKillThetaRRest, cyclicShiftMirrorKillThetaROpenRV, cyclicShiftMirrorKillThetaRRest₂, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- B4ᵐ's cells of `Xᵐ_Θ`'s tail (S1.4Θᵐ, Region6fT6ᵐ), on the g'ᵐ-letters `a•_{Vᵐ,R,R'} ⊙ hexRTgt Vᵐ R R' ⊙ a•_{R,R',Vᵐ}`: the two mates `blockBraidHalfRBackTail S R' R S'`,
`blockBraidFrontHalfRHead S R' R S'` inverted (CR's B1 pattern at `(S, R', R, S')`) under `▷ a•_{R,R',Vᵐ}`, then the unit `η⁻¹_{R,R',Vᵐ}` — to `Front' ⊙ HalfR' ⊙ Back'`.
The mirror's counterpart of CR's `cyclicShiftThetaB4Units` (B4's FOUR UNITS): on the Θ side the mirror has the mates where the lower chain has units (the B1/B4 ↔ B2/B3
exchange of the mirror); the statement shape is CR's. Cut from the landed text of `cyclicShiftMirrorMiddleTailΘ₂`. -/
def cyclicShiftMirrorThetaB4Cells (R R' S S' : B) :
    (assocInv (S ⊗ S') R R' ≫ hexRTgt (S ⊗ S') R R') ≫ (assocInv R R' (S ⊗ S')) ≅ (blockBraidFront S S' R R' ≫ blockBraidHalfR S S' R R' ≫ blockBraidBack S S' R R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso
      (Iso.refl (assocInv (S ⊗ S') R R' ≫ (braid (S ⊗ S') R ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R')) ≪⊗≫ (whiskerLeftIso (assocInv (S ⊗ S') R R' ≫ hexRTgt (S ⊗ S') R R') (blockBraidHalfRBackTail S R' R S')).symm ≪⊗≫ (whiskerRightIso (blockBraidFrontHalfRHead S R' R S') (hexRTgt (S ⊗ S') R R' ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ blockBraidBack S S' R R' ≫ assoc R R' (S ⊗ S'))).symm ≪⊗≫
        Iso.refl ((blockBraidFront S S' R R' ≫ blockBraidHalfR S S' R R' ≫ blockBraidBack S S' R R') ≫ assoc R R' (S ⊗ S')))
      (assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (blockBraidFront S S' R R' ≫ blockBraidHalfR S S' R R' ≫ blockBraidBack S S' R R') (assocUnit R R' (S ⊗ S')).symm ≪⊗≫
    Iso.refl _

/-- The cells of `Xᵐ_Θ`'s tail on the letters RIGHT of the un-kill's block `b_{R',Vᵐ} ⊗ R`, from `b_{Vᵐ,R'} ⊗ R` on: slide_Vᵐ's preparation (pair 5's cell), the rest
of slide_Vᵐ's hex form (its letter slides and its tail — pair 6's cell), R5ᵐ inverted (`S_{Vᵐ,R',R}` with its two cancellations), B4ᵐ's cells, `η_{S,S',Wᵐ}`.
The Θᵐ twin of `cyclicShiftMirrorRCoreSuffix`; the mirror of CR's `cyclicShiftThetaTailRight`. -/
def cyclicShiftMirrorThetaTailRight (R R' S S' : B) :
    (braid (S ⊗ S') R' ⊗ₘ 𝟙 R) ≫ (braid (R' ⊗ (S ⊗ S')) R) ≫ (assocInv R R' (S ⊗ S')) ≅ (assoc (S ⊗ S') R' R) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ (assoc S S' (R ⊗ R')) ≫ (assocInv S S' (R ⊗ R')) ≫ (blockBraidFront S S' R R' ≫ blockBraidHalfR S S' R R' ≫ blockBraidBack S S' R R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorSlideVPrep R R' S S') ((braid (R' ⊗ (S ⊗ S')) R) ≫ (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorSlideVHexRest R R' S S') (assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (braid ((S ⊗ S') ⊗ R') R) (whiskerRightIso (assocCounit R (S ⊗ S') R').symm ((𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ (assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerRightIso (assocUnit (S ⊗ S') R' R) ((braid ((S ⊗ S') ⊗ R') R) ≫ assocInv R (S ⊗ S') R' ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ S') R' R) (whiskerRightIso (hexS (S ⊗ S') R' R) (assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ (assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso ((assoc (S ⊗ S') R' R) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) (cyclicShiftMirrorThetaB4Cells R R' S S') ≪⊗≫
    whiskerLeftIso ((assoc (S ⊗ S') R' R) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) (whiskerRightIso (assocUnit S S' (R ⊗ R')) (blockBraidFront S S' R R' ≫ blockBraidHalfR S S' R R' ≫ blockBraidBack S S' R R')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- `Xᵐ_Θ`'s tail regrouped: R8ᵐ⁻¹, the un-kill's cells (7)⁻¹, (6)⁻¹, then (5)⁻¹, (2)⁻¹ (pair 5's closing of `b_{Vᵐ,R'} ⊗ R`), then the un-kill's closing of
`b_{R',Vᵐ} ⊗ R` (cells (4)⁻¹, (3)⁻¹, (1)⁻¹ — pair 4's) followed by the right cells, then `strandBlockNestedRest` and `g'ᵐ`'s second stage
(`killThetaRMirror_split`, `killThetaRMirrorRest_split`, `slideVHexMirror_eq_prep`; B4ᵐ's cells unfolded on both sides; coherence). -/
theorem middleThetaMirror_tail₂_regroup (R R' S S' : B) :
    cyclicShiftMirrorMiddleTailΘ₂ R R' S S' =
      Iso.refl _ ≪⊗≫
        whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (braidNat (assoc R' S S') (𝟙 R)).symm (assocInv R R' (S ⊗ S'))) ≪⊗≫
        whiskerLeftIso ((assocInv (R' ⊗ S) S' R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorKillThetaRRest₂ R R' S S').symm ((braid (R' ⊗ (S ⊗ S')) R) ≫ (assocInv R R' (S ⊗ S')))) ≪⊗≫
        whiskerLeftIso ((assocInv (R' ⊗ S) S' R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) (whiskerRightIso (cyclicShiftMirrorKillThetaROpenRV R R' S S').symm ((braid (R' ⊗ (S ⊗ S')) R) ≫ (assocInv R R' (S ⊗ S')))) ≪⊗≫
        whiskerLeftIso ((assocInv (R' ⊗ S) S' R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R))
          (whiskerRightIso (cyclicShiftMirrorKillThetaROpenCore R R' S S').symm ((braid (S ⊗ S') R' ⊗ₘ 𝟙 R) ≫ (braid (R' ⊗ (S ⊗ S')) R) ≫ (assocInv R R' (S ⊗ S'))) ≪≫
            whiskerLeftIso (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) (cyclicShiftMirrorThetaTailRight R R' S S')) ≪⊗≫
        whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (strandBlockNestedRest R' S S' R) ((assocInv S S' (R ⊗ R')) ≫ (blockBraidFront S S' R R' ≫ blockBraidHalfR S S' R R' ≫ blockBraidBack S S' R R'))) ≪⊗≫
        whiskerLeftIso ((assocInv (R' ⊗ S) S' R) ≫ strandBlockWord R' S S' R ≫ (assocInv S S' (R ⊗ R')))
          (whiskerLeftIso (blockBraidFront S S' R R') (whiskerRightIso (blockBraidHalfRToWordR S S' R R') (blockBraidBack S S' R R'))) ≪⊗≫
        Iso.refl _ := by
  unfold cyclicShiftMirrorMiddleTailΘ₂ cyclicShiftMirrorThetaRRest₄ cyclicShiftMirrorThetaTailRight cyclicShiftMirrorThetaB4Cells
  rw [slideVHexMirror_eq_prep, killThetaRMirror_split, killThetaRMirrorRest_split]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The right cells after slide_Vᵐ's preparation: the rest of slide_Vᵐ's hex form, R5ᵐ inverted, B4ᵐ's cells, `η_{S,S',Wᵐ}`. -/
def cyclicShiftMirrorThetaTailRight₂ (R R' S S' : B) :
    ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ (hexSTgt S S' R' ⊗ₘ 𝟙 R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) ≫ (braid (R' ⊗ (S ⊗ S')) R) ≫ (assocInv R R' (S ⊗ S')) ≅ ((assoc (S ⊗ S') R' R) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ (assoc S S' (R ⊗ R')) ≫ (assocInv S S' (R ⊗ R')) ≫ (blockBraidFront S S' R R' ≫ blockBraidHalfR S S' R R' ≫ blockBraidBack S S' R R')) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorSlideVHexRest R R' S S') (assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (braid ((S ⊗ S') ⊗ R') R) (whiskerRightIso (assocCounit R (S ⊗ S') R').symm ((𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ (assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerRightIso (assocUnit (S ⊗ S') R' R) ((braid ((S ⊗ S') ⊗ R') R) ≫ assocInv R (S ⊗ S') R' ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ S') R' R) (whiskerRightIso (hexS (S ⊗ S') R' R) (assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ (assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso ((assoc (S ⊗ S') R' R) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) (cyclicShiftMirrorThetaB4Cells R R' S S') ≪⊗≫
    whiskerLeftIso ((assoc (S ⊗ S') R' R) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) (whiskerRightIso (assocUnit S S' (R ⊗ R')) (blockBraidFront S S' R R' ≫ blockBraidHalfR S S' R R' ≫ blockBraidBack S S' R R')) ≪⊗≫
    Iso.refl _

/-- The slide side of brick KSΘRᵐ (pair 5): the un-kill's closing of `b_{Vᵐ,R'} ⊗ R` (`K_Rᵐ`'s cells (5)⁻¹, (2)⁻¹) followed by slide_Vᵐ's preparation, on the
letters `(hexSTgt S S' R' ⊗ R)[three letters] ⊙ (a_{R',S,S'} ⊗ R)` — to `(a•_{S,S',R'} ⊗ R) ⊙ (a_{S,S',R'} ⊗ R) ⊙ (hexSTgt S S' R' ⊗ R) ⊙ (a_{R',S,S'} ⊗ R)`. -/
def cyclicShiftMirrorKSThetaRSlide (R R' S S' : B) :
    (((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ ((braid S R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R)) ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≅ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ (hexSTgt S S' R' ⊗ₘ 𝟙 R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) :=
  (cyclicShiftMirrorKillThetaROpenRV R R' S S').symm ≪≫ whiskerLeftIso (assocInv S S' R' ⊗ₘ 𝟙 R) (cyclicShiftMirrorSlideVPrep R R' S S')

/-- Pair 4's LHS (PB'Θᵐ): the un-kill's closing of `b_{R',Vᵐ} ⊗ R` (`K_Rᵐ`'s cells (4)⁻¹, (3)⁻¹, (1)⁻¹ — `(cyclicShiftMirrorKillThetaROpenCore)⁻¹`) under
`(a_{R',S,S'} ⊗ R) ◁ − ▷ (a_{Vᵐ,R',R} ⊙ (Vᵐ ⊗ b_{R',R}) ⊙ a_{S,S',Wᵐ})`, then `strandBlockNestedRest R' S S' R`. The brick PB'Θᵐ (the mirror of RB's PB'Θ) is to be stated on
it — the mirror of CR's `cyclicShiftThetaPBpLHS` (the Θᵐ twin of `cyclicShiftMirrorPBLHS`). -/
def cyclicShiftMirrorThetaPBpLHS (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≫ (assoc (S ⊗ S') R' R) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ (assoc S S' (R ⊗ R')) ≅ strandBlockWord R' S S' R :=
  whiskerLeftIso (assoc R' S S' ⊗ₘ 𝟙 R) (whiskerRightIso (cyclicShiftMirrorKillThetaROpenCore R R' S S').symm ((assoc (S ⊗ S') R' R) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ (assoc S S' (R ⊗ R')))) ≪≫
    strandBlockNestedRest R' S S' R

/-- `Xᵐ_Θ`'s tail with pair 5's cut, pair 4's LHS and the right cells as single cells. -/
def cyclicShiftMirrorMiddleTailΘ₃ (R R' S S' : B) :
    cyclicShiftMirrorMid S S' R R' ≅ cyclicShiftMirrorOpenWord₅Θ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (braidNat (assoc R' S S') (𝟙 R)).symm (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((assocInv (R' ⊗ S) S' R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorKillThetaRRest₂ R R' S S').symm ((braid (R' ⊗ (S ⊗ S')) R) ≫ (assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso ((assocInv (R' ⊗ S) S' R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) (whiskerRightIso (cyclicShiftMirrorKSThetaRSlide R R' S S') ((braid (R' ⊗ (S ⊗ S')) R) ≫ (assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso ((assocInv (R' ⊗ S) S' R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) (cyclicShiftMirrorThetaTailRight₂ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (cyclicShiftMirrorThetaPBpLHS R R' S S') ((assocInv S S' (R ⊗ R')) ≫ (blockBraidFront S S' R R' ≫ blockBraidHalfR S S' R R' ≫ blockBraidBack S S' R R'))) ≪⊗≫
    whiskerLeftIso ((assocInv (R' ⊗ S) S' R) ≫ strandBlockWord R' S S' R ≫ (assocInv S S' (R ⊗ R')))
      (whiskerLeftIso (blockBraidFront S S' R R') (whiskerRightIso (blockBraidHalfRToWordR S S' R R') (blockBraidBack S S' R R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- S2.3Θᵐ: the un-kill's closing of `b_{R',Vᵐ} ⊗ R` passes the right cells (one interchange, CS's generic `whiskerIso_exchange_left_right`): pair 5's cut becomes
adjacent to slide_Vᵐ's preparation and pair 4's LHS adjacent to `strandBlockNestedRest`. -/
theorem middleThetaMirror_tail₃ (R R' S S' : B) : cyclicShiftMirrorMiddleTailΘ₂ R R' S S' = cyclicShiftMirrorMiddleTailΘ₃ R R' S S' := by
  rw [middleThetaMirror_tail₂_regroup, ← whiskerIso_exchange_left_right]
  unfold cyclicShiftMirrorMiddleTailΘ₃ cyclicShiftMirrorKSThetaRSlide cyclicShiftMirrorThetaPBpLHS cyclicShiftMirrorThetaTailRight cyclicShiftMirrorThetaTailRight₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `Xᵐ_Θ⁹`: `Xᵐ_Θ⁸` with the tail regrouped — pair 5's cut and pair 4's LHS as single cells. -/
def cyclicShiftMirrorMiddleΘ₉ (R R' S S' : B) : cyclicShiftMirrorOpenWord₀Θ R R' S S' ≅ cyclicShiftMirrorOpenWord₅Θ R R' S S' :=
  cyclicShiftMirrorMiddleHeadΘ₉ R R' S S' ≪≫ cyclicShiftMirrorMiddleTailΘ₃ R R' S S'

/-- `Xᵐ_Θ⁸ = Xᵐ_Θ⁹`. -/
theorem middleThetaMirror_eq₉ (R R' S S' : B) : cyclicShiftMirrorMiddleΘ₈ R R' S S' = cyclicShiftMirrorMiddleΘ₉ R R' S S' := by
  unfold cyclicShiftMirrorMiddleΘ₈ cyclicShiftMirrorMiddleΘ₉
  rw [middleThetaMirror_tail₃]

end BraidedMonoidalBicategory
end Cattrace
