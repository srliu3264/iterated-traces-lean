import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT6

/-!
# Region 6f of the MIRROR mate identity, Θᵐ-half, Stage 2, move S2.1Θᵐ — `K_Lᵐ`'s opening block split off and brought before `Φ_Θᵐ`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CR's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT7` (md5 714ead1d; generator `gen_region6fT7_mirror.py`; the Θᵐ twin of BB's Region6f3bᵐ).
The strand-level kill `cyclicShiftMirrorKillThetaL : (b_{Qᵐ,S'} ⊗ R) ⊙ (b_{S',Qᵐ} ⊗ R) ≅ 𝟙` (`Qᵐ = R' ⊗ S`, Region6dᵐ) opens its first letter with cells (1), (3), (4) —
the units `(a•_{S',R',S} ⊙ a_{S',R',S}) ⊗ R` and `(a_{R',S,S'} ⊙ a•_{R',S,S'}) ⊗ R` and `tensorRightIso₃₃ (hexS R' S S') R` — before anything touches `b_{S',Qᵐ} ⊗ R`.
That opening block (`cyclicShiftMirrorKillThetaLOpenCore`, on the one letter `b_{Qᵐ,S'} ⊗ R`) is FBΘᵐ's partner of the second-stage re-closing of `f'ᵐ`; in `Yᵐ_Θ`
it sits at the end of `Θᵐ_L'`'s rest, after L3 and L4 (slide_Qᵐ at strand level, inverted), which act on the letters after `b_{Qᵐ,S'} ⊗ R`. Two interchanges
(cell (2) past (3), (4); the opening block past `Φ_Θᵐ`) put it right after the f'ᵐ-cells.

* `cyclicShiftMirrorKillThetaLOpenCore`, `cyclicShiftMirrorKillThetaLRest`, `killThetaLMirror_split` (two pinned `whisker_exchange`s);
* `cyclicShiftMirrorThetaLCoreΦ` (L3, L4⁻¹ with the common whisker `a•_{Qᵐ,S',R} ⊙ (b_{Qᵐ,S'} ⊗ R)` stripped), `thetaLMirrorRest₂_regroup` (coherence);
* `cyclicShiftMirrorKillThetaLOpen` (the block on `a•_{Qᵐ,S',R} ⊙ hexRTgt Qᵐ S' R`), `cyclicShiftMirrorThetaLRest₃`, `thetaLMirrorRest₂_eq₃` (one pinned `whisker_exchange`).

Dictionary of this module: the kill letters of Region6dᵐ (`𝟙 R ⊗ₘ x ↦ xᵐ ⊗ₘ 𝟙 R`, `tensorLeftIso₃₃ R (hexR S' S R') ↦ tensorRightIso₃₃ (hexS R' S S') R`,
`whiskerLeftEquivCounit R ε ↦ whiskerRightEquivCounit εᵐ R`), the Θ atoms of Regions 6fT2ᵐ–6fT5ᵐ and the L3/L4 letters of `Θᵐ_L'` (`Q = S ⊗ R' ↦ Qᵐ = R' ⊗ S`);
CR's `cyclicShiftKillThetaL` and `cyclicShiftThetaLRest₂` map onto BB's landed definitions verbatim (`theta_check.py`), so the moves transcribe.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `K_Lᵐ`'s opening of the letter `b_{Qᵐ,S'} ⊗ R` (`Qᵐ = R' ⊗ S`): the unit `(a•_{S',R',S} ⊙ a_{S',R',S}) ⊗ R` inserted after, the unit
`(a_{R',S,S'} ⊙ a•_{R',S,S'}) ⊗ R` inserted before, then `S_{R',S,S'} ⊗ R` opens `(a ⊙ b_{Qᵐ,S'} ⊙ a) ⊗ R` (cells (1), (3), (4) of `cyclicShiftMirrorKillThetaL`;
the mirror of CR's `cyclicShiftKillThetaLOpenCore`). -/
def cyclicShiftMirrorKillThetaLOpenCore (R R' S S' : B) :
    (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≅
      (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ≫
        (assoc S' R' S ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) (whiskerRightEquivCounit (assocCounit S' R' S) R).symm ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (assocUnit R' S S').symm R).symm
      ((braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R' S S' ⊗ₘ 𝟙 R)
      (whiskerRightIso (tensorRightIso₃₃ (hexS R' S S') R) (assoc S' R' S ⊗ₘ 𝟙 R)) ≪⊗≫
    Iso.refl _

/-- `K_Lᵐ` after the opening of `b_{Qᵐ,S'} ⊗ R`: the unit at the end, `R_{S',R',S} ⊗ R` opens `b_{S',Qᵐ} ⊗ R`, the four strand-level cells kill, the unit
closes (cells (2), (5), (6), (7) of `cyclicShiftMirrorKillThetaL`). -/
def cyclicShiftMirrorKillThetaLRest (R R' S S' : B) :
    ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ≫
        (assoc S' R' S ⊗ₘ 𝟙 R)) ≫ (braid S' (R' ⊗ S) ⊗ₘ 𝟙 R) ≅ 𝟙 (((R' ⊗ S) ⊗ S') ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ≫
        (assoc S' R' S ⊗ₘ 𝟙 R) ≫ (braid S' (R' ⊗ S) ⊗ₘ 𝟙 R))
      (whiskerRightEquivCounit (assocUnit R' S S').symm R).symm ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R))
      (whiskerRightIso (tensorRightIso₃₃ (hexR S' R' S) R) (assocInv R' S S' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R' S S' ⊗ₘ 𝟙 R)
      (whiskerRightIso (syllepsisHexSStrandsWR R' S S' R) (assocInv R' S S' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightEquivCounit (assocUnit R' S S').symm R ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- The split: cell (2) of `cyclicShiftMirrorKillThetaL` (the unit at the end) commutes past cells (3) and (4) (disjoint letters; two pinned `whisker_exchange`s). -/
theorem killThetaLMirror_split (R R' S S' : B) :
    cyclicShiftMirrorKillThetaL R R' S S' =
      whiskerRightIso (cyclicShiftMirrorKillThetaLOpenCore R R' S S') (braid S' (R' ⊗ S) ⊗ₘ 𝟙 R) ≪⊗≫ cyclicShiftMirrorKillThetaLRest R R' S S' := by
  ext
  simp only [cyclicShiftMirrorKillThetaL, cyclicShiftMirrorKillThetaLOpenCore, cyclicShiftMirrorKillThetaLRest, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 ((braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≫ (braid S' (R' ⊗ S) ⊗ₘ 𝟙 R)) ⊗≫
        (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ◁ ((whiskerRightEquivCounit (assocCounit S' R' S) R).inv ▷ (braid S' (R' ⊗ S) ⊗ₘ 𝟙 R)) ⊗≫
        (((𝟙 (((R' ⊗ S) ⊗ S') ⊗ R)) ≫ ((braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R))) ◁ ((braid S' (R' ⊗ S) ⊗ₘ 𝟙 R) ◁ (whiskerRightEquivCounit (assocUnit R' S S').symm R).inv) ≫ ((whiskerRightEquivCounit (assocUnit R' S S').symm R).inv ▷ ((braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R))) ▷ ((braid S' (R' ⊗ S) ⊗ₘ 𝟙 R) ≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)))) ⊗≫
        (assoc R' S S' ⊗ₘ 𝟙 R) ◁ ((tensorRightIso₃₃ (hexS R' S S') R).hom ▷ ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ (braid S' (R' ⊗ S) ⊗ₘ 𝟙 R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R))) ⊗≫
        ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R))) ◁ ((tensorRightIso₃₃ (hexR S' R' S) R).hom ▷ (assocInv R' S S' ⊗ₘ 𝟙 R)) ⊗≫
        (assoc R' S S' ⊗ₘ 𝟙 R) ◁ ((syllepsisHexSStrandsWR R' S S' R).hom ▷ (assocInv R' S S' ⊗ₘ 𝟙 R)) ⊗≫
        (whiskerRightEquivCounit (assocUnit R' S S').symm R).hom ⊗≫ 𝟙 (𝟙 (((R' ⊗ S) ⊗ S') ⊗ R)) := by
        bicategory
    _ = 𝟙 ((braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≫ (braid S' (R' ⊗ S) ⊗ₘ 𝟙 R)) ⊗≫
        (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ◁ ((whiskerRightEquivCounit (assocCounit S' R' S) R).inv ▷ (braid S' (R' ⊗ S) ⊗ₘ 𝟙 R)) ⊗≫
        (((whiskerRightEquivCounit (assocUnit R' S S').symm R).inv ▷ ((braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R))) ▷ ((braid S' (R' ⊗ S) ⊗ₘ 𝟙 R) ≫ 𝟙 (((R' ⊗ S) ⊗ S') ⊗ R)) ≫ (((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) ≫ ((braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R))) ◁ ((braid S' (R' ⊗ S) ⊗ₘ 𝟙 R) ◁ (whiskerRightEquivCounit (assocUnit R' S S').symm R).inv)) ⊗≫
        (assoc R' S S' ⊗ₘ 𝟙 R) ◁ ((tensorRightIso₃₃ (hexS R' S S') R).hom ▷ ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ (braid S' (R' ⊗ S) ⊗ₘ 𝟙 R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R))) ⊗≫
        ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R))) ◁ ((tensorRightIso₃₃ (hexR S' R' S) R).hom ▷ (assocInv R' S S' ⊗ₘ 𝟙 R)) ⊗≫
        (assoc R' S S' ⊗ₘ 𝟙 R) ◁ ((syllepsisHexSStrandsWR R' S S' R).hom ▷ (assocInv R' S S' ⊗ₘ 𝟙 R)) ⊗≫
        (whiskerRightEquivCounit (assocUnit R' S S').symm R).hom ⊗≫ 𝟙 (𝟙 (((R' ⊗ S) ⊗ S') ⊗ R)) := by
        rw [whisker_exchange]
    _ = 𝟙 ((braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≫ (braid S' (R' ⊗ S) ⊗ₘ 𝟙 R)) ⊗≫
        (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ◁ ((whiskerRightEquivCounit (assocCounit S' R' S) R).inv ▷ (braid S' (R' ⊗ S) ⊗ₘ 𝟙 R)) ⊗≫
        ((whiskerRightEquivCounit (assocUnit R' S S').symm R).inv ▷ ((braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R))) ▷ (braid S' (R' ⊗ S) ⊗ₘ 𝟙 R) ⊗≫
        (((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R)) ≫ (assoc S' R' S ⊗ₘ 𝟙 R))) ◁ ((braid S' (R' ⊗ S) ⊗ₘ 𝟙 R) ◁ (whiskerRightEquivCounit (assocUnit R' S S').symm R).inv) ≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ◁ ((tensorRightIso₃₃ (hexS R' S S') R).hom ▷ (assoc S' R' S ⊗ₘ 𝟙 R))) ▷ ((braid S' (R' ⊗ S) ⊗ₘ 𝟙 R) ≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)))) ⊗≫
        ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R))) ◁ ((tensorRightIso₃₃ (hexR S' R' S) R).hom ▷ (assocInv R' S S' ⊗ₘ 𝟙 R)) ⊗≫
        (assoc R' S S' ⊗ₘ 𝟙 R) ◁ ((syllepsisHexSStrandsWR R' S S' R).hom ▷ (assocInv R' S S' ⊗ₘ 𝟙 R)) ⊗≫
        (whiskerRightEquivCounit (assocUnit R' S S').symm R).hom ⊗≫ 𝟙 (𝟙 (((R' ⊗ S) ⊗ S') ⊗ R)) := by
        bicategory
    _ = 𝟙 ((braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≫ (braid S' (R' ⊗ S) ⊗ₘ 𝟙 R)) ⊗≫
        (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ◁ ((whiskerRightEquivCounit (assocCounit S' R' S) R).inv ▷ (braid S' (R' ⊗ S) ⊗ₘ 𝟙 R)) ⊗≫
        ((whiskerRightEquivCounit (assocUnit R' S S').symm R).inv ▷ ((braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R))) ▷ (braid S' (R' ⊗ S) ⊗ₘ 𝟙 R) ⊗≫
        (((assoc R' S S' ⊗ₘ 𝟙 R) ◁ ((tensorRightIso₃₃ (hexS R' S S') R).hom ▷ (assoc S' R' S ⊗ₘ 𝟙 R))) ▷ ((braid S' (R' ⊗ S) ⊗ₘ 𝟙 R) ≫ 𝟙 (((R' ⊗ S) ⊗ S') ⊗ R)) ≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ≫ (assoc S' R' S ⊗ₘ 𝟙 R))) ◁ ((braid S' (R' ⊗ S) ⊗ₘ 𝟙 R) ◁ (whiskerRightEquivCounit (assocUnit R' S S').symm R).inv)) ⊗≫
        ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R))) ◁ ((tensorRightIso₃₃ (hexR S' R' S) R).hom ▷ (assocInv R' S S' ⊗ₘ 𝟙 R)) ⊗≫
        (assoc R' S S' ⊗ₘ 𝟙 R) ◁ ((syllepsisHexSStrandsWR R' S S' R).hom ▷ (assocInv R' S S' ⊗ₘ 𝟙 R)) ⊗≫
        (whiskerRightEquivCounit (assocUnit R' S S').symm R).hom ⊗≫ 𝟙 (𝟙 (((R' ⊗ S) ⊗ S') ⊗ R)) := by
        rw [whisker_exchange]
    _ = _ := by bicategory

/-- `Θᵐ_L'`'s rest without the kill and without the common left whisker `a•_{Qᵐ,S',R} ⊙ (b_{Qᵐ,S'} ⊗ R)`: L3 (`S⁻¹_{S',Qᵐ,R}` and its two cancellations) and
L4 at strand level (slide_Qᵐ inverted). The mirror of CR's `cyclicShiftThetaLCoreΦ`. -/
def cyclicShiftMirrorThetaLCoreΦ (R R' S S' : B) :
    (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≅
      ((braid S' (R' ⊗ S) ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S) ⊗ S') R ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' (R' ⊗ S) R)
      (whiskerRightIso (hexS S' (R' ⊗ S) R).symm
        (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ braid S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (assocUnit S' (R' ⊗ S) R).symm
      (braid (S' ⊗ (R' ⊗ S)) R ≫ assocInv R S' (R' ⊗ S) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ braid S' (R' ⊗ S)) ≫
        (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (braid (S' ⊗ (R' ⊗ S)) R)
      (whiskerRightIso (assocCounit R S' (R' ⊗ S)) ((𝟙 R ⊗ₘ braid S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaSlideQHex R R' S S').symm ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- `Θᵐ_L'`'s rest is `Φ_Θᵐ` under the common whisker `a•_{Qᵐ,S',R} ⊙ (b_{Qᵐ,S'} ⊗ R)`, then the kill (coherence). -/
theorem thetaLMirrorRest₂_regroup (R R' S S' : B) :
    cyclicShiftMirrorThetaLRest₂ R R' S S' =
      Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaLCoreΦ R R' S S') ≪⊗≫
        whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (cyclicShiftMirrorKillThetaL R R' S S') (braid ((R' ⊗ S) ⊗ S') R ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
        Iso.refl _ := by
  ext
  simp only [cyclicShiftMirrorThetaLRest₂, cyclicShiftMirrorThetaLCoreΦ, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `K_Lᵐ`'s opening block on the letter `b_{Qᵐ,S'} ⊗ R` of `a•_{Qᵐ,S',R} ⊙ hexRTgt Qᵐ S' R`: `a• ◁ cyclicShiftMirrorKillThetaLOpenCore ▷ (a_{S',Qᵐ,R} ⊙ (S' ⊗ b_{Qᵐ,R}))`.
The last cell of FBΘᵐ's LHS (the mirror of CR's `cyclicShiftKillThetaLOpen`). -/
def cyclicShiftMirrorKillThetaLOpen (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ hexRTgt (R' ⊗ S) S' R ≅
      assocInv (R' ⊗ S) S' R ≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) :=
  whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (cyclicShiftMirrorKillThetaLOpenCore R R' S S') (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R)))

/-- `Θᵐ_L'`'s rest after `K_Lᵐ`'s opening block: `Φ_Θᵐ` under the opened whisker, then the kill's rest. -/
def cyclicShiftMirrorThetaLRest₃ (R R' S S' : B) :
    (assocInv (R' ⊗ S) S' R ≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R)) ≫ (assocInv S' R (R' ⊗ S) ≫ hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≅
      cyclicShiftMirrorMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ≫ (assoc S' R' S ⊗ₘ 𝟙 R))) (cyclicShiftMirrorThetaLCoreΦ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (cyclicShiftMirrorKillThetaLRest R R' S S') (braid ((R' ⊗ S) ⊗ S') R ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _


set_option maxHeartbeats 1000000 in
/-- `Θᵐ_L'`'s rest is `K_Lᵐ`'s opening block first (one interchange of `cyclicShiftMirrorKillThetaLOpenCore`, on `b_{Qᵐ,S'} ⊗ R`, with `Φ_Θᵐ`, on the letters after it). -/
theorem thetaLMirrorRest₂_eq₃ (R R' S S' : B) :
    cyclicShiftMirrorThetaLRest₂ R R' S S' =
      Iso.refl _ ≪⊗≫ whiskerRightIso (cyclicShiftMirrorKillThetaLOpen R R' S S') (assocInv S' R (R' ⊗ S) ≫ hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫ cyclicShiftMirrorThetaLRest₃ R R' S S' := by
  rw [thetaLMirrorRest₂_regroup, killThetaLMirror_split]
  ext
  simp only [cyclicShiftMirrorKillThetaLOpen, cyclicShiftMirrorThetaLRest₃, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  calc _ = 𝟙 ((assocInv (R' ⊗ S) S' R ≫ hexRTgt (R' ⊗ S) S' R) ≫ (assocInv S' R (R' ⊗ S) ≫ hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ⊗≫
        assocInv (R' ⊗ S) S' R ◁ ((braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ◁ (cyclicShiftMirrorThetaLCoreΦ R R' S S').hom ≫ (cyclicShiftMirrorKillThetaLOpenCore R R' S S').hom ▷ ((braid S' (R' ⊗ S) ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S) ⊗ S') R ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ⊗≫
        assocInv (R' ⊗ S) S' R ◁ ((cyclicShiftMirrorKillThetaLRest R R' S S').hom ▷ (braid ((R' ⊗ S) ⊗ S') R ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ⊗≫ 𝟙 (cyclicShiftMirrorMid S S' R R') := by
        bicategory
    _ = 𝟙 ((assocInv (R' ⊗ S) S' R ≫ hexRTgt (R' ⊗ S) S' R) ≫ (assocInv S' R (R' ⊗ S) ≫ hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ⊗≫
        assocInv (R' ⊗ S) S' R ◁ ((cyclicShiftMirrorKillThetaLOpenCore R R' S S').hom ▷ (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) ◁ (cyclicShiftMirrorThetaLCoreΦ R R' S S').hom) ⊗≫
        assocInv (R' ⊗ S) S' R ◁ ((cyclicShiftMirrorKillThetaLRest R R' S S').hom ▷ (braid ((R' ⊗ S) ⊗ S') R ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ⊗≫ 𝟙 (cyclicShiftMirrorMid S S' R R') := by
        rw [whisker_exchange (cyclicShiftMirrorKillThetaLOpenCore R R' S S').hom (cyclicShiftMirrorThetaLCoreΦ R R' S S').hom]
    _ = _ := by bicategory

end BraidedMonoidalBicategory
end Cattrace
