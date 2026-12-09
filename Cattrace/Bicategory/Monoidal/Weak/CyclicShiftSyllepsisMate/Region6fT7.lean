import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT6

/-!
# Region 6f, Θ-half, Stage 2, move S2.1Θ — `K_L`'s opening block split off and brought before `Φ_Θ`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; CS's DESIGN57.md §7.5.D''Θ, the Θ-half's Stage 2; the twin of CS's
Region6f3b). The strand-level kill `cyclicShiftKillThetaL : (R ⊗ b_{S',Q}) ⊙ (R ⊗ b_{Q,S'}) ≅ 𝟙` (`Q = S ⊗ R'`, Region6d) opens its first letter with cells
(1), (3), (4) — the units `(R ⊗ a_{S,R',S'}) ⊙ (R ⊗ a•_{S,R',S'})` and `(R ⊗ a•_{S',S,R'}) ⊙ (R ⊗ a_{S',S,R'})` and `tensorLeftIso₃₃ R (hexR S' S R')` — before
anything touches `R ⊗ b_{Q,S'}`. That opening block (`cyclicShiftKillThetaLOpenCore`, on the one letter `R ⊗ b_{S',Q}`) is FBΘ's partner of the second-stage
re-closing of `f'` (pair 3); in `Y_Θ` it sits at the end of `Θ_L'`'s rest, after L3 and L4 (slide_Q at strand level, inverted), which act on the letters after
`R ⊗ b_{S',Q}`. Two interchanges (cell (2) past (3), (4); the opening block past `Φ_Θ`) put it right after the f'-cells.

* `cyclicShiftKillThetaLOpenCore`, `cyclicShiftKillThetaLRest`, `killThetaL_split` (two pinned `whisker_exchange`s: cell (2) past (3), then past (4));
* `cyclicShiftThetaLCoreΦ` (L3, L4⁻¹ with the common whisker `a_{R,S',Q} ⊙ (R ⊗ b_{S',Q})` stripped), `thetaLRest₂_regroup` (coherence);
* `cyclicShiftKillThetaLOpen` (the block on `a_{R,S',Q} ⊙ hexSTgt R S' Q`), `cyclicShiftThetaLRest₃`, `thetaLRest₂_eq₃` (one pinned `whisker_exchange`).

Lean lesson: the `𝟙 (word)` opening a `⊗≫` calc form must carry the goal's own parenthesization of the word (`(a ≫ h) ≫ rest`, not `a ≫ h ≫ rest`): the two are
not definitionally equal 1-cells, and the calc step then fails to unify with the goal.

Mirror (BB): the same split and exchanges at the mirrored letters; M-half (CS): Region6f3b.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `K_L`'s opening of the letter `R ⊗ b_{S',Q}` (`Q = S ⊗ R'`): the unit `(R ⊗ a_{S,R',S'}) ⊙ (R ⊗ a•_{S,R',S'})` inserted after, the unit
`(R ⊗ a•_{S',S,R'}) ⊙ (R ⊗ a_{S',S,R'})` inserted before, then `R ⊗ R_{S',S,R'}` opens `(R ⊗ a) ⊙ (R ⊗ b_{S',Q}) ⊙ (R ⊗ a)` (cells (1), (3), (4) of
`cyclicShiftKillThetaL`; the twin of `cyclicShiftKillLOpenCore`). -/
def cyclicShiftKillThetaLOpenCore (R R' S S' : B) :
    (𝟙 R ⊗ₘ braid S' (S ⊗ R')) ≅
      (𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) ≫
        (𝟙 R ⊗ₘ assocInv S R' S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ braid S' (S ⊗ R')) (whiskerLeftEquivCounit R (assocUnit S R' S').symm).symm ≪⊗≫
    whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S' S R')).symm
      ((𝟙 R ⊗ₘ braid S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ assocInv S R' S')) ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ assocInv S' S R')
      (whiskerRightIso (tensorLeftIso₃₃ R (hexR S' S R')) (𝟙 R ⊗ₘ assocInv S R' S')) ≪⊗≫
    Iso.refl _

/-- `K_L` after the opening of `R ⊗ b_{S',Q}`: the unit at the end, `R ⊗ S_{S,R',S'}` opens `R ⊗ b_{Q,S'}`, the four strand-level cells kill, the unit
closes (cells (2), (5), (6), (7) of `cyclicShiftKillThetaL`; the twin of `cyclicShiftKillLRest`). -/
def cyclicShiftKillThetaLRest (R R' S S' : B) :
    ((𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) ≫
        (𝟙 R ⊗ₘ assocInv S R' S')) ≫ (𝟙 R ⊗ₘ braid (S ⊗ R') S') ≅ 𝟙 (R ⊗ (S' ⊗ (S ⊗ R'))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) ≫
        (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ braid (S ⊗ R') S'))
      (whiskerLeftEquivCounit R (assocCounit S' S R')).symm ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')))
      (whiskerRightIso (tensorLeftIso₃₃ R (hexS S R' S')) (𝟙 R ⊗ₘ assoc S' S R')) ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ assocInv S' S R')
      (whiskerRightIso (syllepsisHexRStrandsW R S' S R') (𝟙 R ⊗ₘ assoc S' S R')) ≪⊗≫
    whiskerLeftEquivCounit R (assocCounit S' S R') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- The split: cell (2) of `cyclicShiftKillThetaL` (the unit at the end) commutes past cells (3) and (4) (disjoint letters). -/
theorem killThetaL_split (R R' S S' : B) :
    cyclicShiftKillThetaL R R' S S' =
      whiskerRightIso (cyclicShiftKillThetaLOpenCore R R' S S') (𝟙 R ⊗ₘ braid (S ⊗ R') S') ≪⊗≫ cyclicShiftKillThetaLRest R R' S S' := by
  ext
  simp only [cyclicShiftKillThetaL, cyclicShiftKillThetaLOpenCore, cyclicShiftKillThetaLRest, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 ((𝟙 R ⊗ₘ braid S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ braid (S ⊗ R') S')) ⊗≫
        (𝟙 R ⊗ₘ braid S' (S ⊗ R')) ◁ ((whiskerLeftEquivCounit R (assocUnit S R' S').symm).inv ▷ (𝟙 R ⊗ₘ braid (S ⊗ R') S')) ⊗≫
        (((𝟙 (R ⊗ (S' ⊗ (S ⊗ R')))) ≫ ((𝟙 R ⊗ₘ braid S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ assocInv S R' S'))) ◁ ((𝟙 R ⊗ₘ braid (S ⊗ R') S') ◁ (whiskerLeftEquivCounit R (assocCounit S' S R')).inv) ≫ ((whiskerLeftEquivCounit R (assocCounit S' S R')).inv ▷ ((𝟙 R ⊗ₘ braid S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ assocInv S R' S'))) ▷ ((𝟙 R ⊗ₘ braid (S ⊗ R') S') ≫ ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ assoc S' S R')))) ⊗≫
        (𝟙 R ⊗ₘ assocInv S' S R') ◁ ((tensorLeftIso₃₃ R (hexR S' S R')).hom ▷ ((𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ braid (S ⊗ R') S') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ assoc S' S R'))) ⊗≫
        ((𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')))) ◁ ((tensorLeftIso₃₃ R (hexS S R' S')).hom ▷ (𝟙 R ⊗ₘ assoc S' S R')) ⊗≫
        (𝟙 R ⊗ₘ assocInv S' S R') ◁ ((syllepsisHexRStrandsW R S' S R').hom ▷ (𝟙 R ⊗ₘ assoc S' S R')) ⊗≫
        (whiskerLeftEquivCounit R (assocCounit S' S R')).hom ⊗≫ 𝟙 (𝟙 (R ⊗ (S' ⊗ (S ⊗ R')))) := by
        bicategory
    _ = 𝟙 ((𝟙 R ⊗ₘ braid S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ braid (S ⊗ R') S')) ⊗≫
        (𝟙 R ⊗ₘ braid S' (S ⊗ R')) ◁ ((whiskerLeftEquivCounit R (assocUnit S R' S').symm).inv ▷ (𝟙 R ⊗ₘ braid (S ⊗ R') S')) ⊗≫
        (((whiskerLeftEquivCounit R (assocCounit S' S R')).inv ▷ ((𝟙 R ⊗ₘ braid S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ assocInv S R' S'))) ▷ ((𝟙 R ⊗ₘ braid (S ⊗ R') S') ≫ 𝟙 (R ⊗ (S' ⊗ (S ⊗ R')))) ≫ (((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ assoc S' S R')) ≫ ((𝟙 R ⊗ₘ braid S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ assocInv S R' S'))) ◁ ((𝟙 R ⊗ₘ braid (S ⊗ R') S') ◁ (whiskerLeftEquivCounit R (assocCounit S' S R')).inv)) ⊗≫
        (𝟙 R ⊗ₘ assocInv S' S R') ◁ ((tensorLeftIso₃₃ R (hexR S' S R')).hom ▷ ((𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ braid (S ⊗ R') S') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ assoc S' S R'))) ⊗≫
        ((𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')))) ◁ ((tensorLeftIso₃₃ R (hexS S R' S')).hom ▷ (𝟙 R ⊗ₘ assoc S' S R')) ⊗≫
        (𝟙 R ⊗ₘ assocInv S' S R') ◁ ((syllepsisHexRStrandsW R S' S R').hom ▷ (𝟙 R ⊗ₘ assoc S' S R')) ⊗≫
        (whiskerLeftEquivCounit R (assocCounit S' S R')).hom ⊗≫ 𝟙 (𝟙 (R ⊗ (S' ⊗ (S ⊗ R')))) := by
        rw [whisker_exchange]
    _ = 𝟙 ((𝟙 R ⊗ₘ braid S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ braid (S ⊗ R') S')) ⊗≫
        (𝟙 R ⊗ₘ braid S' (S ⊗ R')) ◁ ((whiskerLeftEquivCounit R (assocUnit S R' S').symm).inv ▷ (𝟙 R ⊗ₘ braid (S ⊗ R') S')) ⊗≫
        ((whiskerLeftEquivCounit R (assocCounit S' S R')).inv ▷ ((𝟙 R ⊗ₘ braid S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ assocInv S R' S'))) ▷ (𝟙 R ⊗ₘ braid (S ⊗ R') S') ⊗≫
        (((𝟙 R ⊗ₘ assocInv S' S R') ≫ (((𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ braid S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assoc S R' S')) ≫ (𝟙 R ⊗ₘ assocInv S R' S'))) ◁ ((𝟙 R ⊗ₘ braid (S ⊗ R') S') ◁ (whiskerLeftEquivCounit R (assocCounit S' S R')).inv) ≫ ((𝟙 R ⊗ₘ assocInv S' S R') ◁ ((tensorLeftIso₃₃ R (hexR S' S R')).hom ▷ (𝟙 R ⊗ₘ assocInv S R' S'))) ▷ ((𝟙 R ⊗ₘ braid (S ⊗ R') S') ≫ ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ assoc S' S R')))) ⊗≫
        ((𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')))) ◁ ((tensorLeftIso₃₃ R (hexS S R' S')).hom ▷ (𝟙 R ⊗ₘ assoc S' S R')) ⊗≫
        (𝟙 R ⊗ₘ assocInv S' S R') ◁ ((syllepsisHexRStrandsW R S' S R').hom ▷ (𝟙 R ⊗ₘ assoc S' S R')) ⊗≫
        (whiskerLeftEquivCounit R (assocCounit S' S R')).hom ⊗≫ 𝟙 (𝟙 (R ⊗ (S' ⊗ (S ⊗ R')))) := by
        bicategory
    _ = 𝟙 ((𝟙 R ⊗ₘ braid S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ braid (S ⊗ R') S')) ⊗≫
        (𝟙 R ⊗ₘ braid S' (S ⊗ R')) ◁ ((whiskerLeftEquivCounit R (assocUnit S R' S').symm).inv ▷ (𝟙 R ⊗ₘ braid (S ⊗ R') S')) ⊗≫
        ((whiskerLeftEquivCounit R (assocCounit S' S R')).inv ▷ ((𝟙 R ⊗ₘ braid S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ assocInv S R' S'))) ▷ (𝟙 R ⊗ₘ braid (S ⊗ R') S') ⊗≫
        (((𝟙 R ⊗ₘ assocInv S' S R') ◁ ((tensorLeftIso₃₃ R (hexR S' S R')).hom ▷ (𝟙 R ⊗ₘ assocInv S R' S'))) ▷ ((𝟙 R ⊗ₘ braid (S ⊗ R') S') ≫ 𝟙 (R ⊗ (S' ⊗ (S ⊗ R')))) ≫ ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) ≫ (𝟙 R ⊗ₘ assocInv S R' S'))) ◁ ((𝟙 R ⊗ₘ braid (S ⊗ R') S') ◁ (whiskerLeftEquivCounit R (assocCounit S' S R')).inv)) ⊗≫
        ((𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')))) ◁ ((tensorLeftIso₃₃ R (hexS S R' S')).hom ▷ (𝟙 R ⊗ₘ assoc S' S R')) ⊗≫
        (𝟙 R ⊗ₘ assocInv S' S R') ◁ ((syllepsisHexRStrandsW R S' S R').hom ▷ (𝟙 R ⊗ₘ assoc S' S R')) ⊗≫
        (whiskerLeftEquivCounit R (assocCounit S' S R')).hom ⊗≫ 𝟙 (𝟙 (R ⊗ (S' ⊗ (S ⊗ R')))) := by
        rw [whisker_exchange]
    _ = _ := by bicategory

/-- `Θ_L'`'s rest without the kill and without the common left whisker `a_{R,S',Q} ⊙ (R ⊗ b_{S',Q})`: L3 (`R⁻¹_{R,Q,S'}` and its two cancellations) and
L4 at strand level (slide_Q inverted). The twin of `cyclicShiftLambdaLCoreΦ`. -/
def cyclicShiftThetaLCoreΦ (R R' S S' : B) :
    (assocInv R (S ⊗ R') S' ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≅
      ((𝟙 R ⊗ₘ braid (S ⊗ R') S') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ R') S')
      (whiskerRightIso (hexR R (S ⊗ R') S').symm
        (assocInv (S ⊗ R') S' R ≫ (braid (S ⊗ R') S' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (assocCounit R (S ⊗ R') S')
      (braid R ((S ⊗ R') ⊗ S') ≫ assoc (S ⊗ R') S' R ≫ assocInv (S ⊗ R') S' R ≫ (braid (S ⊗ R') S' ⊗ₘ 𝟙 R) ≫
        (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (braid R ((S ⊗ R') ⊗ S'))
      (whiskerRightIso (assocUnit (S ⊗ R') S' R).symm ((braid (S ⊗ R') S' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaSlideQHex R R' S S').symm ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- `Θ_L'`'s rest is `Φ_Θ` under the common whisker `a_{R,S',Q} ⊙ (R ⊗ b_{S',Q})`, then the kill (coherence). -/
theorem thetaLRest₂_regroup (R R' S S' : B) :
    cyclicShiftThetaLRest₂ R R' S S' =
      Iso.refl _ ≪⊗≫ whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ braid S' (S ⊗ R'))) (cyclicShiftThetaLCoreΦ R R' S S') ≪⊗≫
        whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftKillThetaL R R' S S') (braid R (S' ⊗ (S ⊗ R')) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
        Iso.refl _ := by
  ext
  simp only [cyclicShiftThetaLRest₂, cyclicShiftThetaLCoreΦ, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `K_L`'s opening block on the letter `R ⊗ b_{S',Q}` of `a_{R,S',Q} ⊙ hexSTgt R S' Q`: `a ◁ cyclicShiftKillThetaLOpenCore ▷ (a•_{R,Q,S'} ⊙ (b_{R,Q} ⊗ S'))`.
The last cell of FBΘ's LHS (the twin of `cyclicShiftKillLOpen`). -/
def cyclicShiftKillThetaLOpen (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ hexSTgt R S' (S ⊗ R') ≅
      assoc R S' (S ⊗ R') ≫ ((𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) ≫ assocInv R (S ⊗ R') S' ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') :=
  whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftKillThetaLOpenCore R R' S S') (assocInv R (S ⊗ R') S' ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S')))

/-- `Θ_L'`'s rest after `K_L`'s opening block: `Φ_Θ` under the opened whisker, then the kill's rest. -/
def cyclicShiftThetaLRest₃ (R R' S S' : B) :
    (assoc R S' (S ⊗ R') ≫ ((𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) ≫ assocInv R (S ⊗ R') S' ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S')) ≫ (assoc (S ⊗ R') R S' ≫ hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≅
      cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ ((𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) ≫ (𝟙 R ⊗ₘ assocInv S R' S'))) (cyclicShiftThetaLCoreΦ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftKillThetaLRest R R' S S') (braid R (S' ⊗ (S ⊗ R')) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _


set_option maxHeartbeats 1000000 in
/-- `Θ_L'`'s rest is `K_L`'s opening block first (one interchange of `cyclicShiftKillThetaLOpenCore`, on `R ⊗ b_{S',Q}`, with `Φ_Θ`, on the letters after it). -/
theorem thetaLRest₂_eq₃ (R R' S S' : B) :
    cyclicShiftThetaLRest₂ R R' S S' =
      Iso.refl _ ≪⊗≫ whiskerRightIso (cyclicShiftKillThetaLOpen R R' S S') (assoc (S ⊗ R') R S' ≫ hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫ cyclicShiftThetaLRest₃ R R' S S' := by
  rw [thetaLRest₂_regroup, killThetaL_split]
  ext
  simp only [cyclicShiftKillThetaLOpen, cyclicShiftThetaLRest₃, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  calc _ = 𝟙 ((assoc R S' (S ⊗ R') ≫ hexSTgt R S' (S ⊗ R')) ≫ (assoc (S ⊗ R') R S' ≫ hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ⊗≫
        assoc R S' (S ⊗ R') ◁ ((𝟙 R ⊗ₘ braid S' (S ⊗ R')) ◁ (cyclicShiftThetaLCoreΦ R R' S S').hom ≫ (cyclicShiftKillThetaLOpenCore R R' S S').hom ▷ ((𝟙 R ⊗ₘ braid (S ⊗ R') S') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ⊗≫
        assoc R S' (S ⊗ R') ◁ ((cyclicShiftKillThetaLRest R R' S S').hom ▷ (braid R (S' ⊗ (S ⊗ R')) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ⊗≫ 𝟙 (cyclicShiftMid S S' R R') := by
        bicategory
    _ = 𝟙 ((assoc R S' (S ⊗ R') ≫ hexSTgt R S' (S ⊗ R')) ≫ (assoc (S ⊗ R') R S' ≫ hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ⊗≫
        assoc R S' (S ⊗ R') ◁ ((cyclicShiftKillThetaLOpenCore R R' S S').hom ▷ (assocInv R (S ⊗ R') S' ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≫ ((𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) ◁ (cyclicShiftThetaLCoreΦ R R' S S').hom) ⊗≫
        assoc R S' (S ⊗ R') ◁ ((cyclicShiftKillThetaLRest R R' S S').hom ▷ (braid R (S' ⊗ (S ⊗ R')) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ⊗≫ 𝟙 (cyclicShiftMid S S' R R') := by
        rw [whisker_exchange (cyclicShiftKillThetaLOpenCore R R' S S').hom (cyclicShiftThetaLCoreΦ R R' S S').hom]
    _ = _ := by bicategory

end BraidedMonoidalBicategory
end Cattrace
