import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3a

/-!
# Region 6f₃b: the M-half, Stage 2, P2.1a — KillL's opening block split off and brought next to `cyclicShiftFPart`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-11-18; DESIGN57.md §7.5.D''', §7.5.D''''). The strand-level kill
`cyclicShiftKillLStrand : (b_{Z,S} ⊗ R') ⊙ (b_{S,Z} ⊗ R') ≅ 𝟙` opens its first letter with cells (1), (3), (4) — the units `(a_{R,S',S} ⊗ R') ⊙ (a•_{R,S',S} ⊗ R')`
and `(a•_{S,R,S'} ⊗ R') ⊙ (a_{S,R,S'} ⊗ R')` and `tensorRightIso₃₃ (hexS R S' S) R'` — before anything touches `b_{S,Z} ⊗ R'`. That opening block
(`cyclicShiftKillLOpenCore`, on the one letter `b_{Z,S} ⊗ R'`) is FB's partner of the second-stage re-closing of `f'` in `cyclicShiftFPart`; in `Y_M`
it sits inside `Λ_L`'s core₃Pre after slide_Z and the `L3` cells, which act on the letters after `b_{Z,S} ⊗ R'`. Two interchanges (cell (2) past
(3), (4); the opening block past `Φ`) put it right after `cyclicShiftFPart`.

* `cyclicShiftKillLOpenCore`, `cyclicShiftKillLRest`, `killLStrand_split` (one pinned `whisker_exchange`);
* `cyclicShiftLambdaLCoreΦ` (core₃Pre's cells without the kill, the common whisker `a•_{Z,S,R'} ⊙ (b_{Z,S} ⊗ R')` stripped), `lambdaLCore₃Pre_regroup` (coherence);
* `cyclicShiftKillLOpen` (the block on `AH`), `cyclicShiftLambdaLCore₃Pre₂`, `lambdaLCore₃Pre_eq₂` (one pinned `whisker_exchange`);
* `cyclicShiftMiddlePSide₂`, `middlePSide_eq₂`; `cyclicShiftMiddleM₈ : Word₀ ≅ Word₅`, `middleM_eq₈ : cyclicShiftMiddleM₇ = cyclicShiftMiddleM₈` — PROVED.

FB's LHS (SU2) is `cyclicShiftFPart ≪⊗≫ cyclicShiftKillLOpen ≪⊗≫ (…) ◁ cyclicShiftSlideZPrep`, completed in Region6f3c.
Mirror (BB) / Θ-half (CR): the same splits and exchanges at the mirrored letters.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- KillL's opening of the letter `b_{Z,S} ⊗ R'`: the unit `(a_{R,S',S} ⊗ R') ⊙ (a•_{R,S',S} ⊗ R')` inserted before, the unit
`(a•_{S,R,S'} ⊗ R') ⊙ (a_{S,R,S'} ⊗ R')` inserted after, then `S_{R,S',S} ⊗ R'` opens `(a• ⊗ R') ⊙ (b_{Z,S} ⊗ R') ⊙ (a• ⊗ R')` (cells (1), (3), (4) of
`cyclicShiftKillLStrand`). -/
def cyclicShiftKillLOpenCore (R R' S S' : B) :
    (braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≅ (assoc R S' S ⊗ₘ 𝟙 R') ≫ (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) ≫ (assoc S R S' ⊗ₘ 𝟙 R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (braid (R ⊗ S') S ⊗ₘ 𝟙 R') (whiskerRightEquivCounit (assocCounit S R S') R').symm ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (assocUnit R S' S).symm R').symm ((braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R')) ≪⊗≫
    whiskerLeftIso (assoc R S' S ⊗ₘ 𝟙 R') (whiskerRightIso (tensorRightIso₃₃ (hexS R S' S) R') (assoc S R S' ⊗ₘ 𝟙 R')) ≪⊗≫
    Iso.refl _

/-- KillL after the opening of `b_{Z,S} ⊗ R'`: the unit at the end, `R_{S,R,S'} ⊗ R'` opens `b_{S,Z} ⊗ R'`, the six strand-level cells kill, the unit closes
(cells (2), (5), (6), (7) of `cyclicShiftKillLStrand`). -/
def cyclicShiftKillLRest (R R' S S' : B) :
    ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) ≫ (assoc S R S' ⊗ₘ 𝟙 R')) ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≅ 𝟙 (((R ⊗ S') ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')) (whiskerRightEquivCounit (assocUnit R S' S).symm R').symm ≪⊗≫
    whiskerLeftIso ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (tensorRightIso₃₃ (hexR S R S') R') (assocInv R S' S ⊗ₘ 𝟙 R')) ≪⊗≫
    whiskerLeftIso (assoc R S' S ⊗ₘ 𝟙 R') (whiskerRightIso (syllepsisHexSStrandsWR R S' S R') (assocInv R S' S ⊗ₘ 𝟙 R')) ≪⊗≫
    (whiskerRightEquivCounit (assocUnit R S' S).symm R') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- The split: cell (2) of `cyclicShiftKillLStrand` (the unit at the end) commutes past cells (3) and (4) (disjoint letters). -/
theorem killLStrand_split (R R' S S' : B) :
    cyclicShiftKillLStrand R R' S S' = whiskerRightIso (cyclicShiftKillLOpenCore R R' S S') (braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≪⊗≫ cyclicShiftKillLRest R R' S S' := by
  ext
  simp only [cyclicShiftKillLStrand, cyclicShiftKillLOpenCore, cyclicShiftKillLRest, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 ((braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')) ⊗≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R') ◁ ((whiskerRightEquivCounit (assocCounit S R S') R').inv ▷ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')) ⊗≫
        ((𝟙 ((((R ⊗ S') ⊗ S) ⊗ R')) ≫ ((braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R'))) ◁ (whiskerRightEquivCounit (assocUnit R S' S).symm R').inv ≫ ((whiskerRightEquivCounit (assocUnit R S' S).symm R').inv ▷ ((braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')) ⊗≫ (assoc R S' S ⊗ₘ 𝟙 R') ◁ ((tensorRightIso₃₃ (hexS R S' S) R').hom ▷ ((assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')))) ▷ ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R'))) ⊗≫
        ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) ◁ ((tensorRightIso₃₃ (hexR S R S') R').hom ▷ (assocInv R S' S ⊗ₘ 𝟙 R')) ⊗≫ (assoc R S' S ⊗ₘ 𝟙 R') ◁ ((syllepsisHexSStrandsWR R S' S R').hom ▷ (assocInv R S' S ⊗ₘ 𝟙 R')) ⊗≫ (whiskerRightEquivCounit (assocUnit R S' S).symm R').hom ⊗≫ 𝟙 (𝟙 (((R ⊗ S') ⊗ S) ⊗ R')) := by bicategory
    _ = 𝟙 ((braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')) ⊗≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R') ◁ ((whiskerRightEquivCounit (assocCounit S R S') R').inv ▷ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')) ⊗≫
        (((whiskerRightEquivCounit (assocUnit R S' S).symm R').inv ▷ ((braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')) ⊗≫ (assoc R S' S ⊗ₘ 𝟙 R') ◁ ((tensorRightIso₃₃ (hexS R S' S) R').hom ▷ ((assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')))) ▷ 𝟙 ((((R ⊗ S') ⊗ S) ⊗ R')) ≫ ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) ≫ ((assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')))) ◁ (whiskerRightEquivCounit (assocUnit R S' S).symm R').inv) ⊗≫
        ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) ◁ ((tensorRightIso₃₃ (hexR S R S') R').hom ▷ (assocInv R S' S ⊗ₘ 𝟙 R')) ⊗≫ (assoc R S' S ⊗ₘ 𝟙 R') ◁ ((syllepsisHexSStrandsWR R S' S R').hom ▷ (assocInv R S' S ⊗ₘ 𝟙 R')) ⊗≫ (whiskerRightEquivCounit (assocUnit R S' S).symm R').hom ⊗≫ 𝟙 (𝟙 (((R ⊗ S') ⊗ S) ⊗ R')) := by rw [whisker_exchange ((whiskerRightEquivCounit (assocUnit R S' S).symm R').inv ▷ ((braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')) ⊗≫ (assoc R S' S ⊗ₘ 𝟙 R') ◁ ((tensorRightIso₃₃ (hexS R S' S) R').hom ▷ ((assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')))) (whiskerRightEquivCounit (assocUnit R S' S).symm R').inv]
    _ = _ := by bicategory

/-- `Λ_L`'s core without its kill and without the common left whisker `a•_{Z,S,R'} ⊙ (b_{Z,S} ⊗ R')`: slide_Z at strand level, L3''⁻¹, L3'⁻¹, L3⁻¹, `η⁻¹_{S,Z,R'}`. -/
def cyclicShiftLambdaLCoreΦ (R R' S S' : B) :
    assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ braid (R ⊗ S') R') ≫ braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≅ (braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S (R ⊗ S') R') (whiskerRightIso (cyclicShiftSlideZHex R R' S S') ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≪⊗≫
    whiskerLeftIso (assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R')) (whiskerRightIso (assocUnit (R ⊗ S') R' S) ((braid (R ⊗ S') R' ⊗ₘ 𝟙 S) ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))) ≪⊗≫
    whiskerLeftIso (assoc S (R ⊗ S') R') (whiskerRightIso (assocCounit S (R ⊗ S') R').symm (braid S ((R ⊗ S') ⊗ R') ≫ assoc (R ⊗ S') R' S ≫ assocInv (R ⊗ S') R' S ≫ (braid (R ⊗ S') R' ⊗ₘ 𝟙 S) ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))) ≪⊗≫
    whiskerLeftIso (assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R') (whiskerRightIso (hexR S (R ⊗ S') R') (assocInv (R ⊗ S') R' S ≫ (braid (R ⊗ S') R' ⊗ₘ 𝟙 S) ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))) ≪⊗≫
    (whiskerRightIso (assocUnit S (R ⊗ S') R').symm ((braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ ((assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R') ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- `Λ_L`'s core₃Pre is `Φ` under the common whisker `a•_{Z,S,R'} ⊙ (b_{Z,S} ⊗ R')`, then the kill (coherence). -/
theorem lambdaLCore₃Pre_regroup (R R' S S' : B) :
    cyclicShiftLambdaLCore₃Pre R R' S S' =
      Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R')) (cyclicShiftLambdaLCoreΦ R R' S S') ≪⊗≫
        whiskerLeftIso (assocInv (R ⊗ S') S R') (whiskerRightIso (cyclicShiftKillLStrand R R' S S') (assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≪⊗≫
        Iso.refl _ := by
  ext
  simp only [cyclicShiftLambdaLCore₃Pre, cyclicShiftLambdaLTail₂Pre, cyclicShiftLambdaLCoreΦ, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- KillL's opening block on `AH`'s letter `b_{Z,S} ⊗ R'`: `a•_{Z,S,R'} ◁ cyclicShiftKillLOpenCore ▷ (a_{S,Z,R'} ⊙ (S ⊗ b_{Z,R'}))`. The first cell of
FB's LHS after `cyclicShiftFPart` (DESIGN57 §7.5.D''''). -/
def cyclicShiftKillLOpen (R R' S S' : B) :
    assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R' ≅ assocInv (R ⊗ S') S R' ≫ ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) ≫ (assoc S R S' ⊗ₘ 𝟙 R')) ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ braid (R ⊗ S') R') :=
  whiskerLeftIso (assocInv (R ⊗ S') S R') (whiskerRightIso (cyclicShiftKillLOpenCore R R' S S') (assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ braid (R ⊗ S') R')))

/-- `Λ_L`'s core₃Pre after KillL's opening block: `Φ` under the opened whisker, then the kill's rest. -/
def cyclicShiftLambdaLCore₃Pre₂ (R R' S S' : B) :
    (assocInv (R ⊗ S') S R' ≫ ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) ≫ (assoc S R S' ⊗ₘ 𝟙 R')) ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ braid (R ⊗ S') R')) ≫ (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≅ assocInv (R ⊗ S') S R' ≫ assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) ≫ (assoc S R S' ⊗ₘ 𝟙 R'))) (cyclicShiftLambdaLCoreΦ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R') (whiskerRightIso (cyclicShiftKillLRest R R' S S') (assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- `Λ_L`'s core₃Pre is KillL's opening block first (one interchange of `cyclicShiftKillLOpenCore`, on `b_{Z,S} ⊗ R'`, with `Φ`, on the letters after it). -/
theorem lambdaLCore₃Pre_eq₂ (R R' S S' : B) :
    cyclicShiftLambdaLCore₃Pre R R' S S' =
      Iso.refl _ ≪⊗≫ whiskerRightIso (cyclicShiftKillLOpen R R' S S') (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≪⊗≫ cyclicShiftLambdaLCore₃Pre₂ R R' S S' := by
  rw [lambdaLCore₃Pre_regroup, killLStrand_split]
  ext
  simp only [cyclicShiftKillLOpen, cyclicShiftLambdaLCore₃Pre₂, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R' ≫ (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫
        assocInv (R ⊗ S') S R' ◁ ((braid (R ⊗ S') S ⊗ₘ 𝟙 R') ◁ (cyclicShiftLambdaLCoreΦ R R' S S').hom ≫ (cyclicShiftKillLOpenCore R R' S S').hom ▷ ((braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫
        assocInv (R ⊗ S') S R' ◁ ((cyclicShiftKillLRest R R' S S').hom ▷ (assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ 𝟙 (assocInv (R ⊗ S') S R' ≫ assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) := by bicategory
    _ = 𝟙 (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R' ≫ (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫
        assocInv (R ⊗ S') S R' ◁ ((cyclicShiftKillLOpenCore R R' S S').hom ▷ (assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ braid (R ⊗ S') R') ≫ braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≫ ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) ≫ (assoc S R S' ⊗ₘ 𝟙 R')) ◁ (cyclicShiftLambdaLCoreΦ R R' S S').hom) ⊗≫
        assocInv (R ⊗ S') S R' ◁ ((cyclicShiftKillLRest R R' S S').hom ▷ (assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ 𝟙 (assocInv (R ⊗ S') S R' ≫ assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) := by
          rw [whisker_exchange (cyclicShiftKillLOpenCore R R' S S').hom (cyclicShiftLambdaLCoreΦ R R' S S').hom]
    _ = _ := by bicategory

/-- The P-side cells after KillL's opening block. -/
def cyclicShiftMiddlePSide₂ (R R' S S' : B) :
    (assocInv (R ⊗ S') S R' ≫ ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) ≫ (assoc S R S' ⊗ₘ 𝟙 R')) ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ braid (R ⊗ S') R')) ≫ (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≅ (assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S) :=
  Iso.refl _ ≪⊗≫ cyclicShiftLambdaLCore₃Pre₂ R R' S S' ≪⊗≫
    whiskerRightIso (assocCounit (R ⊗ S') S R') (hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≪⊗≫
    whiskerRightIso (assocUnit R S' (S ⊗ R')) (hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (blockStrandHexToHalf R S' S R') (assoc (R' ⊗ R) S' S)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (blockStrandHalfToWord R S' S R') (assoc (R' ⊗ R) S' S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- The P-side is KillL's opening block followed by `cyclicShiftMiddlePSide₂` (`lambdaLCore₃Pre_eq₂`; regrouping). -/
theorem middlePSide_eq₂ (R R' S S' : B) :
    cyclicShiftMiddlePSide R R' S S' =
      Iso.refl _ ≪⊗≫ whiskerRightIso (cyclicShiftKillLOpen R R' S S') (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≪⊗≫ cyclicShiftMiddlePSide₂ R R' S S' := by
  unfold cyclicShiftMiddlePSide cyclicShiftMiddlePSide₂
  rw [lambdaLCore₃Pre_eq₂]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `M₈`: `M₇` with KillL's opening block (`cyclicShiftKillLOpen`) right after `cyclicShiftFPart`, the rest of the P-side after it. -/
def cyclicShiftMiddleM₈ (R R' S S' : B) : cyclicShiftOpenWord₀ R R' S S' ≅ cyclicShiftOpenWord₅ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R')
      (whiskerLeftIso (assoc S R' (R ⊗ S')) (whiskerRightIso (blockStrandNestedRest S R' R S').symm (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso ((blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S')) (cyclicShiftPPart R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftFPart R R' S S') ((braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ≫ ((assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ≫ hexRTgt (R' ⊗ R) S' S ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S)) ≪⊗≫
    whiskerRightIso (whiskerRightIso (cyclicShiftKillLOpen R R' S S') (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) (blockBraidFront R' R S' S ≫ blockBraidHalfR R' R S' S ≫ blockBraidBack R' R S' S) ≪⊗≫
    whiskerRightIso (cyclicShiftMiddlePSide₂ R R' S S') (blockBraidFront R' R S' S ≫ blockBraidHalfR R' R S' S ≫ blockBraidBack R' R S' S) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S) (whiskerLeftIso (blockBraidFront R' R S' S) (whiskerRightIso (blockBraidHalfRToWordR R' R S' S) (blockBraidBack R' R S' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- P2.1a: `cyclicShiftMiddleM₇ = cyclicShiftMiddleM₈` (`middlePSide_eq₂`; regrouping). -/
theorem middleM_eq₈ (R R' S S' : B) : cyclicShiftMiddleM₇ R R' S S' = cyclicShiftMiddleM₈ R R' S S' := by
  unfold cyclicShiftMiddleM₇ cyclicShiftMiddleM₈
  rw [middlePSide_eq₂]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
