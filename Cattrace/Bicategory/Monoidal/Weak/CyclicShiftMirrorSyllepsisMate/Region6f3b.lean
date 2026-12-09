import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f3a

/-!
# Region 6f₃b of the MIRROR mate identity: the Mᵐ-half, Stage 2, P2.1aᵐ — KillLᵐ's opening block split off and brought next to `cyclicShiftMirrorFPart`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3b` (md5 7674aec4; generator `gen_region6f3b_mirror.py`). The strand-level kill
`cyclicShiftMirrorKillLStrand : (R' ⊗ b_{S,Zᵐ}) ⊙ (R' ⊗ b_{Zᵐ,S}) ≅ 𝟙` (Region6cᵐ) opens its first letter with cells (1), (3), (4) — the units
`(R' ⊗ a•_{S,S',R}) ⊙ (R' ⊗ a_{S,S',R})` and `(R' ⊗ a_{S',R,S}) ⊙ (R' ⊗ a•_{S',R,S})` and `tensorLeftIso₃₃ R' (hexR S S' R)` — before anything touches
`R' ⊗ b_{Zᵐ,S}`. That opening block (`cyclicShiftMirrorKillLOpenCore`, on the one letter `R' ⊗ b_{S,Zᵐ}`) is FBᵐ's partner of the second-stage re-closing of
`f'ᵐ` in `cyclicShiftMirrorFPart`; in `Yᵐ_M` it sits inside `Λᵐ_L`'s core₃Pre after slide_Zᵐ and the `L3` cells, which act on the letters after
`R' ⊗ b_{S,Zᵐ}`. Two interchanges (cell (2) past (3), (4); the opening block past `Φᵐ`) put it right after `cyclicShiftMirrorFPart`.

* `cyclicShiftMirrorKillLOpenCore`, `cyclicShiftMirrorKillLRest`, `killLMirrorStrand_split` (one pinned `whisker_exchange`);
* `cyclicShiftMirrorLambdaLCoreΦ` (core₃Pre's cells without the kill, the common whisker `a_{R',S,Zᵐ} ⊙ (R' ⊗ b_{S,Zᵐ})` stripped), `lambdaLMirrorCore₃Pre_regroup` (coherence);
* `cyclicShiftMirrorKillLOpen` (the block on `AHᵐ`), `cyclicShiftMirrorLambdaLCore₃Pre₂`, `lambdaLMirrorCore₃Pre_eq₂` (one pinned `whisker_exchange`);
* `cyclicShiftMirrorMiddlePSide₂`, `middlePSideMirror_eq₂`; `cyclicShiftMirrorMiddleM₈ : Word₀ᵐ ≅ Word₅ᵐ`, `middleMMirror_eq₈ : cyclicShiftMirrorMiddleM₇ = cyclicShiftMirrorMiddleM₈` — PROVED.

Dictionary of this module: CS's text letter for letter through the M-side atoms — the strand-level kill atoms of Region6cᵐ (CS's right-whiskered forms
`whiskerRightEquivCounit (assocCounit S R S') R'`, `whiskerRightEquivCounit (assocUnit R S' S).symm R'` ↦ the left-whiskered forms `whiskerLeftEquivCounit R' (assocUnit S' R S).symm`,
`whiskerLeftEquivCounit R' (assocCounit S S' R)` with unit ↔ counit exchanged; `tensorRightIso₃₃ (hexS R S' S) R' ↦ tensorLeftIso₃₃ R' (hexR S S' R)`,
`tensorRightIso₃₃ (hexR S R S') R' ↦ tensorLeftIso₃₃ R' (hexS S' R S)`, `syllepsisHexSStrandsWR R S' S R' ↦ syllepsisHexRStrandsW R' S S' R`), the Λ_L-core and P-side atoms of
Regions 6f2eᵐ/6f2fᵐ, and the F/G atoms of Region6f3aᵐ (incl. the HalfL-folded codomain of `cyclicShiftMirrorPPart`). The splits, the regroupings and the two pinned
interchanges transcribe.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- KillLᵐ's opening of the letter `R' ⊗ b_{S,Zᵐ}`: the unit `(R' ⊗ a•_{S,S',R}) ⊙ (R' ⊗ a_{S,S',R})` inserted before, the unit
`(R' ⊗ a_{S',R,S}) ⊙ (R' ⊗ a•_{S',R,S})` inserted after, then `R' ⊗ R_{S,S',R}` opens `(R' ⊗ a•) ⊙ (R' ⊗ b_{S,Zᵐ}) ⊙ (R' ⊗ a)` (cells (1), (3), (4) of
`cyclicShiftMirrorKillLStrand`; δ, ε₁' the left-whiskered forms of Region6cᵐ). The mirror of CS's `cyclicShiftKillLOpenCore`. -/
def cyclicShiftMirrorKillLOpenCore (R R' S S' : B) :
    (𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≅ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (𝟙 R' ⊗ₘ braid S (S' ⊗ R)) (whiskerLeftEquivCounit R' (assocUnit S' R S).symm).symm ≪⊗≫
    whiskerRightIso (whiskerLeftEquivCounit R' (assocCounit S S' R)).symm ((𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ (𝟙 R' ⊗ₘ assoc S' R S) ≫ (𝟙 R' ⊗ₘ assocInv S' R S)) ≪⊗≫
    whiskerLeftIso (𝟙 R' ⊗ₘ assocInv S S' R) (whiskerRightIso (tensorLeftIso₃₃ R' (hexR S S' R)) (𝟙 R' ⊗ₘ assocInv S' R S)) ≪⊗≫
    Iso.refl _

/-- KillLᵐ after the opening of `R' ⊗ b_{S,Zᵐ}`: the unit at the end, `R' ⊗ S_{S',R,S}` opens `R' ⊗ b_{Zᵐ,S}`, the six strand-level cells kill, the unit closes
(cells (2), (5), (6), (7) of `cyclicShiftMirrorKillLStrand`). -/
def cyclicShiftMirrorKillLRest (R R' S S' : B) :
    ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) ≫ (𝟙 R' ⊗ₘ assocInv S' R S)) ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ R) S) ≅ 𝟙 (R' ⊗ (S ⊗ (S' ⊗ R))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ R) S)) (whiskerLeftEquivCounit R' (assocCounit S S' R)).symm ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (tensorLeftIso₃₃ R' (hexS S' R S)) (𝟙 R' ⊗ₘ assoc S S' R)) ≪⊗≫
    whiskerLeftIso (𝟙 R' ⊗ₘ assocInv S S' R) (whiskerRightIso (syllepsisHexRStrandsW R' S S' R) (𝟙 R' ⊗ₘ assoc S S' R)) ≪⊗≫
    (whiskerLeftEquivCounit R' (assocCounit S S' R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- The split: cell (2) of `cyclicShiftMirrorKillLStrand` (the unit at the end) commutes past cells (3) and (4) (disjoint letters). -/
theorem killLMirrorStrand_split (R R' S S' : B) :
    cyclicShiftMirrorKillLStrand R R' S S' = whiskerRightIso (cyclicShiftMirrorKillLOpenCore R R' S S') (𝟙 R' ⊗ₘ braid (S' ⊗ R) S) ≪⊗≫ cyclicShiftMirrorKillLRest R R' S S' := by
  ext
  simp only [cyclicShiftMirrorKillLStrand, cyclicShiftMirrorKillLOpenCore, cyclicShiftMirrorKillLRest, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 ((𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ R) S)) ⊗≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ◁ ((whiskerLeftEquivCounit R' (assocUnit S' R S).symm).inv ▷ (𝟙 R' ⊗ₘ braid (S' ⊗ R) S)) ⊗≫
        ((𝟙 ((R' ⊗ (S ⊗ (S' ⊗ R)))) ≫ ((𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ (𝟙 R' ⊗ₘ assoc S' R S) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ R) S))) ◁ (whiskerLeftEquivCounit R' (assocCounit S S' R)).inv ≫ ((whiskerLeftEquivCounit R' (assocCounit S S' R)).inv ▷ ((𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ (𝟙 R' ⊗ₘ assoc S' R S) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ R) S)) ⊗≫ (𝟙 R' ⊗ₘ assocInv S S' R) ◁ ((tensorLeftIso₃₃ R' (hexR S S' R)).hom ▷ ((𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ R) S)))) ▷ ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ assoc S S' R))) ⊗≫
        ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) ◁ ((tensorLeftIso₃₃ R' (hexS S' R S)).hom ▷ (𝟙 R' ⊗ₘ assoc S S' R)) ⊗≫ (𝟙 R' ⊗ₘ assocInv S S' R) ◁ ((syllepsisHexRStrandsW R' S S' R).hom ▷ (𝟙 R' ⊗ₘ assoc S S' R)) ⊗≫ (whiskerLeftEquivCounit R' (assocCounit S S' R)).hom ⊗≫ 𝟙 (𝟙 (R' ⊗ (S ⊗ (S' ⊗ R)))) := by bicategory
    _ = 𝟙 ((𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ R) S)) ⊗≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ◁ ((whiskerLeftEquivCounit R' (assocUnit S' R S).symm).inv ▷ (𝟙 R' ⊗ₘ braid (S' ⊗ R) S)) ⊗≫
        (((whiskerLeftEquivCounit R' (assocCounit S S' R)).inv ▷ ((𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ (𝟙 R' ⊗ₘ assoc S' R S) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ R) S)) ⊗≫ (𝟙 R' ⊗ₘ assocInv S S' R) ◁ ((tensorLeftIso₃₃ R' (hexR S S' R)).hom ▷ ((𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ R) S)))) ▷ 𝟙 ((R' ⊗ (S ⊗ (S' ⊗ R)))) ≫ ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ (((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) ≫ ((𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ R) S)))) ◁ (whiskerLeftEquivCounit R' (assocCounit S S' R)).inv) ⊗≫
        ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) ◁ ((tensorLeftIso₃₃ R' (hexS S' R S)).hom ▷ (𝟙 R' ⊗ₘ assoc S S' R)) ⊗≫ (𝟙 R' ⊗ₘ assocInv S S' R) ◁ ((syllepsisHexRStrandsW R' S S' R).hom ▷ (𝟙 R' ⊗ₘ assoc S S' R)) ⊗≫ (whiskerLeftEquivCounit R' (assocCounit S S' R)).hom ⊗≫ 𝟙 (𝟙 (R' ⊗ (S ⊗ (S' ⊗ R)))) := by rw [whisker_exchange ((whiskerLeftEquivCounit R' (assocCounit S S' R)).inv ▷ ((𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ (𝟙 R' ⊗ₘ assoc S' R S) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ R) S)) ⊗≫ (𝟙 R' ⊗ₘ assocInv S S' R) ◁ ((tensorLeftIso₃₃ R' (hexR S S' R)).hom ▷ ((𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ R) S)))) (whiskerLeftEquivCounit R' (assocCounit S S' R)).inv]
    _ = _ := by bicategory

/-- `Λᵐ_L`'s core without its kill and without the common left whisker `a_{R',S,Zᵐ} ⊙ (R' ⊗ b_{S,Zᵐ})`: slide_Zᵐ at strand level, L3''⁻¹, L3'⁻¹, L3⁻¹, `ε_{R',Zᵐ,S}`. -/
def cyclicShiftMirrorLambdaLCoreΦ (R R' S S' : B) :
    assocInv R' (S' ⊗ R) S ≫ (braid R' (S' ⊗ R) ⊗ₘ 𝟙 S) ≫ braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≅ (𝟙 R' ⊗ₘ braid (S' ⊗ R) S) ≫ assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ R) S) (whiskerRightIso (cyclicShiftMirrorSlideZHex R R' S S') ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ R) S ≫ braid (R' ⊗ (S' ⊗ R)) S) (whiskerRightIso (assocCounit S R' (S' ⊗ R)).symm ((𝟙 S ⊗ₘ braid R' (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))) ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ R) S) (whiskerRightIso (assocUnit R' (S' ⊗ R) S) (braid (R' ⊗ (S' ⊗ R)) S ≫ assocInv S R' (S' ⊗ R) ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ braid R' (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))) ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ R) S ≫ assoc R' (S' ⊗ R) S) (whiskerRightIso (hexS R' (S' ⊗ R) S) (assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ braid R' (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))) ≪⊗≫
    (whiskerRightIso (assocCounit R' (S' ⊗ R) S) ((𝟙 R' ⊗ₘ braid (S' ⊗ R) S) ≫ ((assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- `Λᵐ_L`'s core₃Pre is `Φᵐ` under the common whisker `a_{R',S,Zᵐ} ⊙ (R' ⊗ b_{S,Zᵐ})`, then the kill (coherence). -/
theorem lambdaLMirrorCore₃Pre_regroup (R R' S S' : B) :
    cyclicShiftMirrorLambdaLCore₃Pre R R' S S' =
      Iso.refl _ ≪⊗≫ whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R))) (cyclicShiftMirrorLambdaLCoreΦ R R' S S') ≪⊗≫
        whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerRightIso (cyclicShiftMirrorKillLStrand R R' S S') (assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
        Iso.refl _ := by
  ext
  simp only [cyclicShiftMirrorLambdaLCore₃Pre, cyclicShiftMirrorLambdaLTail₂Pre, cyclicShiftMirrorLambdaLCoreΦ, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- KillLᵐ's opening block on `AHᵐ`'s letter `R' ⊗ b_{S,Zᵐ}`: `a_{R',S,Zᵐ} ◁ cyclicShiftMirrorKillLOpenCore ▷ (a•_{R',Zᵐ,S} ⊙ (b_{Zᵐ,R'} ⊗ S))`. The first cell of
FBᵐ's LHS after `cyclicShiftMirrorFPart` (the mirror of CS's `cyclicShiftKillLOpen`, DESIGN57 §7.5.D''''). -/
def cyclicShiftMirrorKillLOpen (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R) ≅ assoc R' S (S' ⊗ R) ≫ ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) ≫ (𝟙 R' ⊗ₘ assocInv S' R S)) ≫ assocInv R' (S' ⊗ R) S ≫ (braid R' (S' ⊗ R) ⊗ₘ 𝟙 S) :=
  whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerRightIso (cyclicShiftMirrorKillLOpenCore R R' S S') (assocInv R' (S' ⊗ R) S ≫ (braid R' (S' ⊗ R) ⊗ₘ 𝟙 S)))

/-- `Λᵐ_L`'s core₃Pre after KillLᵐ's opening block: `Φᵐ` under the opened whisker, then the kill's rest. -/
def cyclicShiftMirrorLambdaLCore₃Pre₂ (R R' S S' : B) :
    (assoc R' S (S' ⊗ R) ≫ ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) ≫ (𝟙 R' ⊗ₘ assocInv S' R S)) ≫ assocInv R' (S' ⊗ R) S ≫ (braid R' (S' ⊗ R) ⊗ₘ 𝟙 S)) ≫ (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≅ assoc R' S (S' ⊗ R) ≫ assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) ≫ (𝟙 R' ⊗ₘ assocInv S' R S))) (cyclicShiftMirrorLambdaLCoreΦ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerRightIso (cyclicShiftMirrorKillLRest R R' S S') (assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- `Λᵐ_L`'s core₃Pre is KillLᵐ's opening block first (one interchange of `cyclicShiftMirrorKillLOpenCore`, on `R' ⊗ b_{S,Zᵐ}`, with `Φᵐ`, on the letters after it). -/
theorem lambdaLMirrorCore₃Pre_eq₂ (R R' S S' : B) :
    cyclicShiftMirrorLambdaLCore₃Pre R R' S S' =
      Iso.refl _ ≪⊗≫ whiskerRightIso (cyclicShiftMirrorKillLOpen R R' S S') (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≪⊗≫ cyclicShiftMirrorLambdaLCore₃Pre₂ R R' S S' := by
  rw [lambdaLMirrorCore₃Pre_regroup, killLMirrorStrand_split]
  ext
  simp only [cyclicShiftMirrorKillLOpen, cyclicShiftMirrorLambdaLCore₃Pre₂, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R) ≫ (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫
        assoc R' S (S' ⊗ R) ◁ ((𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ◁ (cyclicShiftMirrorLambdaLCoreΦ R R' S S').hom ≫ (cyclicShiftMirrorKillLOpenCore R R' S S').hom ▷ ((𝟙 R' ⊗ₘ braid (S' ⊗ R) S) ≫ assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫
        assoc R' S (S' ⊗ R) ◁ ((cyclicShiftMirrorKillLRest R R' S S').hom ▷ (assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ 𝟙 (assoc R' S (S' ⊗ R) ≫ assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) := by bicategory
    _ = 𝟙 (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R) ≫ (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫
        assoc R' S (S' ⊗ R) ◁ ((cyclicShiftMirrorKillLOpenCore R R' S S').hom ▷ (assocInv R' (S' ⊗ R) S ≫ (braid R' (S' ⊗ R) ⊗ₘ 𝟙 S) ≫ braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≫ ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) ≫ (𝟙 R' ⊗ₘ assocInv S' R S)) ◁ (cyclicShiftMirrorLambdaLCoreΦ R R' S S').hom) ⊗≫
        assoc R' S (S' ⊗ R) ◁ ((cyclicShiftMirrorKillLRest R R' S S').hom ▷ (assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ 𝟙 (assoc R' S (S' ⊗ R) ≫ assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) := by
          rw [whisker_exchange (cyclicShiftMirrorKillLOpenCore R R' S S').hom (cyclicShiftMirrorLambdaLCoreΦ R R' S S').hom]
    _ = _ := by bicategory

/-- The Pᵐ-side cells after KillLᵐ's opening block. -/
def cyclicShiftMirrorMiddlePSide₂ (R R' S S' : B) :
    (assoc R' S (S' ⊗ R) ≫ ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) ≫ (𝟙 R' ⊗ₘ assocInv S' R S)) ≫ assocInv R' (S' ⊗ R) S ≫ (braid R' (S' ⊗ R) ⊗ₘ 𝟙 S)) ≫ (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≅ (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R')) :=
  Iso.refl _ ≪⊗≫ cyclicShiftMirrorLambdaLCore₃Pre₂ R R' S S' ≪⊗≫
    whiskerRightIso (assocUnit R' S (S' ⊗ R)).symm (hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    whiskerRightIso (assocCounit (R' ⊗ S) S' R).symm (hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (strandBlockHexToHalf R' S S' R) (assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (strandBlockHalfToWord R' S S' R) (assocInv S S' (R ⊗ R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- The Pᵐ-side is KillLᵐ's opening block followed by `cyclicShiftMirrorMiddlePSide₂` (`lambdaLMirrorCore₃Pre_eq₂`; regrouping). -/
theorem middlePSideMirror_eq₂ (R R' S S' : B) :
    cyclicShiftMirrorMiddlePSide R R' S S' =
      Iso.refl _ ≪⊗≫ whiskerRightIso (cyclicShiftMirrorKillLOpen R R' S S') (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≪⊗≫ cyclicShiftMirrorMiddlePSide₂ R R' S S' := by
  unfold cyclicShiftMirrorMiddlePSide cyclicShiftMirrorMiddlePSide₂
  rw [lambdaLMirrorCore₃Pre_eq₂]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `Mᵐ₈`: `Mᵐ₇` with KillLᵐ's opening block (`cyclicShiftMirrorKillLOpen`) right after `cyclicShiftMirrorFPart`, the rest of the Pᵐ-side after it. -/
def cyclicShiftMirrorMiddleM₈ (R R' S S' : B) : cyclicShiftMirrorOpenWord₀ R R' S S' ≅ cyclicShiftMirrorOpenWord₅ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R)
      (whiskerLeftIso (assocInv (S' ⊗ R) R' S) (whiskerRightIso (strandBlockNestedRest S' R R' S).symm (assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso ((blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S) (cyclicShiftMirrorPPart R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorFPart R R' S S') ((braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≫ (blockBraidFront S S' R R' ≫ blockBraidHalfL S S' R R' ≫ blockBraidBack S S' R R')) ≪⊗≫
    whiskerRightIso (whiskerRightIso (cyclicShiftMirrorKillLOpen R R' S S') (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) (blockBraidFront S S' R R' ≫ blockBraidHalfL S S' R R' ≫ blockBraidBack S S' R R') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorMiddlePSide₂ R R' S S') (blockBraidFront S S' R R' ≫ blockBraidHalfL S S' R R' ≫ blockBraidBack S S' R R') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R')) (whiskerLeftIso (blockBraidFront S S' R R') (whiskerRightIso (blockBraidHalfLToWordL S S' R R') (blockBraidBack S S' R R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- P2.1aᵐ: `cyclicShiftMirrorMiddleM₇ = cyclicShiftMirrorMiddleM₈` (`middlePSideMirror_eq₂`; regrouping). -/
theorem middleMMirror_eq₈ (R R' S S' : B) : cyclicShiftMirrorMiddleM₇ R R' S S' = cyclicShiftMirrorMiddleM₈ R R' S S' := by
  unfold cyclicShiftMirrorMiddleM₇ cyclicShiftMirrorMiddleM₈
  rw [middlePSideMirror_eq₂]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
