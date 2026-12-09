import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6e1

/-!
# Region 6e₂ (left half) of the MIRROR mate identity: `Mᵐ₄ = Mᵐ₅` — `f'ᵐ` is opened FIRST

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e2` (landing 2770475, md5 c252a08f) through the dictionary
(`lean/.sandbox/G1/direct_plans/BB/cs/DICTIONARY.md`; generator `gen_region7a_6e_mirror.py`), the half independent of brick B1. In
`Mᵐ₄ = (f'ᵐ ◁ Λᵐ_R²₁) ; a°⁻¹ ; (Λᵐ_L² ▷ g'ᵐ)` the S-opening of `f'ᵐ` (KitLᵐ's `η_{R',S,Zᵐ}` then `S_{R',S,Zᵐ}`, the mirror Regions 6b/6c) is the LAST
thing that happens to `f'ᵐ`, while everything in `Λᵐ_R²₁` after `cyclicShiftMirrorFramedLast S S' R R'` acts on the other factor `a•_{Zᵐ,R',S} ⊙ …`.
One interchange moves the opening to the front, right after `P'ᵐ`'s framing:

* `cyclicShiftMirrorOpenF R R' S S' : f'ᵐ ⊙ a•_{Zᵐ,R',S} ≅ a_{R',S,Zᵐ} ⊙ hexSTgt R' S Zᵐ` — KitLᵐ's opening as a named cell (the left-hand side of the
  mirror of brick B1);
* `cyclicShiftMirrorLambdaRCore : strandBlockFramed S' R R' S ⊙ a•_{R,R',Vᵐ} ≅ MIDRESTᵐ ⊙ g'ᵐ` — `Λᵐ_R²₁` after `FramedLast` with its left whisker
  `a•_{Zᵐ,R',S}` stripped (G's `strandBlockNestedFirst S' R R' S`, `η⁻¹_{R,R',Vᵐ}`, `KitRᵐ²`, `Tailᵐ¹`),
  `MIDRESTᵐ = b_{Zᵐ⊗R',S} ⊙ (S ⊗ a_{S',R,R'}) ⊙ a•_{S,S',Wᵐ}`;
* `cyclicShiftMirrorLambdaLCore : a_{R',S,Zᵐ} ⊙ hexSTgt R' S Zᵐ ⊙ MIDRESTᵐ ≅ Pᵐ` — `Λᵐ_L²` after the opening (the slide, L3''⁻¹, L3'⁻¹, L3⁻¹, L2⁻¹,
  `ε_{S,R',Zᵐ}`, `cyclicShiftMirrorKillLStrand`);
* `lambdaRMirrorStrand₁_eq_core`, `lambdaLMirrorStrand_eq_core`: the two factorisations (coherence);
* `cyclicShiftMirrorMateStrand₂ := (f'ᵐ ◁ FramedLastᵐ) ≪⊗≫ (OpenFᵐ ▷ _) ≪⊗≫ (_ ◁ Λᵐ_R-core) ≪⊗≫ (Λᵐ_L-core ▷ g'ᵐ)` (= `Mᵐ₅`);
* `mateStrandMirror_eq₂ : cyclicShiftMirrorMateStrand₁ = cyclicShiftMirrorMateStrand₂` — PROVED (`whisker_exchange OpenFᵐ.hom Coreᵐ.hom`, coherence).

The right half of 6e₂ (the mirror of brick B1: `cyclicShiftMirrorOpenF R R' S S'` versus node F's opening at the mirror letters, up to the pentagon
variations and `cyclicShiftMirrorPentR3 R R' S S'`, the mirror Region5r's L1ᵐ) follows when CR's brick and its mirror are written. BB's CAVEAT
applies to THAT half and not to this module: node F's cell at the mirror letters carries Stay's `pentVar₂ S' R R' S` (built from `π`), while
`cyclicShiftMirrorPentR3` is built from `pentRev` (`pentVar₂Mirror_eq_cyclicShiftMirrorPentR3_symm`, the mirror Region5r); the bridge
`pentVar₂_eq_pentVar₂Mirror_bridge (X Y Z W)` (via `pentRev = fullMate pentagonator`, `pentRev_demate`, `pentVar₂Mirror_hom`) is a NAMED BRICK,
to be stated by BB with its proof in words and reported to the lead BEFORE it is proved, when the mirror of B1 is written. No pentagon cell occurs
in this module.

Dictionary of this module: the Region-6a–6c atoms plus the Region-6e₁ frame atoms (`blockStrandFramed S R' R S' ↦ strandBlockFramed S' R R' S`,
`assoc (S' ⊗ S) R' R ↦ assocInv R R' (S ⊗ S')`, `assocCounit (S' ⊗ S) R' R ↦ (assocUnit R R' (S ⊗ S')).symm`); `cyclicShiftOpenF ↦ cyclicShiftMirrorOpenF`
(the S-opening: `(assocCounit (R ⊗ S') S R').symm ↦ assocUnit R' S (S' ⊗ R)`, `hexR (R ⊗ S') S R' ↦ hexS R' S (S' ⊗ R)`, `hexRTgt ↦ hexSTgt`); the cores
transcribe atom by atom (the bricks exchange sides as in the mirror Region6c: `whiskerLeftEquivCounit S' … ↦ whiskerRightEquivCounit … S'`,
`syllepsisHexRStrandsW S' S R' R ↦ syllepsisHexSStrandsWR R R' S S'`, `tensorLeftIso₃₃ S' … ↦ tensorRightIso₃₃ … S'`); every tactic line unchanged.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- KitLᵐ's S-opening of `f'ᵐ`: `η_{R',S,Zᵐ}` then `S_{R',S,Zᵐ}` on `f'ᵐ ⊙ a•_{Zᵐ,R',S}` — the cell node F's `blockBraidFramedToHalfL`-side
opening at the mirror letters is compared with (the mirror of brick B1). The mirror of `cyclicShiftOpenF` (`(assocCounit Z S R').symm ↦ assocUnit R' S Zᵐ`,
`hexR Z S R' ↦ hexS R' S Zᵐ`). -/
def cyclicShiftMirrorOpenF (R R' S S' : B) :
    braid (R' ⊗ S) (S' ⊗ R) ≫ assocInv (S' ⊗ R) R' S ≅ assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocUnit R' S (S' ⊗ R)) (braid (R' ⊗ S) (S' ⊗ R) ≫ assocInv (S' ⊗ R) R' S) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R)) (hexS R' S (S' ⊗ R)) ≪⊗≫
    Iso.refl _

/-- `Λᵐ_R²₁` after `cyclicShiftMirrorFramedLast`, with the left whisker `a•_{Zᵐ,R',S}` stripped: G's `strandBlockNestedFirst S' R R' S`, `η⁻¹_{R,R',Vᵐ}`,
`KitRᵐ²`, `Tailᵐ¹`. The mirror of `cyclicShiftLambdaRCore`. -/
def cyclicShiftMirrorLambdaRCore (R R' S S' : B) :
    strandBlockFramed S' R R' S ≫ assocInv R R' (S ⊗ S') ≅ (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≫ braid (S ⊗ S') (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (strandBlockNestedFirst S' R R' S) (assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) (assocUnit R R' (S ⊗ S')).symm ≪⊗≫
    whiskerLeftIso ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) (assocCounit (R ⊗ R') S S').symm ≪⊗≫
    whiskerLeftIso (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S') (whiskerRightIso (whiskerRightEquivCounit (assocUnit R R' S).symm S').symm (assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S')) (whiskerRightIso (syllepsisHexSStrandsWR R R' S S').symm ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid R' S) ⊗ₘ 𝟙 S') ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S')) (whiskerRightIso (tensorRightIso₃₃ (hexR S R R') S').symm ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S')) (whiskerRightIso (tensorRightIso₃₃ (hexS R R' S) S').symm (((assoc S R R' ⊗ₘ 𝟙 S') ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S')) ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S') (whiskerRightIso (whiskerRightEquivCounit (assocUnit R R' S).symm S') ((braid (R ⊗ R') S ⊗ₘ 𝟙 S') ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (braid (R ⊗ R') S ⊗ₘ 𝟙 S') ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerRightEquivCounit (assocUnit R R' S).symm S') (assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (braid (R ⊗ R') S ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerRightEquivCounit (assocCounit S R R') S') ((braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (braid (R ⊗ R') S ⊗ₘ 𝟙 S')) (whiskerRightIso (assocUnit S (R ⊗ R') S') ((braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S)) ≫ assoc (R ⊗ R') S' S)
      (whiskerRightIso (hexS (R ⊗ R') S' S).symm
        (assoc S (R ⊗ R') S' ≫ assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S))
      (whiskerRightIso (assocUnit (R ⊗ R') S' S).symm
        (braid ((R ⊗ R') ⊗ S') S ≫ assocInv S (R ⊗ R') S' ≫ assoc S (R ⊗ R') S' ≫ assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫
          assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S)) ≫ braid ((R ⊗ R') ⊗ S') S)
      (whiskerRightIso (assocCounit S (R ⊗ R') S') (assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso ((assoc S' R R' ⊗ₘ 𝟙 S))
      (whiskerRightIso (braidNat (braid S' (R ⊗ R')) (𝟙 S))
        (assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ braid (S' ⊗ (R ⊗ R')) S)
      (whiskerRightIso (hexS S S' (R ⊗ R')).symm (assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ braid (S' ⊗ (R ⊗ R')) S ≫ assocInv S S' (R ⊗ R') ≫ braid (S ⊗ S') (R ⊗ R'))
      (assocCounit (R ⊗ R') S S') ≪⊗≫
    (whiskerRightIso (braidNat (assoc S' R R') (𝟙 S)) (assocInv S S' (R ⊗ R') ≫ braid (S ⊗ S') (R ⊗ R'))) ≪⊗≫
    Iso.refl _

/-- `Λᵐ_L²` after `cyclicShiftMirrorOpenF`: the slide `braidNat (braid R' Zᵐ) (𝟙 S)`, L3''⁻¹, L3'⁻¹, L3⁻¹, L2⁻¹, `ε_{S,R',Zᵐ}`,
`cyclicShiftMirrorKillLStrand`. The mirror of `cyclicShiftLambdaLCore`. -/
def cyclicShiftMirrorLambdaLCore (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R) ≫ (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≅ cyclicShiftMirror R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ assocInv R' (S' ⊗ R) S) (whiskerRightIso (braidNat (braid R' (S' ⊗ R)) (𝟙 S)) ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))
    ≪⊗≫ whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ assocInv R' (S' ⊗ R) S ≫ braid (R' ⊗ (S' ⊗ R)) S) (whiskerRightIso (assocCounit S R' (S' ⊗ R)).symm ((𝟙 S ⊗ₘ braid R' (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))))
    ≪⊗≫ whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ assocInv R' (S' ⊗ R) S) (whiskerRightIso (assocUnit R' (S' ⊗ R) S) (braid (R' ⊗ (S' ⊗ R)) S ≫ assocInv S R' (S' ⊗ R) ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ braid R' (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))))
    ≪⊗≫ whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ assocInv R' (S' ⊗ R) S ≫ assoc R' (S' ⊗ R) S) (whiskerRightIso (hexS R' (S' ⊗ R) S) (assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ braid R' (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))))
    ≪⊗≫ whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ assocInv R' (S' ⊗ R) S ≫ assoc R' (S' ⊗ R) S ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ R) S))
      (whiskerRightIso ((varSrcFirst (assocCounit R' S (S' ⊗ R)) (hexR R' S (S' ⊗ R)) :
        braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≅ assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R)).symm) ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))
    ≪⊗≫ whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R))) (whiskerRightIso (assocCounit R' (S' ⊗ R) S) ((𝟙 R' ⊗ₘ braid (S' ⊗ R) S) ≫ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))))
    ≪⊗≫ whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerRightIso (cyclicShiftMirrorKillLStrand R R' S S') (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    Iso.refl _

/-- The factorisation of `Λᵐ_R²₁` through its core (coherence). -/
theorem lambdaRMirrorStrand₁_eq_core (R R' S S' : B) :
    cyclicShiftMirrorLambdaRStrand₁ R R' S S' =
      cyclicShiftMirrorFramedLast S S' R R' ≪⊗≫ whiskerLeftIso (assocInv (S' ⊗ R) R' S) (cyclicShiftMirrorLambdaRCore R R' S S') ≪⊗≫
        Iso.refl _ := by
  ext
  simp only [cyclicShiftMirrorLambdaRStrand₁, cyclicShiftMirrorLambdaRCore, cyclicShiftMirrorKitRStrand, cyclicShiftMirrorBraidRTailSlide,
    bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The factorisation of `Λᵐ_L²` through `cyclicShiftMirrorOpenF` and its core (coherence). -/
theorem lambdaLMirrorStrand_eq_core (R R' S S' : B) :
    cyclicShiftMirrorLambdaLStrand R R' S S' =
      Iso.refl _ ≪⊗≫ whiskerRightIso (cyclicShiftMirrorOpenF R R' S S') (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
        cyclicShiftMirrorLambdaLCore R R' S S' := by
  ext
  simp only [cyclicShiftMirrorLambdaLStrand, cyclicShiftMirrorLambdaLCore, cyclicShiftMirrorOpenF, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `Mᵐ₅`: `f'ᵐ` opened FIRST (after `P'ᵐ`'s framing), then `Λᵐ_R`'s core on the right factor, then `Λᵐ_L`'s core. -/
def cyclicShiftMirrorMateStrand₂ (R R' S S' : B) :
    braid (R' ⊗ S) (S' ⊗ R) ≫ cyclicShiftMirror S S' R R' ≅ cyclicShiftMirror R R' S S' ≫ braid (S ⊗ S') (R ⊗ R') :=
  whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R)) (cyclicShiftMirrorFramedLast S S' R R') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorOpenF R R' S S') (strandBlockFramed S' R R' S ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) (cyclicShiftMirrorLambdaRCore R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorLambdaLCore R R' S S') (braid (S ⊗ S') (R ⊗ R')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- `Mᵐ₄ = Mᵐ₅`: one interchange (`whisker_exchange OpenFᵐ.hom Coreᵐ.hom`) and the coherence of `B`. -/
theorem mateStrandMirror_eq₂ (R R' S S' : B) :
    cyclicShiftMirrorMateStrand₁ R R' S S' = cyclicShiftMirrorMateStrand₂ R R' S S' := by
  unfold cyclicShiftMirrorMateStrand₁ cyclicShiftMirrorMateStrand₂
  rw [lambdaRMirrorStrand₁_eq_core, lambdaLMirrorStrand_eq_core]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 (braid (R' ⊗ S) (S' ⊗ R) ≫ cyclicShiftMirror S S' R R') ⊗≫ braid (R' ⊗ S) (S' ⊗ R) ◁ (cyclicShiftMirrorFramedLast S S' R R').hom ⊗≫
          ((braid (R' ⊗ S) (S' ⊗ R) ≫ assocInv (S' ⊗ R) R' S) ◁ (cyclicShiftMirrorLambdaRCore R R' S S').hom ≫
            (cyclicShiftMirrorOpenF R R' S S').hom ▷ ((braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≫ braid (S ⊗ S') (R ⊗ R'))) ⊗≫
          (cyclicShiftMirrorLambdaLCore R R' S S').hom ▷ braid (S ⊗ S') (R ⊗ R') ⊗≫ 𝟙 (cyclicShiftMirror R R' S S' ≫ braid (S ⊗ S') (R ⊗ R')) := by
        bicategory
    _ = 𝟙 (braid (R' ⊗ S) (S' ⊗ R) ≫ cyclicShiftMirror S S' R R') ⊗≫ braid (R' ⊗ S) (S' ⊗ R) ◁ (cyclicShiftMirrorFramedLast S S' R R').hom ⊗≫
          ((cyclicShiftMirrorOpenF R R' S S').hom ▷ (strandBlockFramed S' R R' S ≫ assocInv R R' (S ⊗ S')) ≫
            (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) ◁ (cyclicShiftMirrorLambdaRCore R R' S S').hom) ⊗≫
          (cyclicShiftMirrorLambdaLCore R R' S S').hom ▷ braid (S ⊗ S') (R ⊗ R') ⊗≫ 𝟙 (cyclicShiftMirror R R' S S' ≫ braid (S ⊗ S') (R ⊗ R')) := by
        rw [whisker_exchange (cyclicShiftMirrorOpenF R R' S S').hom (cyclicShiftMirrorLambdaRCore R R' S S').hom]
    _ = _ := by
        bicategory

end BraidedMonoidalBicategory
end Cattrace
