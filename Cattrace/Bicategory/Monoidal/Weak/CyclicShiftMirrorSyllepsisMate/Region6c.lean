import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6a
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6b
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6c

/-!
# Region 6c of the MIRROR mate identity: `Λᵐ_R¹ = Λᵐ_R²`, `Λᵐ_L¹ = Λᵐ_L²` — the two remaining block syllepses of `Mᵐ₂` at strand level

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6c` (landing 20261118T014935-G1-2440112, md5 92ab0b9d) through the Region-6a/6b atom
maps (`lean/.sandbox/G1/direct_plans/BB/cs/DICTIONARY.md`; generator `gen_region6c_mirror.py`). Letters `Zᵐ = S' ⊗ R`, `Wᵐ = R ⊗ R'`, `Vᵐ = S ⊗ S'`,
`prefix₄ᵐ`. After the mirror Regions 6a/6b, `Mᵐ₂` contains exactly two block syllepses: `(ν_{Wᵐ,S} ⊗ S')⁻¹ = (whiskerRightEquivCounit (syllepsis (R ⊗ R') S) S').inv`
in `KitRᵐ¹` and the kill `R' ⊗ ν_{S,Zᵐ} = whiskerLeftEquivCounit R' (syllepsis S (S' ⊗ R))` ending `Λᵐ_L¹`. Both are written at strand level here.

**The bricks exchange sides (left ↔ right whiskering), and no new brick is needed.** The mirror of a left-whiskered twist is right-whiskered:
the mirror of 6c0's R-form instance `whiskerLeftEquivCounit_syllepsis_inv_eq_hexRBundleW S' S R' R` (the lower R side) is EXACTLY CR's right-whiskered
S-form instance `whiskerRightEquivCounit_syllepsis_inv_eq_hexSBundleWR R R' S S'` (Region5wR2) — cell for cell: `whiskerLeftEquivCounit S' ε ↦
whiskerRightEquivCounit εᵐ S'`, `assocCounit S R' R ↦ (assocUnit R R' S).symm`, `syllepsisHexRBundleW S' S R' R ↦ syllepsisHexSBundleWR R R' S S'`,
`hexR ↔ hexS` — so 6c0 has no separate mirror module; and the mirror of 5wR2's S-form instance `… R S' S R'` (the lower L side) is 6c0's R-form
instance `whiskerLeftEquivCounit_syllepsis_inv_eq_hexRBundleW R' S S' R`. Likewise the kits: `syllepsisHexRStrandsW S' S R' R ↦ syllepsisHexSStrandsWR R R' S S'`,
`syllepsisHexSStrandsWR R S' S R' ↦ syllepsisHexRStrandsW R' S S' R`, closings `tensorLeftIso₃₃ S' (hexS R' R S) ↦ tensorRightIso₃₃ (hexR S R R') S'`,
`tensorLeftIso₃₃ S' (hexR S R' R) ↦ tensorRightIso₃₃ (hexS R R' S) S'`, `tensorRightIso₃₃ (hexS R S' S) R' ↦ tensorLeftIso₃₃ R' (hexR S S' R)`,
`tensorRightIso₃₃ (hexR S R S') R' ↦ tensorLeftIso₃₃ R' (hexS S' R S)`; the generic solved kits `syllepsisHexSBundleWR_inv` (R side) and
`syllepsisHexRBundleW_inv` (L side) are CS's (Region6c), cited.

* R side: `cyclicShiftMirrorKitRStrand` (= `KitRᵐ²`), `cyclicShiftMirrorLambdaRStrand := Headᵐ_R ≪⊗≫ KitRᵐ² ≪⊗≫ Tailᵐ¹` (= `Λᵐ_R²`),
  `lambdaRMirror_eq_strand : cyclicShiftMirrorLambdaRSlide = cyclicShiftMirrorLambdaRStrand`.
* L side: `cyclicShiftMirrorKillLStrand : (R' ⊗ b_{S,Zᵐ}) ⊙ (R' ⊗ b_{Zᵐ,S}) ≅ 𝟙`, `cyclicShiftMirrorKillLStrand_eq`, `cyclicShiftMirrorLambdaLStrand` (= `Λᵐ_L²`),
  `lambdaLMirror_eq_strand : cyclicShiftMirrorLambdaLSlide = cyclicShiftMirrorLambdaLStrand`.

NOT a transcription: the brick instances (the sides exchanged as above, the two generic kits cited rather than restated); every other cell is the
atom-by-atom image of CS's text, every tactic line unchanged. No triangle identity of `a` appears here (they sit inside the bridges).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `KitRᵐ²`: `KitRᵐ¹` with its block twist `(ν_{Wᵐ,S} ⊗ S')⁻¹` written at strand level — `ε⁻¹_{Wᵐ,S,S'}`, the frame `δ⁻¹`, the four strand twists
S–R', S–R `(syllepsisHexSStrandsWR R R' S S')⁻¹`, the two closings `(R_{S,R,R'} ⊗ S')⁻¹`, `(S_{R,R',S} ⊗ S')⁻¹`, the frame cancellations `δ`, `δ`, `ε₁'`, then
`η_{S,Wᵐ,S'}` as in `KitRᵐ¹` (δ = `whiskerRightEquivCounit (assocUnit R R' S).symm S'`, ε₁' = `whiskerRightEquivCounit (assocCounit S R R') S'`: CR's
right-whiskered S-form, Region5wR2). The mirror of `cyclicShiftKitRStrand`. -/
def cyclicShiftMirrorKitRStrand (R R' S S' : B) :
    (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≅ (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (braid (R ⊗ R') S ⊗ₘ 𝟙 S') ≫ assoc S (R ⊗ R') S' ≫ assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) (assocCounit (R ⊗ R') S S').symm ≪⊗≫
    whiskerLeftIso ((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S') (whiskerRightIso (whiskerRightEquivCounit (assocUnit R R' S).symm S').symm (assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso ((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S')) (whiskerRightIso (syllepsisHexSStrandsWR R R' S S').symm ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso ((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid R' S) ⊗ₘ 𝟙 S') ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S')) (whiskerRightIso (tensorRightIso₃₃ (hexR S R R') S').symm ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso ((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S')) (whiskerRightIso (tensorRightIso₃₃ (hexS R R' S) S').symm (((assoc S R R' ⊗ₘ 𝟙 S') ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S')) ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso ((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S') (whiskerRightIso (whiskerRightEquivCounit (assocUnit R R' S).symm S') ((braid (R ⊗ R') S ⊗ₘ 𝟙 S') ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso ((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (braid (R ⊗ R') S ⊗ₘ 𝟙 S') ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerRightEquivCounit (assocUnit R R' S).symm S') (assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso ((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (braid (R ⊗ R') S ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerRightEquivCounit (assocCounit S R R') S') ((braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso ((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (braid (R ⊗ R') S ⊗ₘ 𝟙 S')) (whiskerRightIso (assocUnit S (R ⊗ R') S') ((braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    Iso.refl _

/-- `Λᵐ_R² := Headᵐ_R ≪⊗≫ KitRᵐ² ≪⊗≫ Tailᵐ¹`. -/
def cyclicShiftMirrorLambdaRStrand (R R' S S' : B) : cyclicShiftMirror S S' R R' ≅ cyclicShiftMirrorMid R R' S S' ≫ braid (S ⊗ S') (R ⊗ R') :=
  cyclicShiftMirrorBraidRHead R R' S S' ≪⊗≫ cyclicShiftMirrorKitRStrand R R' S S' ≪⊗≫ cyclicShiftMirrorBraidRTailSlide R R' S S'

set_option maxHeartbeats 1000000 in
/-- REGION 6c (mirror, R side): `Λᵐ_R¹ = Λᵐ_R²`. CS's proof through the dictionary with the bricks exchanged: the bridge
`whiskerRightEquivCounit_syllepsis_inv_eq_hexSBundleWR R R' S S'` (Region5wR2, the right-whiskered S-form — exactly the mirror of 6c0's R-form at
`(S', S, R', R)`) and the generic solved kit `syllepsisHexSBundleWR_inv` (Region6c). -/
theorem lambdaRMirror_eq_strand (R R' S S' : B) :
    cyclicShiftMirrorLambdaRSlide R R' S S' = cyclicShiftMirrorLambdaRStrand R R' S S' := by
  have hK : cyclicShiftMirrorKitRSlide R R' S S' = cyclicShiftMirrorKitRStrand R R' S S' := by
    ext
    simp only [cyclicShiftMirrorKitRSlide, cyclicShiftMirrorKitRStrand, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom]
    rw [whiskerRightEquivCounit_syllepsis_inv_eq_hexSBundleWR R R' S S', syllepsisHexSBundleWR_inv]
    bicategory
  unfold cyclicShiftMirrorLambdaRSlide cyclicShiftMirrorLambdaRStrand
  rw [hK]

/-- The kill `R' ⊗ ν_{S,Zᵐ}` of `KitLᵐ` at strand level: frames `ε₁'⁻¹`, `δ⁻¹`, `δ⁻¹`, the openings `R' ⊗ R_{S,S',R}` (f'ᵐ's `[S×Zᵐ]`) and
`R' ⊗ S_{S',R,S}` (`[Zᵐ×S]`), the four strand cancellations `syllepsisHexRStrandsW R' S S' R` (`R' ⊗ (S' ⊗ ν_{S,R})`, `R' ⊗ η_a⁻¹`,
`R' ⊗ (ν_{S,S'} ⊗ R)`), `δ` (δ = `whiskerLeftEquivCounit R' (assocCounit S S' R)`, ε₁' = `whiskerLeftEquivCounit R' (assocUnit S' R S).symm`:
CS's left-whiskered R-form, Region6c0). The mirror of `cyclicShiftKillLStrand`. -/
def cyclicShiftMirrorKillLStrand (R R' S S' : B) : (𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ R) S) ≅ 𝟙 (R' ⊗ (S ⊗ (S' ⊗ R))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (𝟙 R' ⊗ₘ braid S (S' ⊗ R)) (whiskerRightIso (whiskerLeftEquivCounit R' (assocUnit S' R S).symm).symm (𝟙 R' ⊗ₘ braid (S' ⊗ R) S)) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ (𝟙 R' ⊗ₘ assoc S' R S) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ R) S)) (whiskerLeftEquivCounit R' (assocCounit S S' R)).symm ≪⊗≫
    whiskerRightIso (whiskerLeftEquivCounit R' (assocCounit S S' R)).symm ((𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ (𝟙 R' ⊗ₘ assoc S' R S) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ R) S) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ assoc S S' R)) ≪⊗≫
    whiskerLeftIso (𝟙 R' ⊗ₘ assocInv S S' R) (whiskerRightIso (tensorLeftIso₃₃ R' (hexR S S' R)) (((𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ R) S) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)) ≫ (𝟙 R' ⊗ₘ assoc S S' R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (tensorLeftIso₃₃ R' (hexS S' R S)) (𝟙 R' ⊗ₘ assoc S S' R)) ≪⊗≫
    whiskerLeftIso (𝟙 R' ⊗ₘ assocInv S S' R) (whiskerRightIso (syllepsisHexRStrandsW R' S S' R) (𝟙 R' ⊗ₘ assoc S S' R)) ≪⊗≫
    (whiskerLeftEquivCounit R' (assocCounit S S' R)) ≪⊗≫
    Iso.refl _

/-- The block kill of `KitLᵐ` equals its strand-level form (as Isos): via `Iso.inv_eq_inv`, the bridge
`whiskerLeftEquivCounit_syllepsis_inv_eq_hexRBundleW` (Region6c0, at `(R', S, S', R)` — the mirror of 5wR2's S-form at `(R, S', S, R')`) and the generic
solved kit `syllepsisHexRBundleW_inv` (Region6c). -/
theorem cyclicShiftMirrorKillLStrand_eq (R R' S S' : B) :
    whiskerLeftEquivCounit R' (syllepsis S (S' ⊗ R)) = cyclicShiftMirrorKillLStrand R R' S S' := by
  refine Iso.ext ((Iso.inv_eq_inv _ _).mp ?_)
  rw [whiskerLeftEquivCounit_syllepsis_inv_eq_hexRBundleW, syllepsisHexRBundleW_inv]
  simp only [cyclicShiftMirrorKillLStrand, bicategoricalIsoComp, Iso.trans_inv, Iso.refl_inv, Iso.symm_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv]
  bicategory

/-- `Λᵐ_L²`: `Λᵐ_L¹` (the mirror `Region6b`) with its last cell, the block kill `R' ⊗ ν_{S,Zᵐ}`, replaced by `cyclicShiftMirrorKillLStrand`. -/
def cyclicShiftMirrorLambdaLStrand (R R' S S' : B) : braid (R' ⊗ S) (S' ⊗ R) ≫ cyclicShiftMirrorMid R R' S S' ≅ cyclicShiftMirror R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocUnit R' S (S' ⊗ R)) (braid (R' ⊗ S) (S' ⊗ R) ≫ cyclicShiftMirrorMid R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerRightIso (hexS R' S (S' ⊗ R)) (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ assocInv R' (S' ⊗ R) S) (whiskerRightIso (braidNat (braid R' (S' ⊗ R)) (𝟙 S)) ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ assocInv R' (S' ⊗ R) S ≫ braid (R' ⊗ (S' ⊗ R)) S) (whiskerRightIso (assocCounit S R' (S' ⊗ R)).symm ((𝟙 S ⊗ₘ braid R' (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ assocInv R' (S' ⊗ R) S) (whiskerRightIso (assocUnit R' (S' ⊗ R) S) (braid (R' ⊗ (S' ⊗ R)) S ≫ assocInv S R' (S' ⊗ R) ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ braid R' (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ assocInv R' (S' ⊗ R) S ≫ assoc R' (S' ⊗ R) S) (whiskerRightIso (hexS R' (S' ⊗ R) S) (assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ braid R' (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ assocInv R' (S' ⊗ R) S ≫ assoc R' (S' ⊗ R) S ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ R) S))
      (whiskerRightIso ((varSrcFirst (assocCounit R' S (S' ⊗ R)) (hexR R' S (S' ⊗ R)) :
        braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≅ assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R)).symm) ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R))) (whiskerRightIso (assocCounit R' (S' ⊗ R) S) ((𝟙 R' ⊗ₘ braid (S' ⊗ R) S) ≫ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerRightIso (cyclicShiftMirrorKillLStrand R R' S S') (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    Iso.refl _

/-- REGION 6c (mirror, L side): `Λᵐ_L¹ = Λᵐ_L²`. -/
theorem lambdaLMirror_eq_strand (R R' S S' : B) :
    cyclicShiftMirrorLambdaLSlide R R' S S' = cyclicShiftMirrorLambdaLStrand R R' S S' := by
  unfold cyclicShiftMirrorLambdaLSlide cyclicShiftMirrorLambdaLStrand
  rw [cyclicShiftMirrorKillLStrand_eq]

end BraidedMonoidalBicategory
end Cattrace
