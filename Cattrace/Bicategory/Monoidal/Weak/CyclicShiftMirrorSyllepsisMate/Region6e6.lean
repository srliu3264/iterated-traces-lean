import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6e5

/-!
# Region 6e₆ of the MIRROR mate identity: `Mᵐ₆ = Mᵐ₇` — slide_Wᵐ at strand level

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e6` (md5 b8c3e2d8) through the dictionary (`lean/.sandbox/G1/direct_plans/BB/cs/DICTIONARY.md`;
generator `gen_region6e6_mirror.py`). The fused letter `a_{S',R,R'} ⊙ b_{S',Wᵐ}` of the mirror Region6e5 is `hexRSrc S' R R' ⊙ a•_{R,R',S'}` up to the unit
`η_{R,R',S'}` (`hexRSrc S' R R' = a_{S',R,R'} ⊙ b_{S',Wᵐ} ⊙ a_{R,R',S'}`). Four rewrites at the Iso level, no coherence proof — with BB's SLOT TWINS, the moving
strand `S` being the second argument of `braidNat` in the mirror: `braidNat_conj_id_weak` (N1ᵐ), `braidNat_comp_id_weak` (N2ᵐ) of the mirror Region6e5a,
`braidNat_hexRSrc_id`, `braidNat_hexRTgt_id_expand` of the mirror Region6e5b.

* `cyclicShiftMirrorSlideWLetter R R' S' : hexRSrc S' R R' ≫ assocInv R R' S' ≅ assoc S' R R' ≫ braid S' Wᵐ` (the unit, framed);
* `cyclicShiftMirrorSlideWHex` — the slide `braidNat (a ≫ b) (𝟙 S)` at strand level: N1ᵐ along the letter iso, N2ᵐ for `hexRSrc ⊙ a•`, N1ᵐ at `hexR S' R R'`,
  the expansion across `hexRTgt S' R R'`; the remaining atoms are the letter slides `braidNat (braid S' R ⊗ₘ 𝟙 R') (𝟙 S)`, `braidNat (assoc R S' R') (𝟙 S)`,
  `braidNat (𝟙 R ⊗ₘ braid S' R') (𝟙 S)`, `braidNat (assocInv R R' S') (𝟙 S)`, the tensorators (`tensorRightComp`, `tensorLeftComp`), the whiskers
  `trWhisk (hexR S' R R') S`, `tlWhisk S (hexR S' R R')`, `trWhisk μ S`, `tlWhisk S μ`;
* `slideWMirror_eq_hex` — PROVED (the four `rw`, then `rfl`);
* `cyclicShiftMirrorSlideWStrand`, `slideWFusedMirror_eq_strand`; `cyclicShiftMirrorLambdaRCore₂`, `lambdaRMirrorCore_eq₂`; `cyclicShiftMirrorMateStrand₄` (= `Mᵐ₇`),
  `mateStrandMirror_eq₄ : cyclicShiftMirrorMateStrand₃ = cyclicShiftMirrorMateStrand₄` — PROVED (`rw` + `rfl` on the named suffixes).

The two single-strand slides inside (`braidNat (braid S' R) (𝟙 S)`, `braidNat (braid S' R') (𝟙 S)`) are exposed by the library's `braidNat_tensor_fst_right/left`
(BraidingNaturalityTensorFactor) when the mirror of 6f needs them — not here.

Dictionary of this module: the Region-6a–6c atoms and the N2 atoms of 6e₅ᵐ; `hexS R' R S' ↦ hexR S' R R'` (with `hexSSrc/hexSTgt ↦ hexRSrc/hexRTgt`),
`assocCounit S' R' R ↦ (assocUnit R R' S').symm`, `assoc S' R' R ↦ assocInv R R' S'`; the slot exchange `braidNat (𝟙 S) g ↦ braidNat gᵐ (𝟙 S)`, `tlWhisk S μ ↦ trWhisk μᵐ S`,
`trWhisk μ S ↦ tlWhisk S μᵐ`, `tensorLeftComp S g g' ↦ tensorRightComp gᵐ g'ᵐ S`, `tensorRightComp g g' S ↦ tensorLeftComp S gᵐ g'ᵐ`; the four rewrites ↦ the slot twins.
Whiskering sides and composition order unchanged; every `rfl` transcribes. Not a transcription: nothing beyond the slot exchange.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The fused letter `a_{S',R,R'} ⊙ b_{S',Wᵐ}` is `hexRSrc S' R R' ⊙ a•_{R,R',S'}` up to the unit `η_{R,R',S'}` (the mirror of `cyclicShiftSlideWLetter`). -/
def cyclicShiftMirrorSlideWLetter (R R' S' : B) :
    hexRSrc S' R R' ≫ assocInv R R' S' ≅ assoc S' R R' ≫ braid S' (R ⊗ R') :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assoc S' R R' ≫ braid S' (R ⊗ R')) ((assocUnit R R' S').symm) ≪⊗≫ Iso.refl _

/-- The slide of `S` (second slot) across the fused letter at strand level: N1ᵐ along `cyclicShiftMirrorSlideWLetter`, N2ᵐ (`hexRSrc ⊙ a•`), N1ᵐ at
`hexR S' R R'`, the expansion across `hexRTgt S' R R'` — the letter slides `braidNat (braid S' R ⊗ₘ 𝟙 R') (𝟙 S)`, `braidNat (assoc R S' R') (𝟙 S)`,
`braidNat (𝟙 R ⊗ₘ braid S' R') (𝟙 S)`, `braidNat (assocInv R R' S') (𝟙 S)` between the tensorators and the two `hexR` whiskers. -/
def cyclicShiftMirrorSlideWHex (R R' S S' : B) :
    ((assoc S' R R' ≫ braid S' (R ⊗ R')) ⊗ₘ 𝟙 S) ≫ braid ((R ⊗ R') ⊗ S') S ≅ braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ (assoc S' R R' ≫ braid S' (R ⊗ R'))) :=
  whiskerRightIso (trWhisk (cyclicShiftMirrorSlideWLetter R R' S') S).symm (braid ((R ⊗ R') ⊗ S') S) ≪≫
      (whiskerRightIso (tensorRightComp (hexRSrc S' R R') (assocInv R R' S') S).symm (braid ((R ⊗ R') ⊗ S') S) ≪≫
        squarePaste
          (whiskerRightIso (trWhisk (hexR S' R R') S) (braid (R ⊗ (R' ⊗ S')) S) ≪≫
          (whiskerRightIso (tensorRightComp (braid S' R ⊗ₘ 𝟙 R') (assoc R S' R' ≫ (𝟙 R ⊗ₘ braid S' R')) S).symm (braid (R ⊗ (R' ⊗ S')) S) ≪≫
            squarePaste (braidNat (braid S' R ⊗ₘ 𝟙 R') (𝟙 S))
              (whiskerRightIso (tensorRightComp (assoc R S' R') (𝟙 R ⊗ₘ braid S' R') S).symm (braid (R ⊗ (R' ⊗ S')) S) ≪≫
                squarePaste (braidNat (assoc R S' R') (𝟙 S)) (braidNat (𝟙 R ⊗ₘ braid S' R') (𝟙 S)) ≪≫
                whiskerLeftIso (braid ((R ⊗ S') ⊗ R') S) (tensorLeftComp S (assoc R S' R') (𝟙 R ⊗ₘ braid S' R'))) ≪≫
            whiskerLeftIso (braid ((S' ⊗ R) ⊗ R') S) (tensorLeftComp S (braid S' R ⊗ₘ 𝟙 R') (assoc R S' R' ≫ (𝟙 R ⊗ₘ braid S' R')))) ≪≫
          whiskerLeftIso (braid ((S' ⊗ R) ⊗ R') S) (tlWhisk S (hexR S' R R')).symm)
          (braidNat (assocInv R R' S') (𝟙 S)) ≪≫
        whiskerLeftIso (braid ((S' ⊗ R) ⊗ R') S) (tensorLeftComp S (hexRSrc S' R R') (assocInv R R' S'))) ≪≫
      whiskerLeftIso (braid ((S' ⊗ R) ⊗ R') S) (tlWhisk S (cyclicShiftMirrorSlideWLetter R R' S'))

/-- The fused slide at strand level (N1ᵐ, N2ᵐ, N1ᵐ at `hexR`, the expansion — BB's slot twins of Regions 6e5a/6e5b). -/
theorem slideWMirror_eq_hex (R R' S S' : B) :
    braidNat (assoc S' R R' ≫ braid S' (R ⊗ R')) (𝟙 S) = cyclicShiftMirrorSlideWHex R R' S S' := by
  rw [braidNat_conj_id_weak S (cyclicShiftMirrorSlideWLetter R R' S'), braidNat_comp_id_weak, braidNat_hexRSrc_id, braidNat_hexRTgt_id_expand]
  rfl

/-- `cyclicShiftMirrorSlideWFused` with the fused slide at strand level (`cyclicShiftMirrorSlideWHex`). -/
def cyclicShiftMirrorSlideWStrand (R R' S S' : B) :
    (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (((braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ braid ((R ⊗ R') ⊗ S') S) ≫ (assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≅ (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≫ braid (S ⊗ S') (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso
      (whiskerRightIso (tensorRightComp (assoc S' R R') (braid S' (R ⊗ R')) S) (braid ((R ⊗ R') ⊗ S') S) ≪⊗≫
      cyclicShiftMirrorSlideWHex R R' S S' ≪⊗≫
      whiskerLeftIso (braid ((S' ⊗ R) ⊗ R') S) (tensorLeftComp S (assoc S' R R') (braid S' (R ⊗ R'))).symm)
      (assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ≪⊗≫
    whiskerLeftIso (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R')) (whiskerRightIso (hexS S S' (R ⊗ R')).symm (assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≫ braid (S ⊗ S') (R ⊗ R')) (assocCounit (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

/-- The fused tail is the strand-level tail (`slideWMirror_eq_hex`). -/
theorem slideWFusedMirror_eq_strand (R R' S S' : B) :
    cyclicShiftMirrorSlideWFused R R' S S' = cyclicShiftMirrorSlideWStrand R R' S S' := by
  rw [cyclicShiftMirrorSlideWStrand, ← slideWMirror_eq_hex]
  rfl

/-- `Λᵐ_R`'s core with its tail at strand level. -/
def cyclicShiftMirrorLambdaRCore₂ (R R' S S' : B) :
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
    cyclicShiftMirrorSlideWStrand R R' S S'

/-- `cyclicShiftMirrorLambdaRCore₁ = cyclicShiftMirrorLambdaRCore₂` up to the tail. -/
theorem lambdaRMirrorCore_eq₂ (R R' S S' : B) :
    cyclicShiftMirrorLambdaRCore₁ R R' S S' = cyclicShiftMirrorLambdaRCore₂ R R' S S' := by
  rw [cyclicShiftMirrorLambdaRCore₂, ← slideWFusedMirror_eq_strand]
  rfl

/-- `Mᵐ₇`: `Mᵐ₆` with `Λᵐ_R`'s core replaced by `cyclicShiftMirrorLambdaRCore₂` (slide_Wᵐ at strand level). -/
def cyclicShiftMirrorMateStrand₄ (R R' S S' : B) :
    braid (R' ⊗ S) (S' ⊗ R) ≫ cyclicShiftMirror S S' R R' ≅ cyclicShiftMirror R R' S S' ≫ braid (S ⊗ S') (R ⊗ R') :=
  whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R)) (cyclicShiftMirrorFramedLast S S' R R') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorOpenF R R' S S') (strandBlockFramed S' R R' S ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) (cyclicShiftMirrorLambdaRCore₂ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorLambdaLCore R R' S S') (braid (S ⊗ S') (R ⊗ R')) ≪⊗≫
    Iso.refl _

/-- `Mᵐ₆ = Mᵐ₇`. -/
theorem mateStrandMirror_eq₄ (R R' S S' : B) :
    cyclicShiftMirrorMateStrand₃ R R' S S' = cyclicShiftMirrorMateStrand₄ R R' S S' := by
  unfold cyclicShiftMirrorMateStrand₃ cyclicShiftMirrorMateStrand₄
  rw [lambdaRMirrorCore_eq₂]

end BraidedMonoidalBicategory
end Cattrace
