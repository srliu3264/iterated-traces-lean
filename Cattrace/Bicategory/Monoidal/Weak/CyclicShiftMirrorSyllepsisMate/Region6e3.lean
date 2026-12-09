import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6e6
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6eB2

/-!
# Region 6e₃ of the MIRROR mate identity: `Mᵐ₇ = Mᵐ₈ = Mᵐ₉` — the closing of `g'ᵐ` in node F's HalfL form (brick B2ᵐ)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e3` (md5 dde49a2b) through the dictionary (generator `gen_region6e3_mirror.py`). The last two
cells of the strand tail (`cyclicShiftMirrorSlideWStrand`, the mirror Region6e6) are KitRᵐ¹'s closing of `g'ᵐ`: `S⁻¹_{S,S',Wᵐ} ▷ a_{Wᵐ,S,S'}` then
`(a•_{S,S',Wᵐ} ⊙ g'ᵐ) ◁ ε_{Wᵐ,S,S'}`, whiskered on the left by `b_{Zᵐ⊗R',S} ⊙ (S ⊗ a_{S',R,R'})`. BB's `cyclicShiftMirrorOpenG_symm` (Region6eB2) says they are
`(cyclicShiftMirrorOpenG R R' S S').symm`; brick B2ᵐ (`cyclicShiftMirrorOpenG_eq_blockBraidFramedToHalfL`) writes `cyclicShiftMirrorOpenG` as
`varTgtFirst (assocCounit S S' Wᵐ)` of node F's LEFT-first opening `blockBraidFramedIso S S' R R' ≪≫ Front ◁ blockBraidFramedToHalfL S S' R R' ▷ Back`
followed by the four unit cancellations (CR's B4 at `(S', S, R', R)`) — by BB's exchange, units only where the lower chain's B2 has pentagon mates.

* `cyclicShiftMirrorSlideWStrand₁` — the tail with the two cells replaced by `(cyclicShiftMirrorOpenG R R' S S').symm` (whiskered); `slideWStrandMirror_eq₁` — PROVED
  (`rw [cyclicShiftMirrorOpenG_symm]`, coherence);
* `cyclicShiftMirrorSlideWStrand₂` — the tail with `(B2ᵐ's right-hand side).symm` in that place; `slideWStrandMirror_eq₂` — PROVED (`rw [B2ᵐ]`);
* `cyclicShiftMirrorLambdaRCore₃`, `cyclicShiftMirrorLambdaRCore₄`, `lambdaRMirrorCore_eq₃/₄` (suffix `rw` + `rfl`); `cyclicShiftMirrorMateStrand₅` (= `Mᵐ₈`),
  `cyclicShiftMirrorMateStrand₆` (= `Mᵐ₉`: `g'ᵐ` in F's HalfL form at the END), `mateStrandMirror_eq₅`, `mateStrandMirror_eq₆` — PROVED.

Dictionary of this module: the Region-6a–6c atoms and the N2 atoms of 6e₅ᵐ; `cyclicShiftOpenG ↦ cyclicShiftMirrorOpenG`, `cyclicShiftOpenG_symm ↦
cyclicShiftMirrorOpenG_symm`, CR's B2 ↦ BB's B2ᵐ with F's HalfL form in place of CS's HalfR text (the one non-textual piece: B2ᵐ's right-hand side is
`varTgtFirst (assocCounit S S' Wᵐ) ((F ≪⊗≫ U₄⁻¹ ≪⊗≫ U₃⁻¹ ≪⊗≫ U₂⁻¹ ≪⊗≫ U₁⁻¹ ≪⊗≫ 𝟙) ≪≫ α)`, not the image of CR's `Front' ◁ ToHalfR ▷ Back'` with mates);
the `rw`s and the one coherence step transcribe.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The strand tail with the closing of `g'ᵐ` folded into `(cyclicShiftMirrorOpenG R R' S S').symm`. -/
def cyclicShiftMirrorSlideWStrand₁ (R R' S S' : B) :
    (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (((braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ braid ((R ⊗ R') ⊗ S') S) ≫ (assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≅ (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≫ braid (S ⊗ S') (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso
      (whiskerRightIso (tensorRightComp (assoc S' R R') (braid S' (R ⊗ R')) S) (braid ((R ⊗ R') ⊗ S') S) ≪⊗≫
      cyclicShiftMirrorSlideWHex R R' S S' ≪⊗≫
      whiskerLeftIso (braid ((S' ⊗ R) ⊗ R') S) (tensorLeftComp S (assoc S' R R') (braid S' (R ⊗ R'))).symm)
      (assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ≪⊗≫
    whiskerLeftIso (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R')) (cyclicShiftMirrorOpenG R R' S S').symm ≪⊗≫
    Iso.refl _

/-- `cyclicShiftMirrorOpenG_symm`, whiskered: the two closing cells are `(cyclicShiftMirrorOpenG).symm`. -/
theorem slideWStrandMirror_eq₁ (R R' S S' : B) :
    cyclicShiftMirrorSlideWStrand R R' S S' = cyclicShiftMirrorSlideWStrand₁ R R' S S' := by
  unfold cyclicShiftMirrorSlideWStrand cyclicShiftMirrorSlideWStrand₁
  rw [cyclicShiftMirrorOpenG_symm]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The strand tail with the closing of `g'ᵐ` in node F's HalfL form (brick B2ᵐ, inverted). -/
def cyclicShiftMirrorSlideWStrand₂ (R R' S S' : B) :
    (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (((braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ braid ((R ⊗ R') ⊗ S') S) ≫ (assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≅ (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≫ braid (S ⊗ S') (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso
      (whiskerRightIso (tensorRightComp (assoc S' R R') (braid S' (R ⊗ R')) S) (braid ((R ⊗ R') ⊗ S') S) ≪⊗≫
      cyclicShiftMirrorSlideWHex R R' S S' ≪⊗≫
      whiskerLeftIso (braid ((S' ⊗ R) ⊗ R') S) (tensorLeftComp S (assoc S' R R') (braid S' (R ⊗ R'))).symm)
      (assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ≪⊗≫
    whiskerLeftIso (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R'))
      (varTgtFirst (assocCounit S S' (R ⊗ R'))
          (((blockBraidFramedIso S S' R R' ≪≫
            whiskerLeftIso (blockBraidFront S S' R R')
              (whiskerRightIso (blockBraidFramedToHalfL S S' R R') (blockBraidBack S S' R R'))) ≪⊗≫
            (whiskerLeftIso (blockBraidFront S S' R R' ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ hexSTgt S S' (R ⊗ R') ≫ (assoc R R' S ⊗ₘ 𝟙 S')) (whiskerRightIso (assocUnit R (R' ⊗ S) S') ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S'))).symm ≪⊗≫
            (whiskerLeftIso (blockBraidFront S S' R R' ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ hexSTgt S S' (R ⊗ R')) (whiskerRightIso (whiskerRightEquivCounit (assocUnit R R' S).symm S').symm (assoc (R ⊗ R') S S'))).symm ≪⊗≫
            (whiskerLeftIso (assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R')) (whiskerRightIso (assocCounit S (S' ⊗ R) R').symm ((𝟙 S ⊗ₘ assoc S' R R') ≫ hexSTgt S S' (R ⊗ R') ≫ assoc (R ⊗ R') S S'))).symm ≪⊗≫
            (whiskerLeftIso (assoc S S' (R ⊗ R')) (whiskerRightIso (whiskerLeftEquivCounit S (assocCounit S' R R')).symm (hexSTgt S S' (R ⊗ R') ≫ assoc (R ⊗ R') S S'))).symm ≪⊗≫
            Iso.refl ((assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ braid S' (R ⊗ R')) ≫ assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S')) ≫ assoc (R ⊗ R') S S')) ≪≫
          α_ (assoc S S' (R ⊗ R')) ((𝟙 S ⊗ₘ braid S' (R ⊗ R')) ≫ assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S')) (assoc (R ⊗ R') S S'))).symm ≪⊗≫
    Iso.refl _

/-- Brick B2ᵐ inside the tail. -/
theorem slideWStrandMirror_eq₂ (R R' S S' : B) :
    cyclicShiftMirrorSlideWStrand₁ R R' S S' = cyclicShiftMirrorSlideWStrand₂ R R' S S' := by
  unfold cyclicShiftMirrorSlideWStrand₁ cyclicShiftMirrorSlideWStrand₂
  rw [cyclicShiftMirrorOpenG_eq_blockBraidFramedToHalfL]

/-- `Λᵐ_R`'s core with the closing of `g'ᵐ` folded (`cyclicShiftMirrorSlideWStrand₁`). -/
def cyclicShiftMirrorLambdaRCore₃ (R R' S S' : B) :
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
    cyclicShiftMirrorSlideWStrand₁ R R' S S'

/-- `cyclicShiftMirrorLambdaRCore₂ = cyclicShiftMirrorLambdaRCore₃` up to the tail. -/
theorem lambdaRMirrorCore_eq₃ (R R' S S' : B) :
    cyclicShiftMirrorLambdaRCore₂ R R' S S' = cyclicShiftMirrorLambdaRCore₃ R R' S S' := by
  rw [cyclicShiftMirrorLambdaRCore₃, ← slideWStrandMirror_eq₁]
  rfl

/-- `Λᵐ_R`'s core with the closing of `g'ᵐ` in node F's HalfL form (`cyclicShiftMirrorSlideWStrand₂`). -/
def cyclicShiftMirrorLambdaRCore₄ (R R' S S' : B) :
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
    cyclicShiftMirrorSlideWStrand₂ R R' S S'

/-- `cyclicShiftMirrorLambdaRCore₃ = cyclicShiftMirrorLambdaRCore₄` up to the tail. -/
theorem lambdaRMirrorCore_eq₄ (R R' S S' : B) :
    cyclicShiftMirrorLambdaRCore₃ R R' S S' = cyclicShiftMirrorLambdaRCore₄ R R' S S' := by
  rw [cyclicShiftMirrorLambdaRCore₄, ← slideWStrandMirror_eq₂]
  rfl

/-- `Mᵐ₈`: `Mᵐ₇` with the closing of `g'ᵐ` folded into `(cyclicShiftMirrorOpenG).symm`. -/
def cyclicShiftMirrorMateStrand₅ (R R' S S' : B) :
    braid (R' ⊗ S) (S' ⊗ R) ≫ cyclicShiftMirror S S' R R' ≅ cyclicShiftMirror R R' S S' ≫ braid (S ⊗ S') (R ⊗ R') :=
  whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R)) (cyclicShiftMirrorFramedLast S S' R R') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorOpenF R R' S S') (strandBlockFramed S' R R' S ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) (cyclicShiftMirrorLambdaRCore₃ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorLambdaLCore R R' S S') (braid (S ⊗ S') (R ⊗ R')) ≪⊗≫
    Iso.refl _

/-- `Mᵐ₇ = Mᵐ₈`. -/
theorem mateStrandMirror_eq₅ (R R' S S' : B) :
    cyclicShiftMirrorMateStrand₄ R R' S S' = cyclicShiftMirrorMateStrand₅ R R' S S' := by
  unfold cyclicShiftMirrorMateStrand₄ cyclicShiftMirrorMateStrand₅
  rw [lambdaRMirrorCore_eq₃]

/-- `Mᵐ₉`: `Mᵐ₈` with `g'ᵐ`'s closing in node F's HalfL form (brick B2ᵐ) — `g'ᵐ` in F's form at the END. -/
def cyclicShiftMirrorMateStrand₆ (R R' S S' : B) :
    braid (R' ⊗ S) (S' ⊗ R) ≫ cyclicShiftMirror S S' R R' ≅ cyclicShiftMirror R R' S S' ≫ braid (S ⊗ S') (R ⊗ R') :=
  whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R)) (cyclicShiftMirrorFramedLast S S' R R') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorOpenF R R' S S') (strandBlockFramed S' R R' S ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) (cyclicShiftMirrorLambdaRCore₄ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorLambdaLCore R R' S S') (braid (S ⊗ S') (R ⊗ R')) ≪⊗≫
    Iso.refl _

/-- `Mᵐ₈ = Mᵐ₉`. -/
theorem mateStrandMirror_eq₆ (R R' S S' : B) :
    cyclicShiftMirrorMateStrand₅ R R' S S' = cyclicShiftMirrorMateStrand₆ R R' S S' := by
  unfold cyclicShiftMirrorMateStrand₅ cyclicShiftMirrorMateStrand₆
  rw [lambdaRMirrorCore_eq₄]

end BraidedMonoidalBicategory
end Cattrace
