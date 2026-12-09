import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f2e

/-!
# Region 6f₂f of the MIRROR mate identity: the Mᵐ-half, Stage 1, move S1.4aᵐ — the g'ᵐ-closing of B2ᵐ moved to the end

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f2f` (md5 a0b5ad17; generator `gen_region6f2f_mirror.py`). `Λᵐ_R`'s core ends (inside
`cyclicShiftMirrorSlideWStrand₂`) with brick B2ᵐ inverted: BB's B2ᵐ is the UNITS form (`varTgtFirst (assocCounit S S' Wᵐ)` of node F's HalfL-opening of `g'ᵐ`
followed by four unit cells — CR's B4 pattern at `(S', S, R', R)`, the exchange B2 ↔ B3 of the mirror), so where CS splits his tail into the pre-part, B2's two
Head/Tail-mate frame cells and the g'-closing, the mirror splits into the pre-part, ONE packaged units cell and the g'ᵐ-closing:

* `cyclicShiftMirrorSlideWStrand₂Pre`, `cyclicShiftMirrorGUnits` (the package: `ε⁻¹_{S,S',Wᵐ}` and B2ᵐ's four units, under `MIDpreᵐ ◁`), `cyclicShiftMirrorGClose`
  (node F's HalfL-opening of `g'ᵐ` inverted, under `MIDRESTᵐ ◁`), `slideWStrandMirror₂_split` — PROVED (`varTgtFirst` unfolded, coherence);
* `cyclicShiftMirrorLambdaRCore₄RestPre`, `lambdaRMirrorCore₄Rest_split`; `cyclicShiftMirrorMiddlePSide`, `cyclicShiftMirrorMiddleM₄'`, `middleMMirror₄_regroup`;
* `cyclicShiftMirrorMiddleM₅ : Word₀ᵐ ≅ Word₅ᵐ` — `Xᵐ_M` after S1.4a; `middleMMirror_eq₅ : cyclicShiftMirrorMiddleM₄ = cyclicShiftMirrorMiddleM₅` — PROVED (one pinned
  interchange: the closing, on the `g'ᵐ`-factor, past `cyclicShiftMirrorMiddlePSide`, on the `Pᵐ`-factor).

Dictionary of this module: the Region-6a–6c and F/G atoms at `(R, R', S, S')`; CS's `GFrame₁ ≪⊗≫ GFrame₂ ↦ cyclicShiftMirrorGUnits`, `GClose ↦ cyclicShiftMirrorGClose`
(`blockBraidFramedIso R' R S' S ≪≫ Front' ◁ blockBraidFramedToHalfR R' R S' S ▷ Back' ↦ … S S' R R' … ToHalfL …`), the B1 Head/Tail pair ↦ `cyclicShiftMirrorHalfLToHex`
(the mirror Region6f2c) wherever carried along; `MIDREST = b_{S,R'⊗Z} ⊙ (a•_{R',R,S'} ⊗ S) ⊙ a_{W,S',S} ↦ MIDRESTᵐ = b_{Zᵐ⊗R',S} ⊙ (S ⊗ a_{S',R,R'}) ⊙ a•_{S,S',Wᵐ}`.
The `rfl`-free proofs transcribe (the split by coherence, the regroup by coherence, the interchange pinned on the same cell).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The strand tail before B2ᵐ's cells: the fused slide at strand level, whiskered by RESTᵐ (the mirror of CS's `cyclicShiftSlideWStrand₂Pre`). -/
def cyclicShiftMirrorSlideWStrand₂Pre (R R' S S' : B) :
    (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (((braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ braid ((R ⊗ R') ⊗ S') S) ≫ (assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≅
      (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R')) ≫ (hexSTgt S S' (R ⊗ R') ≫ assoc (R ⊗ R') S S') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso
      (whiskerRightIso (tensorRightComp (assoc S' R R') (braid S' (R ⊗ R')) S) (braid ((R ⊗ R') ⊗ S') S) ≪⊗≫
      cyclicShiftMirrorSlideWHex R R' S S' ≪⊗≫
      whiskerLeftIso (braid ((S' ⊗ R) ⊗ R') S) (tensorLeftComp S (assoc S' R R') (braid S' (R ⊗ R'))).symm)
      (assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

/-- B2ᵐ's units remainder as ONE cell: the counit `ε⁻¹_{S,S',Wᵐ}` of `varTgtFirst`, then the four unit cells of B2ᵐ (CR's B4 pattern at `(S', S, R', R)`), under
`MIDpreᵐ ◁` — from `g'ᵐ`'s opened word `hexSTgt S S' Wᵐ ⊙ a_{Wᵐ,S,S'}` to node F's HalfL word of `g'ᵐ` in its frame, after `a•_{S,S',Wᵐ}`. Where CS has B2's two
frame cells `cyclicShiftGFrame₁`, `cyclicShiftGFrame₂` (Head/Tail mates), the mirror has this one packaged cell (the exchange B2 ↔ B3 of the mirror). -/
def cyclicShiftMirrorGUnits (R R' S S' : B) :
    (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R')) ≫ (hexSTgt S S' (R ⊗ R') ≫ assoc (R ⊗ R') S S') ≅ (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≫ (blockBraidFront S S' R R' ≫ blockBraidHalfL S S' R R' ≫ blockBraidBack S S' R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R')) (whiskerRightIso (assocCounit S S' (R ⊗ R')).symm (hexSTgt S S' (R ⊗ R') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))
      ((Iso.refl ((assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ braid S' (R ⊗ R')) ≫ assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S')) ≫ assoc (R ⊗ R') S S') ≪⊗≫ (whiskerLeftIso (assoc S S' (R ⊗ R')) (whiskerRightIso (whiskerLeftEquivCounit S (assocCounit S' R R')).symm (hexSTgt S S' (R ⊗ R') ≫ assoc (R ⊗ R') S S'))) ≪⊗≫ (whiskerLeftIso (assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R')) (whiskerRightIso (assocCounit S (S' ⊗ R) R').symm ((𝟙 S ⊗ₘ assoc S' R R') ≫ hexSTgt S S' (R ⊗ R') ≫ assoc (R ⊗ R') S S'))) ≪⊗≫ (whiskerLeftIso (blockBraidFront S S' R R' ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ hexSTgt S S' (R ⊗ R')) (whiskerRightIso (whiskerRightEquivCounit (assocUnit R R' S).symm S').symm (assoc (R ⊗ R') S S'))) ≪⊗≫ (whiskerLeftIso (blockBraidFront S S' R R' ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ hexSTgt S S' (R ⊗ R') ≫ (assoc R R' S ⊗ₘ 𝟙 S')) (whiskerRightIso (assocUnit R (R' ⊗ S) S') ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S'))) ≪⊗≫ Iso.refl (blockBraidFront S S' R R' ≫ blockBraidHalfL S S' R R' ≫ blockBraidBack S S' R R') :
        (assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ braid S' (R ⊗ R')) ≫ assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S')) ≫ assoc (R ⊗ R') S S' ≅ blockBraidFront S S' R R' ≫ blockBraidHalfL S S' R R' ≫ blockBraidBack S S' R R')) ≪⊗≫
    Iso.refl _

/-- The g'ᵐ-closing proper: node F's HalfL-opening of `g'ᵐ` inverted, under `MIDRESTᵐ ◁` (the mirror of CS's `cyclicShiftGClose`). -/
def cyclicShiftMirrorGClose (R R' S S' : B) :
    (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≫ (blockBraidFront S S' R R' ≫ blockBraidHalfL S S' R R' ≫ blockBraidBack S S' R R') ≅ (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≫ braid (S ⊗ S') (R ⊗ R') :=
  whiskerLeftIso (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) (blockBraidFramedIso S S' R R' ≪≫
        whiskerLeftIso (blockBraidFront S S' R R')
          (whiskerRightIso (blockBraidFramedToHalfL S S' R R') (blockBraidBack S S' R R'))).symm

/-- The strand tail is its pre-part, the packaged units and the g'ᵐ-closing (`varTgtFirst` unfolded; coherence). -/
theorem slideWStrandMirror₂_split (R R' S S' : B) :
    cyclicShiftMirrorSlideWStrand₂ R R' S S' =
      cyclicShiftMirrorSlideWStrand₂Pre R R' S S' ≪⊗≫ cyclicShiftMirrorGUnits R R' S S' ≪⊗≫ cyclicShiftMirrorGClose R R' S S' := by
  ext
  simp only [cyclicShiftMirrorSlideWStrand₂, cyclicShiftMirrorSlideWStrand₂Pre, cyclicShiftMirrorGUnits, cyclicShiftMirrorGClose, varTgtFirst,
    bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `Λᵐ_R`'s core₄Rest before B2ᵐ's cells. -/
def cyclicShiftMirrorLambdaRCore₄RestPre (R R' S S' : B) :
    ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S') ≅ (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R')) ≫ (hexSTgt S S' (R ⊗ R') ≫ assoc (R ⊗ R') S S') :=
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
    cyclicShiftMirrorSlideWStrand₂Pre R R' S S'

/-- `Λᵐ_R`'s core₄Rest is its pre-part followed by B2ᵐ's packaged units and the g'ᵐ-closing. -/
theorem lambdaRMirrorCore₄Rest_split (R R' S S' : B) :
    cyclicShiftMirrorLambdaRCore₄Rest R R' S S' =
      cyclicShiftMirrorLambdaRCore₄RestPre R R' S S' ≪⊗≫ cyclicShiftMirrorGUnits R R' S S' ≪⊗≫ cyclicShiftMirrorGClose R R' S S' := by
  rw [cyclicShiftMirrorLambdaRCore₄Rest, slideWStrandMirror₂_split]
  ext
  simp only [cyclicShiftMirrorLambdaRCore₄RestPre, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The Pᵐ-side cells of `Xᵐ_M⁴` after the g'ᵐ-closing, as one iso: `Λᵐ_L`-core₃Pre, B5ᵐ's units inverted, `HexToHalf`, the second stage. -/
def cyclicShiftMirrorMiddlePSide (R R' S S' : B) :
    (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) ≫ (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≅ (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R')) :=
  Iso.refl _ ≪⊗≫ cyclicShiftMirrorLambdaLCore₃Pre R R' S S' ≪⊗≫
    whiskerRightIso (assocUnit R' S (S' ⊗ R)).symm (hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    whiskerRightIso (assocCounit (R' ⊗ S) S' R).symm (hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (strandBlockHexToHalf R' S S' R) (assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (strandBlockHalfToWord R' S S' R) (assocInv S S' (R ⊗ R'))) ≪⊗≫
    Iso.refl _

/-- `Xᵐ_M` after S1.4a: the g'ᵐ-closing moved past the Pᵐ-side cells. -/
def cyclicShiftMirrorMiddleM₅ (R R' S S' : B) : cyclicShiftMirrorOpenWord₀ R R' S S' ≅ cyclicShiftMirrorOpenWord₅ R R' S S' :=

  Iso.refl _ ≪⊗≫ whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R)
      (whiskerLeftIso (assocInv (S' ⊗ R) R' S) (whiskerRightIso (strandBlockNestedRest S' R R' S).symm (assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R) (whiskerRightIso (blockBraidHalfLToWordL R' S S' R).symm (blockBraidBack R' S S' R))) (assocInv (S' ⊗ R) R' S ≫ ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorHalfLToHex R R' S S') (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) (cyclicShiftMirrorLambdaRCore₄RestPre R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) (cyclicShiftMirrorGUnits R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorMiddlePSide R R' S S') (blockBraidFront S S' R R' ≫ blockBraidHalfL S S' R R' ≫ blockBraidBack S S' R R') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R')) (blockBraidFramedIso S S' R R' ≪≫ whiskerLeftIso (blockBraidFront S S' R R') (whiskerRightIso (blockBraidFramedToHalfL S S' R R') (blockBraidBack S S' R R'))).symm ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R'))
      (blockBraidFramedIso S S' R R' ≪≫
        whiskerLeftIso (blockBraidFront S S' R R') (whiskerRightIso (blockBraidOpenL S S' R R') (blockBraidBack S S' R R'))) ≪⊗≫
    Iso.refl _

/-- `Xᵐ_M⁴` with its Pᵐ-side cells regrouped into `cyclicShiftMirrorMiddlePSide`. -/
def cyclicShiftMirrorMiddleM₄' (R R' S S' : B) : cyclicShiftMirrorOpenWord₀ R R' S S' ≅ cyclicShiftMirrorOpenWord₅ R R' S S' :=

  Iso.refl _ ≪⊗≫ whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R)
      (whiskerLeftIso (assocInv (S' ⊗ R) R' S) (whiskerRightIso (strandBlockNestedRest S' R R' S).symm (assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R) (whiskerRightIso (blockBraidHalfLToWordL R' S S' R).symm (blockBraidBack R' S S' R))) (assocInv (S' ⊗ R) R' S ≫ ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorHalfLToHex R R' S S') (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) (cyclicShiftMirrorLambdaRCore₄Rest R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorMiddlePSide R R' S S') (braid (S ⊗ S') (R ⊗ R')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R'))
      (blockBraidFramedIso S S' R R' ≪≫
        whiskerLeftIso (blockBraidFront S S' R R') (whiskerRightIso (blockBraidOpenL S S' R R') (blockBraidBack S S' R R'))) ≪⊗≫
    Iso.refl _

/-- The five Pᵐ-side cells of `Xᵐ_M⁴` are `cyclicShiftMirrorMiddlePSide` whiskered by `g'ᵐ`. -/
theorem middleMMirror₄_regroup (R R' S S' : B) : cyclicShiftMirrorMiddleM₄ R R' S S' = cyclicShiftMirrorMiddleM₄' R R' S S' := by
  ext
  simp only [cyclicShiftMirrorMiddleM₄, cyclicShiftMirrorMiddleM₄', cyclicShiftMirrorMiddlePSide, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

set_option maxHeartbeats 1000000 in
/-- S1.4aᵐ: the g'ᵐ-closing (on the g'ᵐ-factor only) commutes past the Pᵐ-side cells — one pinned interchange. -/
theorem middleMMirror_eq₅ (R R' S S' : B) : cyclicShiftMirrorMiddleM₄ R R' S S' = cyclicShiftMirrorMiddleM₅ R R' S S' := by
  rw [middleMMirror₄_regroup]
  unfold cyclicShiftMirrorMiddleM₄' cyclicShiftMirrorMiddleM₅
  rw [lambdaRMirrorCore₄Rest_split]
  ext
  simp only [cyclicShiftMirrorGClose, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  calc _ = 𝟙 (cyclicShiftMirrorOpenWord₀ R R' S S') ⊗≫ (blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ◁ (assocInv (S' ⊗ R) R' S ◁ ((strandBlockNestedRest S' R R' S).inv ▷ assocInv R R' (S ⊗ S'))) ⊗≫ (blockBraidFront R' S S' R ◁ (blockBraidHalfLToWordL R' S S' R).inv ▷ blockBraidBack R' S S' R) ▷ (assocInv (S' ⊗ R) R' S ≫ ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≫ assocInv R R' (S ⊗ S')) ⊗≫ (cyclicShiftMirrorHalfLToHex R R' S S').hom ▷ (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≫ assocInv R R' (S ⊗ S')) ⊗≫ (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) ◁ (cyclicShiftMirrorLambdaRCore₄RestPre R R' S S').hom ⊗≫
        (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) ◁ (cyclicShiftMirrorGUnits R R' S S').hom ⊗≫
        (((assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) ≫ (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ◁ (blockBraidFront S S' R R' ◁ (blockBraidFramedToHalfL S S' R R').inv ▷ blockBraidBack S S' R R' ≫ (blockBraidFramedIso S S' R R').inv) ≫ (cyclicShiftMirrorMiddlePSide R R' S S').hom ▷ braid (S ⊗ S') (R ⊗ R')) ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R')) ◁ ((blockBraidFramedIso S S' R R').hom ≫ blockBraidFront S S' R R' ◁ (blockBraidOpenL S S' R R').hom ▷ blockBraidBack S S' R R') ⊗≫ 𝟙 (cyclicShiftMirrorOpenWord₅ R R' S S') := by bicategory
    _ = 𝟙 (cyclicShiftMirrorOpenWord₀ R R' S S') ⊗≫ (blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ◁ (assocInv (S' ⊗ R) R' S ◁ ((strandBlockNestedRest S' R R' S).inv ▷ assocInv R R' (S ⊗ S'))) ⊗≫ (blockBraidFront R' S S' R ◁ (blockBraidHalfLToWordL R' S S' R).inv ▷ blockBraidBack R' S S' R) ▷ (assocInv (S' ⊗ R) R' S ≫ ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≫ assocInv R R' (S ⊗ S')) ⊗≫ (cyclicShiftMirrorHalfLToHex R R' S S').hom ▷ (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≫ assocInv R R' (S ⊗ S')) ⊗≫ (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) ◁ (cyclicShiftMirrorLambdaRCore₄RestPre R R' S S').hom ⊗≫
        (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) ◁ (cyclicShiftMirrorGUnits R R' S S').hom ⊗≫
        ((cyclicShiftMirrorMiddlePSide R R' S S').hom ▷ (blockBraidFront S S' R R' ≫ blockBraidHalfL S S' R R' ≫ blockBraidBack S S' R R') ≫ (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R')) ◁ (blockBraidFront S S' R R' ◁ (blockBraidFramedToHalfL S S' R R').inv ▷ blockBraidBack S S' R R' ≫ (blockBraidFramedIso S S' R R').inv)) ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R')) ◁ ((blockBraidFramedIso S S' R R').hom ≫ blockBraidFront S S' R R' ◁ (blockBraidOpenL S S' R R').hom ▷ blockBraidBack S S' R R') ⊗≫ 𝟙 (cyclicShiftMirrorOpenWord₅ R R' S S') := by rw [whisker_exchange (cyclicShiftMirrorMiddlePSide R R' S S').hom (blockBraidFront S S' R R' ◁ (blockBraidFramedToHalfL S S' R R').inv ▷ blockBraidBack S S' R R' ≫ (blockBraidFramedIso S S' R R').inv)]
    _ = _ := by bicategory

end BraidedMonoidalBicategory
end Cattrace
