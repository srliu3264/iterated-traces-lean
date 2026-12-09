import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f2e

/-!
# Region 6f₂f: the M-half, Stage 1, move S1.4a — the g'-closing of B2 moved to the end

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-11-18; DESIGN57.md §7.5.D'). `Λ_R`'s core ends (inside
`cyclicShiftSlideWStrand₂`) with brick B2 inverted: the two frame cells `blockBraidHalfRBackTailMate⁻¹`, `blockBraidAssocFrontHalfRHead⁻¹` and then the
g'-closing proper, node F's HalfR-opening of `g'` inverted under `MIDREST ◁` (`cyclicShiftGClose`). The closing acts on the `g'`-factor only, while the
five P-side cells that follow in `X_M⁴` (`Λ_L`-core₃Pre, B5's units, `blockStrandHexToHalf`, `blockStrandHalfToWord` — regrouped as one iso
`cyclicShiftMiddlePSide : a•_{Z,S,R'} ⊙ hexRTgt ⊙ MIDREST ≅ P-word`) act on the `P`-factor: one interchange moves the closing to just before `O₅`'s g'-opening.

* `cyclicShiftSlideWStrand₂Pre`, `cyclicShiftGFrame₁`, `cyclicShiftGFrame₂`, `cyclicShiftGClose`, `slideWStrand₂_split`;
* `cyclicShiftLambdaRCore₄RestPre`, `lambdaRCore₄Rest_split`; `cyclicShiftMiddlePSide`, `cyclicShiftMiddleM₄'`, `middleM₄_regroup`;
* `cyclicShiftMiddleM₅ : Word₀ ≅ Word₅` — `X_M` after S1.4a; `middleM_eq₅ : cyclicShiftMiddleM₄ = cyclicShiftMiddleM₅` — PROVED.

Mirror (BB) / Θ-half (CR): the same with B4's units form on the Θ side (CR's S1.4). Next (S1.4b): `blockBraidFramedIso'⁻¹ ; blockBraidFramedIso'` and
`blockBraidFramedToHalfR'⁻¹ ; blockBraidFramedToHalfR'` cancel against `O₅`'s g'-opening; `Front' ◁ blockBraidHalfRToWordR' ▷ Back'` remains — Stage 1 complete.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The strand tail before B2's cells: the fused slide at strand level, whiskered by REST. -/
def cyclicShiftSlideWStrand₂Pre (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv R' R S') ≫ (((𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ braid S (S' ⊗ (R' ⊗ R))) ≫ (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ≅ (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ≫ (hexRTgt (R' ⊗ R) S' S ≫ assocInv S' S (R' ⊗ R)) :=

  Iso.refl _ ≪⊗≫
    whiskerRightIso
      (whiskerRightIso (tensorLeftComp S (assocInv R' R S') (braid (R' ⊗ R) S')) (braid S (S' ⊗ (R' ⊗ R))) ≪⊗≫
      cyclicShiftSlideWHex R R' S S' ≪⊗≫
      whiskerLeftIso (braid S (R' ⊗ (R ⊗ S'))) (tensorRightComp (assocInv R' R S') (braid (R' ⊗ R) S') S).symm)
      (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

/-- B2's tail frame cell inverted, in the chain's frame. -/
def cyclicShiftGFrame₁ (R R' S S' : B) :
    (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ≫ (hexRTgt (R' ⊗ R) S' S ≫ assocInv S' S (R' ⊗ R)) ≅ (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ≫ (hexRTgt (R' ⊗ R) S' S ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S) :=
  whiskerLeftIso (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerLeftIso (hexRTgt (R' ⊗ R) S' S) (blockBraidHalfRBackTailMate R R' S S').symm)

/-- B2's head frame cell inverted, in the chain's frame. -/
def cyclicShiftGFrame₂ (R R' S S' : B) :
    (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ≫ (hexRTgt (R' ⊗ R) S' S ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S) ≅
      (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ≫ ((assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ≫ hexRTgt (R' ⊗ R) S' S ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso (blockBraidAssocFrontHalfRHead R R' S S').symm (hexRTgt (R' ⊗ R) S' S ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S)) ≪⊗≫
    Iso.refl _

/-- The g'-closing proper: node F's HalfR-opening of `g'` inverted, under `MIDREST ◁`. -/
def cyclicShiftGClose (R R' S S' : B) :
    (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≫ (blockBraidFront R' R S' S ≫ blockBraidHalfR R' R S' S ≫ blockBraidBack R' R S' S) ≅ (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≫ braid (R' ⊗ R) (S' ⊗ S) :=
  whiskerLeftIso (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) (blockBraidFramedIso R' R S' S ≪≫ whiskerLeftIso (blockBraidFront R' R S' S) (whiskerRightIso (blockBraidFramedToHalfR R' R S' S) (blockBraidBack R' R S' S))).symm

/-- The strand tail is its pre-part, the two frame cells and the g'-closing. -/
theorem slideWStrand₂_split (R R' S S' : B) :
    cyclicShiftSlideWStrand₂ R R' S S' =
      cyclicShiftSlideWStrand₂Pre R R' S S' ≪⊗≫ cyclicShiftGFrame₁ R R' S S' ≪⊗≫ cyclicShiftGFrame₂ R R' S S' ≪⊗≫ cyclicShiftGClose R R' S S' := by
  ext
  simp only [cyclicShiftSlideWStrand₂, cyclicShiftSlideWStrand₂Pre, cyclicShiftGFrame₁, cyclicShiftGFrame₂, cyclicShiftGClose, bicategoricalIsoComp,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv]
  bicategory

/-- `Λ_R`'s core₄Rest before B2's cells. -/
def cyclicShiftLambdaRCore₄RestPre (R R' S S' : B) :
    ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R ≅ (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ≫ (hexRTgt (R' ⊗ R) S' S ≫ assocInv S' S (R' ⊗ R)) :=
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) (assocCounit (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) (assocUnit S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R)) (whiskerRightIso (whiskerLeftEquivCounit S' (assocCounit S R' R)).symm (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) (whiskerRightIso (syllepsisHexRStrandsW S' S R' R).symm ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ (braid S R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R))) (whiskerRightIso (tensorLeftIso₃₃ S' (hexS R' R S)).symm ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) (whiskerRightIso (tensorLeftIso₃₃ S' (hexR S R' R)).symm (((𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R)) (whiskerRightIso (whiskerLeftEquivCounit S' (assocCounit S R' R)) ((𝟙 S' ⊗ₘ braid S (R' ⊗ R)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ braid S (R' ⊗ R)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S)) (whiskerRightIso (whiskerLeftEquivCounit S' (assocCounit S R' R)) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ braid S (R' ⊗ R))) (whiskerRightIso (whiskerLeftEquivCounit S' (assocUnit R' R S).symm) ((𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ braid S (R' ⊗ R))) (whiskerRightIso (assocCounit S' (R' ⊗ R) S).symm ((𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S')) ≫ assocInv S S' (R' ⊗ R))
      (whiskerRightIso (hexR S S' (R' ⊗ R)).symm
        (assocInv S' (R' ⊗ R) S ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S'))
      (whiskerRightIso (assocCounit S S' (R' ⊗ R))
        (braid S (S' ⊗ (R' ⊗ R)) ≫ assoc S' (R' ⊗ R) S ≫ assocInv S' (R' ⊗ R) S ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫
          assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S')) ≫ braid S (S' ⊗ (R' ⊗ R)))
      (whiskerRightIso (assocUnit S' (R' ⊗ R) S).symm (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    cyclicShiftSlideWStrand₂Pre R R' S S'

/-- `Λ_R`'s core₄Rest is its pre-part followed by B2's cells. -/
theorem lambdaRCore₄Rest_split (R R' S S' : B) :
    cyclicShiftLambdaRCore₄Rest R R' S S' =
      cyclicShiftLambdaRCore₄RestPre R R' S S' ≪⊗≫ cyclicShiftGFrame₁ R R' S S' ≪⊗≫ cyclicShiftGFrame₂ R R' S S' ≪⊗≫ cyclicShiftGClose R R' S S' := by
  rw [cyclicShiftLambdaRCore₄Rest, slideWStrand₂_split]
  ext
  simp only [cyclicShiftLambdaRCore₄RestPre, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The P-side cells of `X_M⁴` after the g'-closing, as one iso: `Λ_L`-core₃Pre, B5's units inverted, `HexToHalf`, the second stage. -/
def cyclicShiftMiddlePSide (R R' S S' : B) :
    (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ≫ (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≅ (assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S) :=
  Iso.refl _ ≪⊗≫ cyclicShiftLambdaLCore₃Pre R R' S S' ≪⊗≫
    whiskerRightIso (assocCounit (R ⊗ S') S R') (hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≪⊗≫
    whiskerRightIso (assocUnit R S' (S ⊗ R')) (hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (blockStrandHexToHalf R S' S R') (assoc (R' ⊗ R) S' S)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (blockStrandHalfToWord R S' S R') (assoc (R' ⊗ R) S' S)) ≪⊗≫
    Iso.refl _

/-- `X_M` after S1.4a: the g'-closing moved past the P-side cells. -/
def cyclicShiftMiddleM₅ (R R' S S' : B) : cyclicShiftOpenWord₀ R R' S S' ≅ cyclicShiftOpenWord₅ R R' S S' :=

  Iso.refl _ ≪⊗≫ whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R')
      (whiskerLeftIso (assoc S R' (R ⊗ S')) (whiskerRightIso (blockStrandNestedRest S R' R S').symm (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R') (whiskerRightIso (blockBraidHalfRToWordR R S' S R').symm (blockBraidBack R S' S R'))) (assoc S R' (R ⊗ S') ≫ ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerRightIso (blockBraidFrontHalfRHead R R' S S') ((hexRTgt (R ⊗ S') S R' ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S')) ≫ ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') (whiskerRightIso (blockBraidHalfRBackTail R R' S S') (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') (cyclicShiftLambdaRCore₄RestPre R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') (cyclicShiftGFrame₁ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') (cyclicShiftGFrame₂ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMiddlePSide R R' S S') (blockBraidFront R' R S' S ≫ blockBraidHalfR R' R S' S ≫ blockBraidBack R' R S' S) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S) (blockBraidFramedIso R' R S' S ≪≫ whiskerLeftIso (blockBraidFront R' R S' S) (whiskerRightIso (blockBraidFramedToHalfR R' R S' S) (blockBraidBack R' R S' S))).symm ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S)
      (blockBraidFramedIso R' R S' S ≪≫
        whiskerLeftIso (blockBraidFront R' R S' S) (whiskerRightIso (blockBraidOpenR R' R S' S) (blockBraidBack R' R S' S))) ≪⊗≫
    Iso.refl _

/-- `X_M⁴` with its P-side cells regrouped into `cyclicShiftMiddlePSide`. -/
def cyclicShiftMiddleM₄' (R R' S S' : B) : cyclicShiftOpenWord₀ R R' S S' ≅ cyclicShiftOpenWord₅ R R' S S' :=

  Iso.refl _ ≪⊗≫ whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R')
      (whiskerLeftIso (assoc S R' (R ⊗ S')) (whiskerRightIso (blockStrandNestedRest S R' R S').symm (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R') (whiskerRightIso (blockBraidHalfRToWordR R S' S R').symm (blockBraidBack R S' S R'))) (assoc S R' (R ⊗ S') ≫ ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerRightIso (blockBraidFrontHalfRHead R R' S S') ((hexRTgt (R ⊗ S') S R' ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S')) ≫ ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') (whiskerRightIso (blockBraidHalfRBackTail R R' S S') (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') (cyclicShiftLambdaRCore₄Rest R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMiddlePSide R R' S S') (braid (R' ⊗ R) (S' ⊗ S)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S)
      (blockBraidFramedIso R' R S' S ≪≫
        whiskerLeftIso (blockBraidFront R' R S' S) (whiskerRightIso (blockBraidOpenR R' R S' S) (blockBraidBack R' R S' S))) ≪⊗≫
    Iso.refl _

/-- The five P-side cells of `X_M⁴` are `cyclicShiftMiddlePSide` whiskered by `g'`. -/
theorem middleM₄_regroup (R R' S S' : B) : cyclicShiftMiddleM₄ R R' S S' = cyclicShiftMiddleM₄' R R' S S' := by
  ext
  simp only [cyclicShiftMiddleM₄, cyclicShiftMiddleM₄', cyclicShiftMiddlePSide, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

set_option maxHeartbeats 1000000 in
/-- S1.4a: the g'-closing (on the g'-factor only) commutes past the P-side cells — one pinned interchange. -/
theorem middleM_eq₅ (R R' S S' : B) : cyclicShiftMiddleM₄ R R' S S' = cyclicShiftMiddleM₅ R R' S S' := by
  rw [middleM₄_regroup]
  unfold cyclicShiftMiddleM₄' cyclicShiftMiddleM₅
  rw [lambdaRCore₄Rest_split]
  ext
  simp only [cyclicShiftGClose, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  calc _ = 𝟙 (cyclicShiftOpenWord₀ R R' S S') ⊗≫ (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ◁ (assoc S R' (R ⊗ S') ◁ ((blockStrandNestedRest S R' R S').inv ▷ assoc (S' ⊗ S) R' R)) ⊗≫ (blockBraidFront R S' S R' ◁ (blockBraidHalfRToWordR R S' S R').inv ▷ blockBraidBack R S' S R') ▷ (assoc S R' (R ⊗ S') ≫ ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R) ⊗≫ (blockBraidFrontHalfRHead R R' S S').hom ▷ ((hexRTgt (R ⊗ S') S R' ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S')) ≫ ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R) ⊗≫ (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ ((blockBraidHalfRBackTail R R' S S').hom ▷ (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R)) ⊗≫ (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ (cyclicShiftLambdaRCore₄RestPre R R' S S').hom ⊗≫
        (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ (cyclicShiftGFrame₁ R R' S S').hom ⊗≫ (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ (cyclicShiftGFrame₂ R R' S S').hom ⊗≫
        (((assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ≫ (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ◁ (blockBraidFront R' R S' S ◁ (blockBraidFramedToHalfR R' R S' S).inv ▷ blockBraidBack R' R S' S ≫ (blockBraidFramedIso R' R S' S).inv) ≫ (cyclicShiftMiddlePSide R R' S S').hom ▷ braid (R' ⊗ R) (S' ⊗ S)) ⊗≫
        (assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S) ◁ ((blockBraidFramedIso R' R S' S).hom ≫ blockBraidFront R' R S' S ◁ (blockBraidOpenR R' R S' S).hom ▷ blockBraidBack R' R S' S) ⊗≫ 𝟙 (cyclicShiftOpenWord₅ R R' S S') := by bicategory
    _ = 𝟙 (cyclicShiftOpenWord₀ R R' S S') ⊗≫ (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ◁ (assoc S R' (R ⊗ S') ◁ ((blockStrandNestedRest S R' R S').inv ▷ assoc (S' ⊗ S) R' R)) ⊗≫ (blockBraidFront R S' S R' ◁ (blockBraidHalfRToWordR R S' S R').inv ▷ blockBraidBack R S' S R') ▷ (assoc S R' (R ⊗ S') ≫ ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R) ⊗≫ (blockBraidFrontHalfRHead R R' S S').hom ▷ ((hexRTgt (R ⊗ S') S R' ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S')) ≫ ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R) ⊗≫ (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ ((blockBraidHalfRBackTail R R' S S').hom ▷ (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R)) ⊗≫ (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ (cyclicShiftLambdaRCore₄RestPre R R' S S').hom ⊗≫
        (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ (cyclicShiftGFrame₁ R R' S S').hom ⊗≫ (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ (cyclicShiftGFrame₂ R R' S S').hom ⊗≫
        ((cyclicShiftMiddlePSide R R' S S').hom ▷ (blockBraidFront R' R S' S ≫ blockBraidHalfR R' R S' S ≫ blockBraidBack R' R S' S) ≫ (assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S) ◁ (blockBraidFront R' R S' S ◁ (blockBraidFramedToHalfR R' R S' S).inv ▷ blockBraidBack R' R S' S ≫ (blockBraidFramedIso R' R S' S).inv)) ⊗≫
        (assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S) ◁ ((blockBraidFramedIso R' R S' S).hom ≫ blockBraidFront R' R S' S ◁ (blockBraidOpenR R' R S' S).hom ▷ blockBraidBack R' R S' S) ⊗≫ 𝟙 (cyclicShiftOpenWord₅ R R' S S') := by rw [whisker_exchange (cyclicShiftMiddlePSide R R' S S').hom (blockBraidFront R' R S' S ◁ (blockBraidFramedToHalfR R' R S' S).inv ▷ blockBraidBack R' R S' S ≫ (blockBraidFramedIso R' R S' S).inv)]
    _ = _ := by bicategory

end BraidedMonoidalBicategory
end Cattrace
