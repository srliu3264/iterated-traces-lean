import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e1

/-!
# Region 6e₂ (left half) of the lower mate identity: `M₄ = M₅` — `f'` is opened FIRST

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-11-18; DESIGN57.md §7.4.3, step 6e₂, the half independent of brick B1).
In `M₄ = (f' ◁ Λ_R²₁) ; a°⁻¹ ; (Λ_L² ▷ g')` the R-opening of `f'` (KitL's `ε⁻¹_{Z,S,R'}` then `R_{Z,S,R'}`, Region6b/6c) is the LAST thing that happens to
`f'`, while everything in `Λ_R²₁` after `cyclicShiftFramedLast S S' R R'` acts on the other factor `a_{S,R',Z} ⊙ …`. One interchange moves the opening
to the front, right after `P'`'s framing:

* `cyclicShiftOpenF R R' S S' : f' ⊙ a_{S,R',Z} ≅ a•_{Z,S,R'} ⊙ hexRTgt Z S R'` — KitL's opening as a named cell (the left-hand side of brick B1);
* `cyclicShiftLambdaRCore : blockStrandFramed S R' R S' ⊙ a_{V,R',R} ≅ MIDREST ⊙ g'` — `Λ_R²₁` after `FramedLast` with its left whisker `a_{S,R',Z}` stripped
  (G′'s `blockStrandNestedFirst S R' R S'`, `ε_{V,R',R}`, `KitR²`, `Tail¹`), `MIDREST = b_{S,R'⊗Z} ⊙ (a•_{R',R,S'} ⊗ S) ⊙ a_{W,S',S}`;
* `cyclicShiftLambdaLCore : a•_{Z,S,R'} ⊙ hexRTgt Z S R' ⊙ MIDREST ≅ P` — `Λ_L²` after the opening (the slide, L3''⁻¹, L3'⁻¹, L3⁻¹, L2⁻¹, `η⁻¹`, `cyclicShiftKillLStrand`);
* `lambdaRStrand₁_eq_core`, `lambdaLStrand_eq_core`: the two factorisations (coherence);
* `cyclicShiftMateStrand₂ := (f' ◁ FramedLast) ≪⊗≫ (OpenF ▷ _) ≪⊗≫ (_ ◁ Λ_R-core) ≪⊗≫ (Λ_L-core ▷ g')` (= `M₅`);
* `mateStrand_eq₂ : cyclicShiftMateStrand₁ = cyclicShiftMateStrand₂` — PROVED (`whisker_exchange OpenF.hom Core.hom`, coherence).

The right half of 6e₂ (brick B1: `cyclicShiftOpenF R R' S S'` versus F's `blockBraidFramedIso R S' S R' ≪≫ Front ◁ blockBraidFramedToHalfR R S' S R' ▷ Back`
up to `pentVar₁ R S' S R'` and `cyclicShiftPentR3 R R' S S'`, Region5r L1) follows when CR's brick lands.

**Mirror dictionary for BB (`…/CyclicShiftMirrorSyllepsisMate/Region6e2.lean`).** Atom map as in 6a–6c; `cyclicShiftOpenF ↦` the S-opening of `f'ᵐ`
(`(assocUnit …).symm`-type insertion, `hexS R' S Zᵐ`), the cores transcribe. BB's caveat applies to the RIGHT half (the mirror of B1): the mirror of
F's `blockBraidFramedToHalfR` at the mirror letters carries Stay's `pentVar₂ S' R R' S` (from π), while `cyclicShiftMirrorPentR3` is built from `pentRev`;
the bridge is a NAMED BRICK, `pentVar₂_eq_pentVar₂Mirror_bridge (X Y Z W) : pentVar₂ X Y Z W = (variation along a_{X,Y⊗Z,W}) ≪≫ pentVar₂Mirror … ` via
`pentRev = fullMate pentagonator` (`pentRev_demate`, `pentVar₂Mirror_hom`, SlotUnitForms/TriangleCoherence) — to be stated by BB (or CR) when the mirror of
B1 is written; it does not occur in the lower chain.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- KitL's R-opening of `f'`: `ε⁻¹_{Z,S,R'}` then `R_{Z,S,R'}` on `a_{Z,S,R'} ⊙ f' ⊙ a_{S,R',Z}` — the cell node F's `blockBraidFramedToHalfR R S' S R'` is compared with (brick B1). -/
def cyclicShiftOpenF (R R' S S' : B) :
    braid (R ⊗ S') (S ⊗ R') ≫ assoc S R' (R ⊗ S') ≅ assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocCounit (R ⊗ S') S R').symm (braid (R ⊗ S') (S ⊗ R') ≫ assoc S R' (R ⊗ S')) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R') (hexR (R ⊗ S') S R') ≪⊗≫
    Iso.refl _

/-- `Λ_R²₁` after `cyclicShiftFramedLast`, with the left whisker `a_{S,R',Z}` stripped: G′'s `blockStrandNestedFirst`, `ε_{V,R',R}`, `KitR²`, `Tail¹`. -/
def cyclicShiftLambdaRCore (R R' S S' : B) :
    blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R ≅ (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≫ braid (R' ⊗ R) (S' ⊗ S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (blockStrandNestedFirst S R' R S') (assoc (S' ⊗ S) R' R) ≪⊗≫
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
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R' R S'))
      (whiskerRightIso (braidNat (𝟙 S) (braid (R' ⊗ R) S'))
        (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R' R S') ≫ braid S ((R' ⊗ R) ⊗ S'))
      (whiskerRightIso (hexR (R' ⊗ R) S' S).symm (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R' R S') ≫ braid S ((R' ⊗ R) ⊗ S') ≫ assoc (R' ⊗ R) S' S ≫ braid (R' ⊗ R) (S' ⊗ S))
      (assocUnit S' S (R' ⊗ R)).symm ≪⊗≫
    (whiskerRightIso (braidNat (𝟙 S) (assocInv R' R S')) (assoc (R' ⊗ R) S' S ≫ braid (R' ⊗ R) (S' ⊗ S))) ≪⊗≫
    Iso.refl _

/-- `Λ_L²` after `cyclicShiftOpenF`: the slide `braidNat (𝟙 S) (braid Z R')`, L3''⁻¹, L3'⁻¹, L3⁻¹, L2⁻¹, `η⁻¹_{S,Z,R'}`, `cyclicShiftKillLStrand`. -/
def cyclicShiftLambdaLCore (R R' S S' : B) :
    assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R' ≫ (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≅ cyclicShift R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R') (whiskerRightIso (braidNat (𝟙 S) (braid (R ⊗ S') R')) ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))
    ≪⊗≫ whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R')) (whiskerRightIso (assocUnit (R ⊗ S') R' S) ((braid (R ⊗ S') R' ⊗ₘ 𝟙 S) ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)))
    ≪⊗≫ whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R') (whiskerRightIso (assocCounit S (R ⊗ S') R').symm (braid S ((R ⊗ S') ⊗ R') ≫ assoc (R ⊗ S') R' S ≫ assocInv (R ⊗ S') R' S ≫ (braid (R ⊗ S') R' ⊗ₘ 𝟙 S) ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)))
    ≪⊗≫ whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R') (whiskerRightIso (hexR S (R ⊗ S') R') (assocInv (R ⊗ S') R' S ≫ (braid (R ⊗ S') R' ⊗ₘ 𝟙 S) ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)))
    ≪⊗≫ whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R'))
      (whiskerRightIso ((varSrcFirst (assocUnit (R ⊗ S') S R').symm (hexS (R ⊗ S') S R') :
        braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≅ assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R').symm) ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))
    ≪⊗≫ whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R')) (whiskerRightIso (assocUnit S (R ⊗ S') R').symm ((braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)))
    ≪⊗≫ whiskerLeftIso (assocInv (R ⊗ S') S R') (whiskerRightIso (cyclicShiftKillLStrand R R' S S') (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≪⊗≫
    Iso.refl _

theorem lambdaRStrand₁_eq_core (R R' S S' : B) :
    cyclicShiftLambdaRStrand₁ R R' S S' =
      cyclicShiftFramedLast S S' R R' ≪⊗≫ whiskerLeftIso (assoc S R' (R ⊗ S')) (cyclicShiftLambdaRCore R R' S S') ≪⊗≫
        Iso.refl _ := by
  ext
  simp only [cyclicShiftLambdaRStrand₁, cyclicShiftLambdaRCore, cyclicShiftKitRStrand, cyclicShiftBraidRTailSlide,
    bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

theorem lambdaLStrand_eq_core (R R' S S' : B) :
    cyclicShiftLambdaLStrand R R' S S' =
      Iso.refl _ ≪⊗≫ whiskerRightIso (cyclicShiftOpenF R R' S S') (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≪⊗≫
        cyclicShiftLambdaLCore R R' S S' := by
  ext
  simp only [cyclicShiftLambdaLStrand, cyclicShiftLambdaLCore, cyclicShiftOpenF, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `M₅`: `f'` opened FIRST (after `P'`'s framing), then `Λ_R`'s core on the right factor, then `Λ_L`'s core. -/
def cyclicShiftMateStrand₂ (R R' S S' : B) :
    braid (R ⊗ S') (S ⊗ R') ≫ cyclicShift S S' R R' ≅ cyclicShift R R' S S' ≫ braid (R' ⊗ R) (S' ⊗ S) :=
  whiskerLeftIso (braid (R ⊗ S') (S ⊗ R')) (cyclicShiftFramedLast S S' R R') ≪⊗≫
    whiskerRightIso (cyclicShiftOpenF R R' S S') (blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') (cyclicShiftLambdaRCore R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftLambdaLCore R R' S S') (braid (R' ⊗ R) (S' ⊗ S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
theorem mateStrand_eq₂ (R R' S S' : B) :
    cyclicShiftMateStrand₁ R R' S S' = cyclicShiftMateStrand₂ R R' S S' := by
  unfold cyclicShiftMateStrand₁ cyclicShiftMateStrand₂
  rw [lambdaRStrand₁_eq_core, lambdaLStrand_eq_core]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 (braid (R ⊗ S') (S ⊗ R') ≫ cyclicShift S S' R R') ⊗≫ braid (R ⊗ S') (S ⊗ R') ◁ (cyclicShiftFramedLast S S' R R').hom ⊗≫
          ((braid (R ⊗ S') (S ⊗ R') ≫ assoc S R' (R ⊗ S')) ◁ (cyclicShiftLambdaRCore R R' S S').hom ≫
            (cyclicShiftOpenF R R' S S').hom ▷ ((braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≫ braid (R' ⊗ R) (S' ⊗ S))) ⊗≫
          (cyclicShiftLambdaLCore R R' S S').hom ▷ braid (R' ⊗ R) (S' ⊗ S) ⊗≫ 𝟙 (cyclicShift R R' S S' ≫ braid (R' ⊗ R) (S' ⊗ S)) := by
        bicategory
    _ = 𝟙 (braid (R ⊗ S') (S ⊗ R') ≫ cyclicShift S S' R R') ⊗≫ braid (R ⊗ S') (S ⊗ R') ◁ (cyclicShiftFramedLast S S' R R').hom ⊗≫
          ((cyclicShiftOpenF R R' S S').hom ▷ (blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R) ≫
            (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ (cyclicShiftLambdaRCore R R' S S').hom) ⊗≫
          (cyclicShiftLambdaLCore R R' S S').hom ▷ braid (R' ⊗ R) (S' ⊗ S) ⊗≫ 𝟙 (cyclicShift R R' S S' ≫ braid (R' ⊗ R) (S' ⊗ S)) := by
        rw [whisker_exchange (cyclicShiftOpenF R R' S S').hom (cyclicShiftLambdaRCore R R' S S').hom]
    _ = _ := by
        bicategory

end BraidedMonoidalBicategory
end Cattrace
