import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e6
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6eB2

/-!
# Region 6e₃ of the lower mate identity: `M₇ = M₈ = M₉` — the closing of `g'` in node F's HalfR form (brick B2)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-11-18; DESIGN57.md §7.4.3, step 6e₃). The last two cells of the strand tail
(`cyclicShiftSlideWStrand`, Region6e6) are KitR¹'s closing of `g'`: `R⁻¹_{W,S',S} ▷ a•_{S',S,W}` then `(a_{W,S',S} ⊙ g') ◁ η⁻¹_{S',S,W}`, whiskered on the
left by `b_{S,R'⊗Z} ⊙ (a•_{R',R,S'} ⊗ S)`. CR's `cyclicShiftOpenG_symm` (Region6eB2) says they are `(cyclicShiftOpenG R R' S S').symm`; brick B2
(`cyclicShiftOpenG_eq_blockBraidFramedToHalfR`) writes `cyclicShiftOpenG` as node F's `blockBraidFramedIso R' R S' S ≪≫ Front' ◁ blockBraidFramedToHalfR R' R S' S ▷ Back'`
whiskered by `a_{W,S',S}`, followed by the frame cells `blockBraidAssocFrontHalfRHead`, `blockBraidHalfRBackTailMate`.

* `cyclicShiftSlideWStrand₁` — the tail with the two cells replaced by `(cyclicShiftOpenG R R' S S').symm` (whiskered); `slideWStrand_eq₁` — PROVED
  (`rw [cyclicShiftOpenG_symm]`, coherence);
* `cyclicShiftSlideWStrand₂` — the tail with `(B2's right-hand side).symm` in that place; `slideWStrand_eq₂` — PROVED (`rw [B2]`);
* `cyclicShiftLambdaRCore₃`, `cyclicShiftLambdaRCore₄`, `lambdaRCore_eq₃/₄` (suffix `rw` + `rfl`); `cyclicShiftMateStrand₅` (= `M₈`), `cyclicShiftMateStrand₆`
  (= `M₉`: `g'` in F's HalfR form at the END), `mateStrand_eq₅`, `mateStrand_eq₆` — PROVED.

**Mirror dictionary for BB (`…/CyclicShiftMirrorSyllepsisMate/Region6e3.lean`).** Atom map as in 6a–6e₆; the mirror of `cyclicShiftOpenG` is the mirror
S-opening of `g'ᵐ` (BB's twin of CR's Region6eB2, `hexS` for `hexR`, `assocCounit` for `assocUnit`) and the mirror of B2 is BB's/CR's mirror brick with
F's HalfL form; the `rw`s and the one coherence step transcribe.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The strand tail with the closing of `g'` folded into `(cyclicShiftOpenG R R' S S').symm`. -/
def cyclicShiftSlideWStrand₁ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv R' R S') ≫ (((𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ braid S (S' ⊗ (R' ⊗ R))) ≫ (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ≅ (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≫ braid (R' ⊗ R) (S' ⊗ S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso
      (whiskerRightIso (tensorLeftComp S (assocInv R' R S') (braid (R' ⊗ R) S')) (braid S (S' ⊗ (R' ⊗ R))) ≪⊗≫
      cyclicShiftSlideWHex R R' S S' ≪⊗≫
      whiskerLeftIso (braid S (R' ⊗ (R ⊗ S'))) (tensorRightComp (assocInv R' R S') (braid (R' ⊗ R) S') S).symm)
      (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) (cyclicShiftOpenG R R' S S').symm ≪⊗≫
    Iso.refl _

/-- `cyclicShiftOpenG_symm`, whiskered: the two closing cells are `(cyclicShiftOpenG).symm`. -/
theorem slideWStrand_eq₁ (R R' S S' : B) :
    cyclicShiftSlideWStrand R R' S S' = cyclicShiftSlideWStrand₁ R R' S S' := by
  unfold cyclicShiftSlideWStrand cyclicShiftSlideWStrand₁
  rw [cyclicShiftOpenG_symm]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The strand tail with the closing of `g'` in node F's HalfR form (brick B2, inverted). -/
def cyclicShiftSlideWStrand₂ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv R' R S') ≫ (((𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ braid S (S' ⊗ (R' ⊗ R))) ≫ (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ≅ (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≫ braid (R' ⊗ R) (S' ⊗ S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso
      (whiskerRightIso (tensorLeftComp S (assocInv R' R S') (braid (R' ⊗ R) S')) (braid S (S' ⊗ (R' ⊗ R))) ≪⊗≫
      cyclicShiftSlideWHex R R' S S' ≪⊗≫
      whiskerLeftIso (braid S (R' ⊗ (R ⊗ S'))) (tensorRightComp (assocInv R' R S') (braid (R' ⊗ R) S') S).symm)
      (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S))
      (whiskerLeftIso (assoc (R' ⊗ R) S' S)
          (blockBraidFramedIso R' R S' S ≪≫
            whiskerLeftIso (blockBraidFront R' R S' S)
              (whiskerRightIso (blockBraidFramedToHalfR R' R S' S) (blockBraidBack R' R S' S))) ≪⊗≫
        whiskerRightIso (blockBraidAssocFrontHalfRHead R R' S S')
          (hexRTgt (R' ⊗ R) S' S ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S) ≪⊗≫
        whiskerLeftIso (hexRTgt (R' ⊗ R) S' S) (blockBraidHalfRBackTailMate R R' S S') ≪⊗≫
        Iso.refl (hexRTgt (R' ⊗ R) S' S ≫ assocInv S' S (R' ⊗ R))).symm ≪⊗≫
    Iso.refl _

/-- Brick B2 inside the tail. -/
theorem slideWStrand_eq₂ (R R' S S' : B) :
    cyclicShiftSlideWStrand₁ R R' S S' = cyclicShiftSlideWStrand₂ R R' S S' := by
  unfold cyclicShiftSlideWStrand₁ cyclicShiftSlideWStrand₂
  rw [cyclicShiftOpenG_eq_blockBraidFramedToHalfR]

/-- `Λ_R`'s core with the closing of `g'` folded (`cyclicShiftSlideWStrand₁`). -/
def cyclicShiftLambdaRCore₃ (R R' S S' : B) :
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
    cyclicShiftSlideWStrand₁ R R' S S'

/-- `cyclicShiftLambdaRCore₂ = cyclicShiftLambdaRCore₃` up to the tail. -/
theorem lambdaRCore_eq₃ (R R' S S' : B) :
    cyclicShiftLambdaRCore₂ R R' S S' = cyclicShiftLambdaRCore₃ R R' S S' := by
  rw [cyclicShiftLambdaRCore₃, ← slideWStrand_eq₁]
  rfl

/-- `Λ_R`'s core with the closing of `g'` in node F's HalfR form (`cyclicShiftSlideWStrand₂`). -/
def cyclicShiftLambdaRCore₄ (R R' S S' : B) :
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
    cyclicShiftSlideWStrand₂ R R' S S'

/-- `cyclicShiftLambdaRCore₃ = cyclicShiftLambdaRCore₄` up to the tail. -/
theorem lambdaRCore_eq₄ (R R' S S' : B) :
    cyclicShiftLambdaRCore₃ R R' S S' = cyclicShiftLambdaRCore₄ R R' S S' := by
  rw [cyclicShiftLambdaRCore₄, ← slideWStrand_eq₂]
  rfl

/-- `M₈`: `M₇` with the closing of `g'` folded into `(cyclicShiftOpenG).symm`. -/
def cyclicShiftMateStrand₅ (R R' S S' : B) :
    braid (R ⊗ S') (S ⊗ R') ≫ cyclicShift S S' R R' ≅ cyclicShift R R' S S' ≫ braid (R' ⊗ R) (S' ⊗ S) :=
  whiskerLeftIso (braid (R ⊗ S') (S ⊗ R')) (cyclicShiftFramedLast S S' R R') ≪⊗≫
    whiskerRightIso (cyclicShiftOpenF R R' S S') (blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') (cyclicShiftLambdaRCore₃ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftLambdaLCore R R' S S') (braid (R' ⊗ R) (S' ⊗ S)) ≪⊗≫
    Iso.refl _

/-- `M₇ = M₈`. -/
theorem mateStrand_eq₅ (R R' S S' : B) :
    cyclicShiftMateStrand₄ R R' S S' = cyclicShiftMateStrand₅ R R' S S' := by
  unfold cyclicShiftMateStrand₄ cyclicShiftMateStrand₅
  rw [lambdaRCore_eq₃]

/-- `M₉`: `M₈` with `g'`'s closing in node F's HalfR form (brick B2) — `g'` in F's form at the END. -/
def cyclicShiftMateStrand₆ (R R' S S' : B) :
    braid (R ⊗ S') (S ⊗ R') ≫ cyclicShift S S' R R' ≅ cyclicShift R R' S S' ≫ braid (R' ⊗ R) (S' ⊗ S) :=
  whiskerLeftIso (braid (R ⊗ S') (S ⊗ R')) (cyclicShiftFramedLast S S' R R') ≪⊗≫
    whiskerRightIso (cyclicShiftOpenF R R' S S') (blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') (cyclicShiftLambdaRCore₄ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftLambdaLCore R R' S S') (braid (R' ⊗ R) (S' ⊗ S)) ≪⊗≫
    Iso.refl _

/-- `M₈ = M₉`. -/
theorem mateStrand_eq₆ (R R' S S' : B) :
    cyclicShiftMateStrand₅ R R' S S' = cyclicShiftMateStrand₆ R R' S S' := by
  unfold cyclicShiftMateStrand₅ cyclicShiftMateStrand₆
  rw [lambdaRCore_eq₄]

end BraidedMonoidalBicategory
end Cattrace
