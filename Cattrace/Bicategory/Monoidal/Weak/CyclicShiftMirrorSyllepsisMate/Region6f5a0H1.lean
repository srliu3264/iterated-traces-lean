import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5a0P3
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f1c

/-!
# Region 6f₅a₀/H1 of the MIRROR mate identity: the head of the path `Pᵐ1` — `cyclicShiftMirrorBHead₁ : Wordᵐ₀ ≅ Wordᵐ₅` (ten moves)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5a0H1` (md5 cf2eb131; DESIGN57.md §7.6.P0 M-(B), P0_M_B_PATHS.md P1 moves 0–9). The ten
moves of CS's head — the pair opened, the Yang–Baxter cells under their six-letter tensorators, the far moves, the kill — are mirrored letter for letter
(generator `BB/cs/s3/gen_region.py` on `gm.py`; `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`, `braidInterchange X Y Z W ↦
(braidInterchange W Z Y X).symm`, `pentVar₁/₂ X Y Z W ↦ pentVar₁/₂Mirror W Z Y X`, `pentVar₄ X Y Z W ↦ (pentVar₃ W Z Y X).symm`, `pentRev ↔ pentagonator`):
the intermediate words `cyclicShiftMirrorBHW₁ … ₉` (abbrevs) and the steps `cyclicShiftMirrorBHStep₁ … ₁₀` (definitions, typechecking only).

ASYMMETRY (as in Region6f4fDᵐ): CS's words `cyclicShiftOpenWord₀/₅` are written with `blockBraidWordR`, the landed mirror words
`cyclicShiftMirrorOpenWord₀/₅` with `blockBraidWordL` (two outer associators more), so the letterwise images of CS's end words are SU2's
`cyclicShiftMirrorOpenWord₀Fr`, `cyclicShiftMirrorOpenWord₅Fr` (mirror Region6f1b/c). The steps run between the Fr words; the head is framed:
`cyclicShiftMirrorBHead₁ := cyclicShiftMirrorFrame₀ ≪≫ (the ten steps) ≪≫ (cyclicShiftMirrorFrame₅)⁻¹ : cyclicShiftMirrorOpenWord₀ ≅ cyclicShiftMirrorOpenWord₅`,
so that `cyclicShiftMirrorRedWord₅` (Region6f4fDᵐ, which begins with `cyclicShiftMirrorFrame₅`) composes.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letterwise mirror of `cyclicShiftBHW₁` (lower module Region6f5a0H1). -/
abbrev cyclicShiftMirrorBHW₁ (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ assocInv S' R (R' ⊗ S) ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S'

/-- The letterwise mirror of `cyclicShiftBHStep₁` (lower module Region6f5a0H1). -/
def cyclicShiftMirrorBHStep₁ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀Fr R R' S S' ≅ cyclicShiftMirrorBHW₁ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (cyclicShiftMirrorOpenWord₀Fr R R' S S') (cyclicShiftMirrorBPairOpen R R' S S') ≪⊗≫
    whiskerLeftIso ((assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) ≫ ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S)) ≫ (assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ assocInv S' R (R' ⊗ S)) ≫ assocInv (S' ⊗ R) R' S ≫ strandBlockWord S' R R' S ≫ assocInv R R' (S ⊗ S')) (whiskerRightIso (pentVar₂Mirror R R' S S') (((𝟙 R ⊗ₘ braid R' S) ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso ((assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) ≫ ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S)) ≫ (assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ assocInv S' R (R' ⊗ S)) ≫ assocInv (S' ⊗ R) R' S ≫ strandBlockWord S' R R' S) (whiskerRightIso (assocCounit R R' (S ⊗ S')) ((𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ ((𝟙 R ⊗ₘ braid R' S) ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso ((assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) ≫ ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S)) ≫ (assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ assocInv S' R (R' ⊗ S)) ≫ assocInv (S' ⊗ R) R' S ≫ strandBlockWord S' R R' S ≫ (𝟙 R ⊗ₘ assocInv R' S S')) (whiskerRightIso (assocInvNat (𝟙 R) (braid R' S) (𝟙 S')).symm (((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso ((assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) ≫ ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S)) ≫ (assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ assocInv S' R (R' ⊗ S)) ≫ assocInv (S' ⊗ R) R' S ≫ strandBlockWord S' R R' S ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S'))) (whiskerRightIso (whiskerLeftEquivCounit R ((assocUnit S R' S').symm)).symm (assocInv R (S ⊗ R') S' ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftBHW₂` (lower module Region6f5a0H1). -/
abbrev cyclicShiftMirrorBHW₂ (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ assocInv S' R (R' ⊗ S) ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S'

/-- The letterwise mirror of `cyclicShiftBHStep₂` (lower module Region6f5a0H1). -/
def cyclicShiftMirrorBHStep₂ (R R' S S' : B) :
    cyclicShiftMirrorBHW₁ R R' S S' ≅ cyclicShiftMirrorBHW₂ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) ≫ ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S)) ≫ (assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ assocInv S' R (R' ⊗ S)) ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) (whiskerRightIso (tensorLeftIso₆₆ R (breenFramedIsoMirrorR S' R' S).symm) ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    Iso.refl _


/-- The letterwise mirror of `cyclicShiftBHPre₁₄` (lower module Region6f5a0H1). -/
abbrev cyclicShiftMirrorBHPre₁₄ (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (S' ⊗ R) ⊗ (R' ⊗ S) :=
  (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) ≫ ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S)) ≫ (assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ assocInv S' R (R' ⊗ S))

/-- The letterwise mirror of `cyclicShiftBHRest` (lower module Region6f5a0H1). -/
abbrev cyclicShiftMirrorBHRest (R R' S S' : B) :
    R ⊗ (S' ⊗ (S ⊗ R')) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S'

/-- The letterwise mirror of `cyclicShiftBHW₃` (lower module Region6f5a0H1). -/
abbrev cyclicShiftMirrorBHW₃ (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  cyclicShiftMirrorBHPre₁₄ R R' S S' ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc R S' (S ⊗ R') ≫ cyclicShiftMirrorBHRest R R' S S'

/-- The letterwise mirror of `cyclicShiftBHStep₃` (lower module Region6f5a0H1). -/
def cyclicShiftMirrorBHStep₃ (R R' S S' : B) :
    cyclicShiftMirrorBHW₂ R R' S S' ≅ cyclicShiftMirrorBHW₃ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (cyclicShiftMirrorBHPre₁₄ R R' S S') (whiskerRightIso (assocInvNat (braid S' R) (𝟙 R') (𝟙 S)).symm ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ cyclicShiftMirrorBHRest R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₄ R R' S S') (whiskerRightIso (tensorIdRight (braid S' R) R' S) (assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ cyclicShiftMirrorBHRest R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₄ R R' S S' ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assocInv (R ⊗ S') R' S) (whiskerRightIso (pentagonator R S' R' S) ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ cyclicShiftMirrorBHRest R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₄ R R' S S' ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (whiskerRightIso (assocCounit (R ⊗ S') R' S) (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ cyclicShiftMirrorBHRest R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₄ R R' S S' ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (whiskerRightIso (assocNat (𝟙 R) (𝟙 S') (braid R' S)).symm (cyclicShiftMirrorBHRest R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₄ R R' S S' ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (whiskerRightIso (tensorIdLeft R S' (braid R' S)) (assoc R S' (S ⊗ R') ≫ cyclicShiftMirrorBHRest R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₄ R R' S S') (whiskerRightIso (braidInterchange S' R' R S) (assoc R S' (S ⊗ R') ≫ cyclicShiftMirrorBHRest R R' S S')) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftBHPre₅` (lower module Region6f5a0H1). -/
abbrev cyclicShiftMirrorBHPre₅ (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ R' ⊗ (S' ⊗ (S ⊗ R)) :=
  assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R)

/-- The letterwise mirror of `cyclicShiftBHQ` (lower module Region6f5a0H1). -/
abbrev cyclicShiftMirrorBHQ (R R' S S' : B) :
    ((S' ⊗ R') ⊗ R) ⊗ S ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ assocInv S' R (R' ⊗ S) ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc R S' (S ⊗ R') ≫ cyclicShiftMirrorBHRest R R' S S'

/-- The letterwise mirror of `cyclicShiftBHW₄` (lower module Region6f5a0H1). -/
abbrev cyclicShiftMirrorBHW₄ (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  cyclicShiftMirrorBHPre₅ R R' S S' ≫ assocInv R' S' (S ⊗ R) ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ cyclicShiftMirrorBHQ R R' S S'

/-- The letterwise mirror of `cyclicShiftBHStep₄` (lower module Region6f5a0H1). -/
def cyclicShiftMirrorBHStep₄ (R R' S S' : B) :
    cyclicShiftMirrorBHW₃ R R' S S' ≅ cyclicShiftMirrorBHW₄ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (cyclicShiftMirrorBHPre₅ R R' S S') (whiskerRightIso (assocInvNat (𝟙 R') (𝟙 S') (braid S R)) (assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ cyclicShiftMirrorBHQ R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₅ R R' S S' ≫ assocInv R' S' (S ⊗ R)) (whiskerRightIso (tensorIdLeft R' S' (braid S R)) (assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ cyclicShiftMirrorBHQ R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₅ R R' S S' ≫ assocInv R' S' (S ⊗ R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R)) (whiskerRightIso (assocInvNat (braid R' S') (𝟙 R) (𝟙 S)).symm (cyclicShiftMirrorBHQ R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₅ R R' S S' ≫ assocInv R' S' (S ⊗ R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R)) (whiskerRightIso (tensorIdRight (braid R' S') R S) (assocInv (S' ⊗ R') R S ≫ cyclicShiftMirrorBHQ R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₅ R R' S S' ≫ assocInv R' S' (S ⊗ R)) (whiskerRightIso ((braidInterchange R' S S' R).symm) (assocInv (S' ⊗ R') R S ≫ cyclicShiftMirrorBHQ R R' S S')) ≪⊗≫
    Iso.refl _


/-- The letterwise mirror of `cyclicShiftBHPre₇` (lower module Region6f5a0H1). -/
abbrev cyclicShiftMirrorBHPre₇ (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (S' ⊗ R') ⊗ (S ⊗ R) :=
  cyclicShiftMirrorBHPre₅ R R' S S' ≫ assocInv R' S' (S ⊗ R) ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R))

/-- The letterwise mirror of `cyclicShiftBHQ'` (lower module Region6f5a0H1). -/
abbrev cyclicShiftMirrorBHQ' (R R' S S' : B) :
    (S' ⊗ R) ⊗ (S ⊗ R') ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc R S' (S ⊗ R') ≫ cyclicShiftMirrorBHRest R R' S S'

/-- The letterwise mirror of `cyclicShiftBHW₅` (lower module Region6f5a0H1). -/
abbrev cyclicShiftMirrorBHW₅ (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  cyclicShiftMirrorBHPre₇ R R' S S' ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R)) ≫ (𝟙 S' ⊗ₘ assocInv S R R') ≫ (𝟙 S' ⊗ₘ (braid S R ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ cyclicShiftMirrorBHQ' R R' S S'

/-- The letterwise mirror of `cyclicShiftBHStep₅` (lower module Region6f5a0H1). -/
def cyclicShiftMirrorBHStep₅ (R R' S S' : B) :
    cyclicShiftMirrorBHW₄ R R' S S' ≅ cyclicShiftMirrorBHW₅ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (cyclicShiftMirrorBHPre₇ R R' S S') (whiskerRightIso (tensorIdLeft S' R' (braid S R)).symm (assocInv (S' ⊗ R') R S ≫ cyclicShiftMirrorBHQ R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₇ R R' S S' ≫ ((𝟙 S' ⊗ₘ 𝟙 R') ⊗ₘ braid S R)) (whiskerRightIso (assocUnit S' R' (R ⊗ S)) (assocInv (S' ⊗ R') R S ≫ cyclicShiftMirrorBHQ R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₇ R R' S S') (whiskerRightIso (assocNat (𝟙 S') (𝟙 R') (braid S R)) (assocInv S' R' (R ⊗ S) ≫ assocInv (S' ⊗ R') R S ≫ cyclicShiftMirrorBHQ R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₇ R R' S S' ≫ assoc S' R' (S ⊗ R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ assocInv S' R' (R ⊗ S)) (whiskerRightIso (pentVar₂Mirror S' R' R S) (((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ assocInv S' R (R' ⊗ S) ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ cyclicShiftMirrorBHQ' R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₇ R R' S S' ≫ assoc S' R' (S ⊗ R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R))) (whiskerRightIso (assocCounit S' R' (R ⊗ S)) ((𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ assocInv S' R (R' ⊗ S) ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ cyclicShiftMirrorBHQ' R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₇ R R' S S' ≫ assoc S' R' (S ⊗ R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S)) (whiskerRightIso (assocInvNat (𝟙 S') (braid R' R) (𝟙 S)).symm (assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ assocInv S' R (R' ⊗ S) ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ cyclicShiftMirrorBHQ' R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₇ R R' S S' ≫ assoc S' R' (S ⊗ R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S))) (whiskerRightIso (assocCounit S' (R ⊗ R') S) ((𝟙 S' ⊗ₘ assoc R R' S) ≫ assocInv S' R (R' ⊗ S) ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ cyclicShiftMirrorBHQ' R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₇ R R' S S' ≫ assoc S' R' (S ⊗ R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ assocInv S' R (R' ⊗ S)) (whiskerRightIso (tensorIdLeft S' R (braid R' S)).symm (cyclicShiftMirrorBHQ' R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₇ R R' S S' ≫ assoc S' R' (S ⊗ R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R R' S)) (whiskerRightIso (assocInvNat (𝟙 S') (𝟙 R) (braid R' S)).symm (cyclicShiftMirrorBHQ' R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₇ R R' S S') (whiskerRightIso ((assocCounit (S' ⊗ R') S R).symm) (assoc S' R' (S ⊗ R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ assocInv S' R (S ⊗ R') ≫ cyclicShiftMirrorBHQ' R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₇ R R' S S' ≫ assocInv (S' ⊗ R') S R) (whiskerRightIso (pentagonator S' R' S R).symm ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ assocInv S' R (S ⊗ R') ≫ cyclicShiftMirrorBHQ' R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₇ R R' S S' ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R) (whiskerRightIso (tensorLeftIso₆₆ S' (breenFramedIsoMirrorR R' S R)) (assocInv S' R (S ⊗ R') ≫ cyclicShiftMirrorBHQ' R R' S S')) ≪⊗≫
    Iso.refl _


/-- The letterwise mirror of `cyclicShiftBHPre₁₀` (lower module Region6f5a0H1). -/
abbrev cyclicShiftMirrorBHPre₁₀ (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ S' ⊗ (S ⊗ (R ⊗ R')) :=
  cyclicShiftMirrorBHPre₇ R R' S S' ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R))

/-- The letterwise mirror of `cyclicShiftBHPre₁₂` (lower module Region6f5a0H1). -/
abbrev cyclicShiftMirrorBHPre₁₂ (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ ((S' ⊗ S) ⊗ R) ⊗ R' :=
  cyclicShiftMirrorBHPre₁₀ R R' S S' ≫ assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R'

/-- The letterwise mirror of `cyclicShiftBHTail` (lower module Region6f5a0H1). -/
abbrev cyclicShiftMirrorBHTail (R R' S S' : B) :
    R ⊗ (S ⊗ (R' ⊗ S')) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S'

/-- The letterwise mirror of `cyclicShiftBHW₆` (lower module Region6f5a0H1). -/
abbrev cyclicShiftMirrorBHW₆ (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  cyclicShiftMirrorBHPre₁₂ R R' S S' ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid S' R) ⊗ₘ 𝟙 R') ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ cyclicShiftMirrorBHTail R R' S S'

/-- The letterwise mirror of `cyclicShiftBHStep₆` (lower module Region6f5a0H1). -/
def cyclicShiftMirrorBHStep₆ (R R' S S' : B) :
    cyclicShiftMirrorBHW₅ R R' S S' ≅ cyclicShiftMirrorBHW₆ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (cyclicShiftMirrorBHPre₁₀ R R' S S' ≫ (𝟙 S' ⊗ₘ assocInv S R R') ≫ (𝟙 S' ⊗ₘ (braid S R ⊗ₘ 𝟙 R'))) (whiskerRightIso ((assocCounit S' (R ⊗ S) R').symm) ((𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ cyclicShiftMirrorBHQ' R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₀ R R' S S' ≫ (𝟙 S' ⊗ₘ assocInv S R R')) (whiskerRightIso (assocInvNat (𝟙 S') (braid S R) (𝟙 R')) (assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ cyclicShiftMirrorBHQ' R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₀ R R' S S') (whiskerRightIso ((assocCounit S' S (R ⊗ R')).symm) ((𝟙 S' ⊗ₘ assocInv S R R') ≫ assocInv S' (S ⊗ R) R' ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ cyclicShiftMirrorBHQ' R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₀ R R' S S' ≫ assocInv S' S (R ⊗ R')) (whiskerRightIso (pentVar₂Mirror S' S R R').symm (((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ cyclicShiftMirrorBHQ' R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₂ R R' S S' ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R')) (whiskerRightIso (whiskerRightEquivCounit (assocCounit S' R S) R').symm (assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ cyclicShiftMirrorBHQ' R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₂ R R' S S' ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ (assocInv S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso (pentagonator S' R S R') (assocInv S' R (S ⊗ R') ≫ cyclicShiftMirrorBHQ' R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₂ R R' S S' ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R') (whiskerRightIso ((assocUnit S' R (S ⊗ R')).symm) (cyclicShiftMirrorBHQ' R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₂ R R' S S' ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R') (whiskerRightIso (tensorIdRight (braid S' R) S R').symm (assoc R S' (S ⊗ R') ≫ cyclicShiftMirrorBHRest R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₂ R R' S S' ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ (assocInv S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso (assocNat (braid S' R) (𝟙 S) (𝟙 R')).symm (assoc R S' (S ⊗ R') ≫ cyclicShiftMirrorBHRest R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₂ R R' S S' ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerRightIso (pentagonator R S' S R').symm (cyclicShiftMirrorBHRest R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₂ R R' S S' ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R') (whiskerRightIso (whiskerLeftEquivCounit R ((assocUnit S' S R').symm)) ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₂ R R' S S' ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (assocNat (𝟙 R) (braid S' S) (𝟙 R')).symm ((𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₂ R R' S S') (whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirrorR S' S R) R') (assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftBHPre₁₆` (lower module Region6f5a0H1). -/
abbrev cyclicShiftMirrorBHPre₁₆ (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ ((S ⊗ R) ⊗ S') ⊗ R' :=
  cyclicShiftMirrorBHPre₁₂ R R' S S' ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid S' R) ⊗ₘ 𝟙 R') ≫ (assocInv S R S' ⊗ₘ 𝟙 R')

/-- The letterwise mirror of `cyclicShiftBHW₇` (lower module Region6f5a0H1). -/
abbrev cyclicShiftMirrorBHW₇ (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  cyclicShiftMirrorBHPre₁₆ R R' S S' ≫ assoc (S ⊗ R) S' R' ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (braid S R ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S'

/-- The letterwise mirror of `cyclicShiftBHStep₇` (lower module Region6f5a0H1). -/
def cyclicShiftMirrorBHStep₇ (R R' S S' : B) :
    cyclicShiftMirrorBHW₆ R R' S S' ≅ cyclicShiftMirrorBHW₇ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (cyclicShiftMirrorBHPre₁₆ R R' S S' ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (pentagonator R S S' R') ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₆ R R' S S') (whiskerRightIso (assocNat (braid S R) (𝟙 S') (𝟙 R')) (assoc R S (S' ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₆ R R' S S' ≫ assoc (S ⊗ R) S' R') (whiskerRightIso (tensorIdRight (braid S R) S' R') (assoc R S (S' ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₆ R R' S S' ≫ assoc (S ⊗ R) S' R' ≫ (braid S R ⊗ₘ 𝟙 (S' ⊗ R'))) (whiskerRightIso (assocNat (𝟙 R) (𝟙 S) (braid S' R')).symm (cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₆ R R' S S' ≫ assoc (S ⊗ R) S' R' ≫ (braid S R ⊗ₘ 𝟙 (S' ⊗ R'))) (whiskerRightIso (tensorIdLeft R S (braid S' R')) (assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₆ R R' S S' ≫ assoc (S ⊗ R) S' R') (whiskerRightIso (braidInterchange S S' R R') (assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    Iso.refl _


/-- The letterwise mirror of `cyclicShiftBHM` (lower module Region6f5a0H1). -/
abbrev cyclicShiftMirrorBHM (R R' S S' : B) :
    ((S' ⊗ S) ⊗ R) ⊗ R' ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid S' R) ⊗ₘ 𝟙 R') ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (braid S R ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S'

/-- The letterwise mirror of `cyclicShiftBHN` (lower module Region6f5a0H1). -/
abbrev cyclicShiftMirrorBHN (R R' S S' : B) :
    S' ⊗ ((S ⊗ R') ⊗ R) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R)) ≫ assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ cyclicShiftMirrorBHM R R' S S'

/-- The letterwise mirror of `cyclicShiftBHW₈` (lower module Region6f5a0H1). -/
abbrev cyclicShiftMirrorBHW₈ (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ assoc S' (S ⊗ R') R ≫ cyclicShiftMirrorBHN R R' S S'

/-- The letterwise mirror of `cyclicShiftBHStep₈` (lower module Region6f5a0H1). -/
def cyclicShiftMirrorBHStep₈ (R R' S S' : B) :
    cyclicShiftMirrorBHW₇ R R' S S' ≅ cyclicShiftMirrorBHW₈ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (assocNat (𝟙 R') (braid S S') (𝟙 R)).symm ((𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ cyclicShiftMirrorBHN R R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerRightEquivCounit (assocCounit R' S' S) R).symm (assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ cyclicShiftMirrorBHN R R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (pentagonator R' S' S R) (assocInv R' S' (S ⊗ R) ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ cyclicShiftMirrorBHN R R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R) (whiskerRightIso ((assocUnit R' S' (S ⊗ R)).symm) ((braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ cyclicShiftMirrorBHN R R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R) (whiskerRightIso (tensorIdRight (braid R' S') S R).symm (assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ cyclicShiftMirrorBHN R R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (assocNat (braid R' S') (𝟙 S) (𝟙 R)).symm (assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ cyclicShiftMirrorBHN R R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) (whiskerRightIso ((assocUnit (S' ⊗ R') S R).symm) ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ cyclicShiftMirrorBHN R R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) (whiskerRightIso (assocNat (𝟙 S') (braid R' S) (𝟙 R)).symm (cyclicShiftMirrorBHN R R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirrorR R' S S') R) (assoc S' (S ⊗ R') R ≫ cyclicShiftMirrorBHN R R' S S')) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftBHPre₄'` (lower module Region6f5a0H1). -/
abbrev cyclicShiftMirrorBHPre₄' (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ ((S ⊗ S') ⊗ R') ⊗ R :=
  assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)

/-- The letterwise mirror of `cyclicShiftBHW₉` (lower module Region6f5a0H1). -/
abbrev cyclicShiftMirrorBHW₉ (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  cyclicShiftMirrorBHPre₄' R R' S S' ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ (braid S S' ⊗ₘ 𝟙 (R ⊗ R')) ≫ assocInv (S' ⊗ S) R R' ≫ cyclicShiftMirrorBHM R R' S S'

/-- The letterwise mirror of `cyclicShiftBHStep₉` (lower module Region6f5a0H1). -/
def cyclicShiftMirrorBHStep₉ (R R' S S' : B) :
    cyclicShiftMirrorBHW₈ R R' S S' ≅ cyclicShiftMirrorBHW₉ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (cyclicShiftMirrorBHPre₄' R R' S S' ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) (whiskerRightIso (pentagonator S' S R' R) ((𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R)) ≫ assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ cyclicShiftMirrorBHM R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₄' R R' S S') (whiskerRightIso (assocNat (braid S S') (𝟙 R') (𝟙 R)) (assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R)) ≫ assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ cyclicShiftMirrorBHM R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₄' R R' S S' ≫ assoc (S ⊗ S') R' R) (whiskerRightIso (tensorIdRight (braid S S') R' R) (assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R)) ≫ assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ cyclicShiftMirrorBHM R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₄' R R' S S' ≫ assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) (whiskerRightIso (assocNat (𝟙 S') (𝟙 S) (braid R' R)).symm (assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ cyclicShiftMirrorBHM R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₄' R R' S S' ≫ assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) (whiskerRightIso (tensorIdLeft S' S (braid R' R)) (assoc S' S (R ⊗ R') ≫ assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ cyclicShiftMirrorBHM R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₄' R R' S S' ≫ assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R' R)) (whiskerRightIso ((assocUnit S' S (R ⊗ R')).symm) (assocInv (S' ⊗ S) R R' ≫ cyclicShiftMirrorBHM R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₄' R R' S S' ≫ assoc (S ⊗ S') R' R) (whiskerRightIso (braidInterchange S R' S' R) (assocInv (S' ⊗ S) R R' ≫ cyclicShiftMirrorBHM R R' S S')) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftBHM₂` (lower module Region6f5a0H1). -/
abbrev cyclicShiftMirrorBHM₂ (R R' S S' : B) :
    ((S ⊗ S') ⊗ R) ⊗ R' ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  (assoc S S' R ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid S' R) ⊗ₘ 𝟙 R') ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (braid S R ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S'

/-- The letterwise mirror of `cyclicShiftBHPre₃'` (lower module Region6f5a0H1). -/
abbrev cyclicShiftMirrorBHPre₃' (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (S ⊗ (R' ⊗ S')) ⊗ R :=
  assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R)

/-- The letterwise mirror of `cyclicShiftBHPre₉'` (lower module Region6f5a0H1). -/
abbrev cyclicShiftMirrorBHPre₉' (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ ((S ⊗ S') ⊗ R) ⊗ R' :=
  assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R') ≫ assocInv (S ⊗ S') R R'

/-- The letterwise mirror of `cyclicShiftBHPre₁₅'` (lower module Region6f5a0H1). -/
abbrev cyclicShiftMirrorBHPre₁₅' (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (S ⊗ R) ⊗ (R' ⊗ S') :=
  cyclicShiftMirrorBHPre₉' R R' S S' ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ assocInv S R (R' ⊗ S')

/-- The letterwise mirror of `cyclicShiftBHPre₁₉'` (lower module Region6f5a0H1). -/
abbrev cyclicShiftMirrorBHPre₁₉' (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (R ⊗ (R' ⊗ S)) ⊗ S' :=
  cyclicShiftMirrorBHPre₁₅' R R' S S' ≫ assocInv (S ⊗ R) R' S' ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S')

/-- The letterwise mirror of `cyclicShiftBHStep₁₀` (lower module Region6f5a0H1). -/
def cyclicShiftMirrorBHStep₁₀ (R R' S S' : B) :
    cyclicShiftMirrorBHW₉ R R' S S' ≅ cyclicShiftMirrorOpenWord₅Fr R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (cyclicShiftMirrorBHPre₄' R R' S S' ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ (braid S S' ⊗ₘ 𝟙 (R ⊗ R'))) (whiskerRightIso (assocInvNat (braid S' S) (𝟙 R) (𝟙 R')).symm (cyclicShiftMirrorBHM₂ R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₄' R R' S S' ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ (braid S S' ⊗ₘ 𝟙 (R ⊗ R'))) (whiskerRightIso (tensorIdRight (braid S' S) R R') (assocInv (S ⊗ S') R R' ≫ cyclicShiftMirrorBHM₂ R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₄' R R' S S' ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) (whiskerRightIso (whiskerRightEquivCounit (syllepsis S S') (R ⊗ R')) (assocInv (S ⊗ S') R R' ≫ cyclicShiftMirrorBHM₂ R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₃' R R' S S' ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) (whiskerRightIso (assocUnit S (S' ⊗ R') R) ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assocInv (S ⊗ S') R R' ≫ cyclicShiftMirrorBHM₂ R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₃' R R' S S') (whiskerRightIso (assocNat (𝟙 S) (braid R' S') (𝟙 R)) (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assocInv (S ⊗ S') R R' ≫ cyclicShiftMirrorBHM₂ R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₃' R R' S S' ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R))) (whiskerRightIso (pentVar₁Mirror S S' R' R).symm ((𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assocInv (S ⊗ S') R R' ≫ cyclicShiftMirrorBHM₂ R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₃' R R' S S' ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R)) (whiskerRightIso (tensorIdLeft S S' (braid R' R)).symm (assocInv (S ⊗ S') R R' ≫ cyclicShiftMirrorBHM₂ R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₃' R R' S S' ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R)) (whiskerRightIso (assocInvNat (𝟙 S) (𝟙 S') (braid R' R)).symm (assocInv (S ⊗ S') R R' ≫ cyclicShiftMirrorBHM₂ R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₉' R R' S S' ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid S' R) ⊗ₘ 𝟙 R')) (whiskerRightIso (assocUnit S (R ⊗ S') R') ((assocInv S R S' ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (braid S R ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₉' R R' S S' ≫ (assoc S S' R ⊗ₘ 𝟙 R')) (whiskerRightIso (assocNat (𝟙 S) (braid S' R) (𝟙 R')) (assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (braid S R ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₉' R R' S S' ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R'))) (whiskerRightIso (pentVar₁Mirror S R S' R').symm ((𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (braid S R ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₉' R R' S S' ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ assocInv S R (S' ⊗ R')) (whiskerRightIso (tensorIdLeft S R (braid S' R')).symm ((braid S R ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₉' R R' S S' ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R')) (whiskerRightIso (assocInvNat (𝟙 S) (𝟙 R) (braid S' R')).symm ((braid S R ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₅' R R' S S' ≫ (braid S R ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerRightIso ((assocCounit (R ⊗ S) R' S').symm) (assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₅' R R' S S') (whiskerRightIso (tensorIdRight (braid S R) R' S').symm (assocInv (R ⊗ S) R' S' ≫ assoc (R ⊗ S) R' S' ≫ assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₅' R R' S S') (whiskerRightIso (assocInvNat (braid S R) (𝟙 R') (𝟙 S')) (assoc (R ⊗ S) R' S' ≫ assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₅' R R' S S' ≫ assocInv (S ⊗ R) R' S' ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S')) (whiskerRightIso (pentagonator R S R' S').symm (cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₅' R R' S S' ≫ assocInv (S ⊗ R) R' S' ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ assoc R (S ⊗ R') S') (whiskerRightIso (whiskerLeftEquivCounit R ((assocUnit S R' S').symm)) (assocInv R (S ⊗ R') S' ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₅' R R' S S' ≫ assocInv (S ⊗ R) R' S' ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso ((assocUnit R (S ⊗ R') S').symm) (((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₉' R R' S S' ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') (assocUnit R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₉' R R' S S' ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' ≫ assoc R R' (S ⊗ S')) (whiskerRightIso (whiskerLeftEquivUnit R ((assocCounit R' S S').symm)) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₉' R R' S S') (whiskerRightIso ((pentVar₃ R R' S S').symm) ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

/-- The head of `Pᵐ1`: `Wordᵐ₀ ≅ Wordᵐ₅` — the frame change `cyclicShiftMirrorFrame₀` to SU2's letterwise word, the ten mirrored moves, the frame
change back (`cyclicShiftMirrorFrame₅⁻¹`). The mirror of CS's `cyclicShiftBHead₁` (which needs no frames: CS's words are the letterwise ones). -/
def cyclicShiftMirrorBHead₁ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ R R' S S' ≅ cyclicShiftMirrorOpenWord₅ R R' S S' :=
  cyclicShiftMirrorFrame₀ R R' S S' ≪≫ cyclicShiftMirrorBHStep₁ R R' S S' ≪≫ cyclicShiftMirrorBHStep₂ R R' S S' ≪≫ cyclicShiftMirrorBHStep₃ R R' S S' ≪≫ cyclicShiftMirrorBHStep₄ R R' S S' ≪≫ cyclicShiftMirrorBHStep₅ R R' S S' ≪≫ cyclicShiftMirrorBHStep₆ R R' S S' ≪≫ cyclicShiftMirrorBHStep₇ R R' S S' ≪≫ cyclicShiftMirrorBHStep₈ R R' S S' ≪≫ cyclicShiftMirrorBHStep₉ R R' S S' ≪≫ cyclicShiftMirrorBHStep₁₀ R R' S S' ≪≫
    (cyclicShiftMirrorFrame₅ R R' S S').symm

end BraidedMonoidalBicategory
end Cattrace

