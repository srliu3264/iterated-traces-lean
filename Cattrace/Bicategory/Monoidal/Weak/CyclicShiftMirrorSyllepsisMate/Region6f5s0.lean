import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5jc0
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5a0P3
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTetrahedronRWordG
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTetrahedronRWordF

/-!
# Region 6f5s0 of the MIRROR mate identity: the surgery of block B1ᵐ after B1.1 — the cells between the junctions (definitions)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5s0` (md5 347ce6e3; DESIGN57.md §7.6.P0 M-(B), block B1). `cyclicShiftMirrorBJTheta`, `…BJWordTgt`, `…BJFirst`, `…BJLast`, `…BJKills`, `…BJLastTail`, `…BJPairHead`. Definitions only.
ASYMMETRY (as in Region6f5a0H1ᵐ): CS's end words `cyclicShiftOpenWord₀/₅` are `blockBraidWordR` words, the landed mirror words `blockBraidWordL`
words; the cells run between SU2's letterwise `cyclicShiftMirrorOpenWord₀Fr/₅Fr`, and a head `Wordᵐ₀ ≅ Wordᵐ₅` is framed by
`cyclicShiftMirrorFrame₀` in front and `(cyclicShiftMirrorFrame₅)⁻¹` behind.
Letterwise mirror by hand BB's generator (`gen_region.py` on `gm.py`, run from `BB3/s3/`: objects reversed, `assoc ↔ assocInv`, `hexR ↔ hexS`,
`pentagonator ↔ pentRev`, `assocNat ↔ assocInvNat`, `tensorLeftComp ↔ tensorRightComp`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`,
`assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `cyclicShiftX ↦ cyclicShiftMirrorX` at the same
`R R' S S'`; generic declarations are twins at the lower argument lists: `slide… ↦ slideR…`, `HexS ↦ HexR`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letterwise mirror of `cyclicShiftBJTheta` (lower module Region6f5s0). -/
def cyclicShiftMirrorBJTheta (R R' S S' : B) :
    cyclicShiftMirrorBJWordSrc R R' S S' ≅ cyclicShiftMirrorBJWord₀ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirrorR R' S S') R) (assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R)) ≫ (𝟙 S' ⊗ₘ assocInv S R R') ≫ (𝟙 S' ⊗ₘ (braid S R ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc R S' (S ⊗ R') ≫ cyclicShiftMirrorBHRest R R' S S')) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftBJWordTgt` (lower module Region6f5s0). -/
abbrev cyclicShiftMirrorBJWordTgt (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  assocInv (R' ⊗ S) S' R ≫ triangleSlideRWordTgt R S' S R' ≫ cyclicShiftMirrorBHRest R R' S S'

/-- The letterwise mirror of `cyclicShiftBJFirst` (lower module Region6f5s0). -/
def cyclicShiftMirrorBJFirst (R R' S S' : B) :
    cyclicShiftMirrorBJWordSrc R R' S S' ≅ cyclicShiftMirrorBJWordTgt R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (triangleSlideRRouteFirst R S' S R') (cyclicShiftMirrorBHRest R R' S S')) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftBJLast` (lower module Region6f5s0). -/
def cyclicShiftMirrorBJLast (R R' S S' : B) :
    cyclicShiftMirrorBJWordSrc R R' S S' ≅ cyclicShiftMirrorBJWordTgt R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (triangleSlideRRouteLast R S' S R') (cyclicShiftMirrorBHRest R R' S S')) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftBJKills` (lower module Region6f5s0). -/
def cyclicShiftMirrorBJKills (R R' S S' : B) :
    cyclicShiftMirrorBJWordTgt R R' S S' ≅ cyclicShiftMirrorMinWord R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R'))) (whiskerRightIso (whiskerLeftEquivCounit R ((assocUnit S' S R').symm)) ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ (𝟙 R ⊗ₘ assocInv S S' R')) (whiskerRightIso (whiskerLeftEquivCounit R (whiskerRightEquivCounit (syllepsis S S') R')) ((𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S'))) (whiskerRightIso ((whiskerLeftEquivUnit R ((assocCounit S S' R').symm)).symm) ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S')) (whiskerRightIso (whiskerLeftEquivCounit R (whiskerLeftEquivCounit S (syllepsis R' S'))) ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S'))) (whiskerRightIso (whiskerLeftEquivCounit R ((assocUnit S R' S').symm)) (assocInv R (S ⊗ R') S' ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S') (whiskerRightIso (assocInvNat (𝟙 R) (braid R' S) (𝟙 S')) (((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ assocInv R (R' ⊗ S) S') (whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis R' S)) S') ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerRightIso ((assocCounit (R' ⊗ S) S' R)) ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ assocInv R (R' ⊗ S) S' ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S')) (whiskerRightIso ((assocUnit R (R' ⊗ S) S').symm) ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerRightEquivCounit ((assocUnit R R' S).symm) S') (assoc (R ⊗ R') S S')) ≪⊗≫
    Iso.refl ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')

/-- The letterwise mirror of `cyclicShiftBJLastTail` (lower module Region6f5s0). -/
def cyclicShiftMirrorBJLastTail (R R' S S' : B) :
    cyclicShiftMirrorBJCWord R R' S S' ≅ cyclicShiftMirrorBJWordTgt R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R)) (whiskerRightIso (strandRSlideAssocInv R S S' R') ((𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ cyclicShiftMirrorBHRest R R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (strandRSlideWhiskerLeft R S' S R') ((𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ cyclicShiftMirrorBHRest R R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (strandRSlideAssoc R S' S R') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ cyclicShiftMirrorBHRest R R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S') (whiskerRightIso (tensorLeftIso₆₆ R (breenFramedIsoMirrorR R' S S')) (cyclicShiftMirrorBHRest R R' S S')) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftBJPairHead` (lower module Region6f5s0). -/
def cyclicShiftMirrorBJPairHead (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀Fr R R' S S' ≅ cyclicShiftMirrorWord₀₂ R R' S S' ≫ cyclicShiftMirrorBPairWord R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (cyclicShiftMirrorOpenWord₀Fr R R' S S') (cyclicShiftMirrorBPairOpen R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorReduce₀Step1 R R' S S' ≪≫ cyclicShiftMirrorReduce₀Step2 R R' S S') (cyclicShiftMirrorBPairWord R R' S S') ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace

