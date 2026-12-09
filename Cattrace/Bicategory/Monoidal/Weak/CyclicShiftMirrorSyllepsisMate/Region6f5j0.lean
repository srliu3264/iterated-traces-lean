import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5c1a
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5c1W
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4fD
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandRSlideKillCells

/-!
# Region 6f₅j₀ of the MIRROR mate identity: the three frame junctions of the T window — words and chains (definitions)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5j0` (md5 8728c9dd; DESIGN57.md §7.6.P0 M-(B), block B1). The words `cyclicShiftMirrorBJRest`, `cyclicShiftMirrorBJWord₀/₁/₂` and the six chains `cyclicShiftMirrorBJPath₁/₂/₃`,
`cyclicShiftMirrorBJRoute₁/₂/₃` (with `cyclicShiftMirrorBJTenB`): the statements of the mirror junctions JT-1ᵐ, JT-2ᵐ, JT-3ᵐ are
`cyclicShiftMirrorBJPath_k = cyclicShiftMirrorBJRoute_k`. Definitions only; the route sides are written with the right-strand slide cells
(BrickStrandRSlideCells, BrickStrandRSlideKillCells).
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

/-- The letterwise mirror of `cyclicShiftBJRest` (lower module Region6f5j0). -/
abbrev cyclicShiftMirrorBJRest (R R' S S' : B) :
    R ⊗ ((S ⊗ S') ⊗ R') ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ cyclicShiftMirrorBHTail R R' S S'

/-- The letterwise mirror of `cyclicShiftBJWord₀` (lower module Region6f5j0). -/
abbrev cyclicShiftMirrorBJWord₀ (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  cyclicShiftMirrorBCLeft₈ R R' S S' ≫ cyclicShiftMirrorBCMid R R' S S' ≫ cyclicShiftMirrorBCTail₅ R R' S S'

/-- The letterwise mirror of `cyclicShiftBJWord₁` (lower module Region6f5j0). -/
abbrev cyclicShiftMirrorBJWord₁ (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  cyclicShiftMirrorBHPre₄' R R' S S' ≫ strandROpenL R R' S' S ≫ cyclicShiftMirrorBJRest R R' S S'

/-- The letterwise mirror of `cyclicShiftBJWord₂` (lower module Region6f5j0). -/
abbrev cyclicShiftMirrorBJWord₂ (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ strandROpenR R S' R' S ≫ cyclicShiftMirrorBHTail R R' S S'

/-- The letterwise mirror of `cyclicShiftBJPath₁` (lower module Region6f5j0). -/
def cyclicShiftMirrorBJPath₁ (R R' S S' : B) :
    cyclicShiftMirrorBJWord₀ R R' S S' ≅ cyclicShiftMirrorBJWord₁ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (cyclicShiftMirrorBCNine R R' S S') (cyclicShiftMirrorBCTail₅ R R' S S') ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₄' R R' S S' ≫ assoc (S ⊗ S') R' R) (whiskerRightIso (braidInterchange S R' S' R) (assoc S' S (R ⊗ R') ≫ cyclicShiftMirrorBCTail₅ R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBCLeft₁₀ R R' S S' ≫ (braid S S' ⊗ₘ 𝟙 (R ⊗ R')) ≫ assoc S' S (R ⊗ R')) (cyclicShiftMirrorBCSix R R' S S') ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBCLeft₁₀ R R' S S' ≫ (braid S S' ⊗ₘ 𝟙 (R ⊗ R'))) (whiskerRightIso ((assocUnit S' S (R ⊗ R')).symm) (assocInv (S' ⊗ S) R R' ≫ cyclicShiftMirrorBWin₁₁Yb R R' S S' ≫ assoc R (S ⊗ S') R' ≫ cyclicShiftMirrorBJRest R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBCLeft₁₀ R R' S S') (whiskerRightIso (cyclicShiftMirrorBWin₁₁Right R R' S S') (assoc R (S ⊗ S') R' ≫ cyclicShiftMirrorBJRest R R' S S')) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftBJRoute₁` (lower module Region6f5j0). -/
def cyclicShiftMirrorBJRoute₁ (R R' S S' : B) :
    cyclicShiftMirrorBJWord₀ R R' S S' ≅ cyclicShiftMirrorBJWord₁ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (cyclicShiftMirrorBHPre₄' R R' S S' ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) (whiskerRightIso (strandRSlideAssoc R R' S S') (cyclicShiftMirrorBHRest R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₄' R R' S S') (whiskerRightIso (strandRSlideWhiskerRight R R' S' S) ((𝟙 R ⊗ₘ assoc S' S R') ≫ cyclicShiftMirrorBHRest R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₄' R R' S S' ≫ strandROpenL R R' S' S ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R'))) (whiskerRightIso (whiskerLeftEquivCounit R ((assocUnit S' S R').symm)) ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ cyclicShiftMirrorBJRest R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₄' R R' S S' ≫ strandROpenL R R' S' S) (whiskerRightIso (whiskerLeftEquivCounit R (whiskerRightEquivCounit (syllepsis S S') R')) (cyclicShiftMirrorBJRest R R' S S')) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftBJPath₂` (lower module Region6f5j0). -/
def cyclicShiftMirrorBJPath₂ (R R' S S' : B) :
    cyclicShiftMirrorBJWord₁ R R' S S' ≅ cyclicShiftMirrorBJWord₂ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assocInv (S ⊗ S') R R' ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid S' R) ⊗ₘ 𝟙 R') ≫ (assocInv S R S' ⊗ₘ 𝟙 R')) (cyclicShiftMirrorBCSeven R R' S S') ≪⊗≫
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
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) (whiskerRightIso (cyclicShiftMirrorFrameD R R' S S') ((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ assocInv S R (R' ⊗ S') ≫ (braid S R ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R) (whiskerRightIso (tensorLeftIso₆₆ S (breenFramedIsoMirrorR R' S' R).symm) ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ assocInv S R (R' ⊗ S') ≫ (braid S R ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid S' R)) ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ (braid R' R ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R R' S')) (whiskerRightIso (whiskerLeftEquivCounit S (whiskerLeftEquivCounit R (syllepsis R' S'))) (assocInv S R (R' ⊗ S') ≫ (braid S R ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftBJRoute₂` (lower module Region6f5j0). -/
def cyclicShiftMirrorBJRoute₂ (R R' S S' : B) :
    cyclicShiftMirrorBJWord₁ R R' S S' ≅ cyclicShiftMirrorBJWord₂ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) (whiskerRightIso (strandRSlideAssocInv R R' S' S) ((𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) (whiskerRightIso (strandRSlideNWinRight R S' R' S) (cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftBJTenB` (lower module Region6f5j0). -/
def cyclicShiftMirrorBJTenB (R R' S S' : B) :
    cyclicShiftMirrorBJWord₂ R R' S S' ≅ cyclicShiftMirrorWord₅₂ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid S' R)) ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ (braid R' R ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ (braid S R ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerRightIso ((assocCounit (R ⊗ S) R' S').symm) (assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid S' R)) ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ (braid R' R ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S')) (whiskerRightIso (tensorIdRight (braid S R) R' S').symm (assocInv (R ⊗ S) R' S' ≫ assoc (R ⊗ S) R' S' ≫ assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid S' R)) ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ (braid R' R ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S')) (whiskerRightIso (assocInvNat (braid S R) (𝟙 R') (𝟙 S')) (assoc (R ⊗ S) R' S' ≫ assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid S' R)) ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ (braid R' R ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ assocInv (S ⊗ R) R' S' ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S')) (whiskerRightIso (pentagonator R S R' S').symm (cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid S' R)) ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ (braid R' R ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ assocInv (S ⊗ R) R' S' ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ assoc R (S ⊗ R') S') (whiskerRightIso (whiskerLeftEquivCounit R ((assocUnit S R' S').symm)) (assocInv R (S ⊗ R') S' ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid S' R)) ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ (braid R' R ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ assocInv (S ⊗ R) R' S' ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso ((assocUnit R (S ⊗ R') S').symm) (((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid S' R)) ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ (braid R' R ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ assocInv (S ⊗ R) R' S' ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') (assocUnit R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid S' R)) ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ (braid R' R ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ assocInv (S ⊗ R) R' S' ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' ≫ assoc R R' (S ⊗ S')) (whiskerRightIso (whiskerLeftEquivUnit R ((assocCounit R' S S').symm)) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid S' R)) ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ (braid R' R ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ assocInv (S ⊗ R) R' S' ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S')) (whiskerRightIso ((pentVar₃ R R' S S').symm) ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftBJPath₃` (lower module Region6f5j0). -/
def cyclicShiftMirrorBJPath₃ (R R' S S' : B) :
    cyclicShiftMirrorBJWord₂ R R' S S' ≅ cyclicShiftMirrorMinWord R R' S S' :=
  cyclicShiftMirrorBJTenB R R' S S' ≪≫ cyclicShiftMirrorRedMiddle₅ R R' S S' ≪≫ cyclicShiftMirrorReduce₅Step6 R R' S S'

/-- The letterwise mirror of `cyclicShiftBJRoute₃` (lower module Region6f5j0). -/
def cyclicShiftMirrorBJRoute₃ (R R' S S' : B) :
    cyclicShiftMirrorBJWord₂ R R' S S' ≅ cyclicShiftMirrorMinWord R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R)) (whiskerRightIso (strandRSlideAssoc R S' R' S) ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (strandRSlideWhiskerRight R S' S R') ((𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S'))) (whiskerRightIso (whiskerLeftEquivCounit R ((assocUnit S R' S').symm)) (assocInv R (S ⊗ R') S' ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S') (whiskerRightIso (assocInvNat (𝟙 R) (braid R' S) (𝟙 S')) (((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ assocInv R (R' ⊗ S) S') (whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis R' S)) S') ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerRightIso ((assocCounit (R' ⊗ S) S' R)) ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ assocInv R (R' ⊗ S) S' ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S')) (whiskerRightIso ((assocUnit R (R' ⊗ S) S').symm) ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerRightEquivCounit ((assocUnit R R' S).symm) S') (assoc (R ⊗ R') S S')) ≪⊗≫
    Iso.refl ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')

end BraidedMonoidalBicategory
end Cattrace

