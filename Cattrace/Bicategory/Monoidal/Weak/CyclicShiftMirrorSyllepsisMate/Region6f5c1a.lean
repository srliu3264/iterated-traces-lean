import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5a0H1

/-!
# Region 6f₅c₁a of the MIRROR mate identity: the cores of Steps 6–10 of `cyclicShiftMirrorBHead₁`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5c1a` (md5 554185bc; DESIGN57.md §7.6.P0 M-(B), block B1). The cores `cyclicShiftMirrorBCSix … BCTen` (the cells of the steps with the untouched context stripped) and the words they run between; definitions only.
Letterwise mirror by `BB/cs/s3/gen_region.py` on `gm.py` (as Region6f5a0H1ᵐ: the words between SU2's letterwise `…OpenWord₀Fr/₅Fr`; left and right
contexts exchange).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letterwise mirror of `cyclicShiftBCTail₅` (lower module Region6f5c1a). -/
abbrev cyclicShiftMirrorBCTail₅ (R R' S S' : B) :
    S' ⊗ (S ⊗ (R ⊗ R')) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  (𝟙 S' ⊗ₘ assocInv S R R') ≫ (𝟙 S' ⊗ₘ (braid S R ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ cyclicShiftMirrorBHQ' R R' S S'

/-- The letterwise mirror of `cyclicShiftBCTail₆f` (lower module Region6f5c1a). -/
abbrev cyclicShiftMirrorBCTail₆f (R R' S S' : B) :
    S' ⊗ (S ⊗ (R ⊗ R')) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ cyclicShiftMirrorBHTail R R' S S'

/-- The letterwise mirror of `cyclicShiftBCTail₆` (lower module Region6f5c1a). -/
abbrev cyclicShiftMirrorBCTail₆ (R R' S S' : B) :
    S' ⊗ (S ⊗ (R ⊗ R')) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid S' R) ⊗ₘ 𝟙 R') ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ cyclicShiftMirrorBHTail R R' S S'

/-- The letterwise mirror of `cyclicShiftBCTail₇` (lower module Region6f5c1a). -/
abbrev cyclicShiftMirrorBCTail₇ (R R' S S' : B) :
    S' ⊗ (S ⊗ (R ⊗ R')) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ cyclicShiftMirrorBHM R R' S S'

/-- The letterwise mirror of `cyclicShiftBCLeft₅` (lower module Region6f5c1a). -/
abbrev cyclicShiftMirrorBCLeft₅ (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ S' ⊗ ((S ⊗ R') ⊗ R) :=
  cyclicShiftMirrorBHPre₇ R R' S S' ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R))

/-- The letterwise mirror of `cyclicShiftBCLeft₈` (lower module Region6f5c1a). -/
abbrev cyclicShiftMirrorBCLeft₈ (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ S' ⊗ ((S ⊗ R') ⊗ R) :=
  assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ assoc S' (S ⊗ R') R

/-- The letterwise mirror of `cyclicShiftBCMid` (lower module Region6f5c1a). -/
abbrev cyclicShiftMirrorBCMid (R R' S S' : B) :
    S' ⊗ ((S ⊗ R') ⊗ R) ⟶ S' ⊗ (S ⊗ (R ⊗ R')) :=
  (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R))

/-- The letterwise mirror of `cyclicShiftBCLeft₉` (lower module Region6f5c1a). -/
abbrev cyclicShiftMirrorBCLeft₉ (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ S' ⊗ (S ⊗ (R ⊗ R')) :=
  cyclicShiftMirrorBHPre₄' R R' S S' ≫ assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R' R) ≫ assoc S' S (R ⊗ R')

/-- The letterwise mirror of `cyclicShiftBCSeven₀` (lower module Region6f5c1a). -/
abbrev cyclicShiftMirrorBCSeven₀ (R R' S S' : B) :
    ((S ⊗ R) ⊗ S') ⊗ R' ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ cyclicShiftMirrorBHTail R R' S S'

/-- The letterwise mirror of `cyclicShiftBCSeven₁` (lower module Region6f5c1a). -/
abbrev cyclicShiftMirrorBCSeven₁ (R R' S S' : B) :
    ((S ⊗ R) ⊗ S') ⊗ R' ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  assoc (S ⊗ R) S' R' ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (braid S R ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S'

/-- The letterwise mirror of `cyclicShiftBCLeft₁₀` (lower module Region6f5c1a). -/
abbrev cyclicShiftMirrorBCLeft₁₀ (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (S ⊗ S') ⊗ (R ⊗ R') :=
  cyclicShiftMirrorBHPre₄' R R' S S' ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)

/-- The letterwise mirror of `cyclicShiftBCW₉k` (lower module Region6f5c1a). -/
abbrev cyclicShiftMirrorBCW₉k (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  cyclicShiftMirrorBHPre₄' R R' S S' ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assocInv (S ⊗ S') R R' ≫ cyclicShiftMirrorBHM₂ R R' S S'

/-- The letterwise mirror of `cyclicShiftBCSix` (lower module Region6f5c1a). -/
def cyclicShiftMirrorBCSix (R R' S S' : B) :
    cyclicShiftMirrorBCTail₅ R R' S S' ≅ cyclicShiftMirrorBCTail₆f R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv S R R') ≫ (𝟙 S' ⊗ₘ (braid S R ⊗ₘ 𝟙 R'))) (whiskerRightIso ((assocCounit S' (R ⊗ S) R').symm) ((𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ cyclicShiftMirrorBHQ' R R' S S')) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv S R R')) (whiskerRightIso (assocInvNat (𝟙 S') (braid S R) (𝟙 R')) (assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ cyclicShiftMirrorBHQ' R R' S S')) ≪⊗≫
    whiskerRightIso ((assocCounit S' S (R ⊗ R')).symm) ((𝟙 S' ⊗ₘ assocInv S R R') ≫ assocInv S' (S ⊗ R) R' ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ cyclicShiftMirrorBHQ' R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv S' S (R ⊗ R')) (whiskerRightIso (pentVar₂Mirror S' S R R').symm (((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ cyclicShiftMirrorBHQ' R R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R')) (whiskerRightIso (whiskerRightEquivCounit (assocCounit S' R S) R').symm (assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ cyclicShiftMirrorBHQ' R R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ (assocInv S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso (pentagonator S' R S R') (assocInv S' R (S ⊗ R') ≫ cyclicShiftMirrorBHQ' R R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R') (whiskerRightIso ((assocUnit S' R (S ⊗ R')).symm) (cyclicShiftMirrorBHQ' R R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R') (whiskerRightIso (tensorIdRight (braid S' R) S R').symm (assoc R S' (S ⊗ R') ≫ cyclicShiftMirrorBHRest R R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ (assocInv S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso (assocNat (braid S' R) (𝟙 S) (𝟙 R')).symm (assoc R S' (S ⊗ R') ≫ cyclicShiftMirrorBHRest R R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerRightIso (pentagonator R S' S R').symm (cyclicShiftMirrorBHRest R R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R') (whiskerRightIso (whiskerLeftEquivCounit R ((assocUnit S' S R').symm)) ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (assocNat (𝟙 R) (braid S' S) (𝟙 R')).symm ((𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftBCSeven` (lower module Region6f5c1a). -/
def cyclicShiftMirrorBCSeven (R R' S S' : B) :
    cyclicShiftMirrorBCSeven₀ R R' S S' ≅ cyclicShiftMirrorBCSeven₁ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (pentagonator R S S' R') ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerRightIso (assocNat (braid S R) (𝟙 S') (𝟙 R')) (assoc R S (S' ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ cyclicShiftMirrorBHTail R R' S S') ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ R) S' R') (whiskerRightIso (tensorIdRight (braid S R) S' R') (assoc R S (S' ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ R) S' R' ≫ (braid S R ⊗ₘ 𝟙 (S' ⊗ R'))) (whiskerRightIso (assocNat (𝟙 R) (𝟙 S) (braid S' R')).symm (cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ R) S' R' ≫ (braid S R ⊗ₘ 𝟙 (S' ⊗ R'))) (whiskerRightIso (tensorIdLeft R S (braid S' R')) (assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ R) S' R') (whiskerRightIso (braidInterchange S S' R R') (assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftBCEight` (lower module Region6f5c1a). -/
def cyclicShiftMirrorBCEight (R R' S S' : B) :
    cyclicShiftMirrorBCLeft₅ R R' S S' ≅ cyclicShiftMirrorBCLeft₈ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (assocNat (𝟙 R') (braid S S') (𝟙 R)).symm ((𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerRightEquivCounit (assocCounit R' S' S) R).symm (assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (pentagonator R' S' S R) (assocInv R' S' (S ⊗ R) ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R) (whiskerRightIso ((assocUnit R' S' (S ⊗ R)).symm) ((braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R) (whiskerRightIso (tensorIdRight (braid R' S') S R).symm (assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (assocNat (braid R' S') (𝟙 S) (𝟙 R)).symm (assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) (whiskerRightIso ((assocUnit (S' ⊗ R') S R).symm) ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) (assocNat (𝟙 S') (braid R' S) (𝟙 R)).symm ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirrorR R' S S') R) (assoc S' (S ⊗ R') R)) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftBCNine` (lower module Region6f5c1a). -/
def cyclicShiftMirrorBCNine (R R' S S' : B) :
    cyclicShiftMirrorBCLeft₈ R R' S S' ≫ cyclicShiftMirrorBCMid R R' S S' ≅
      cyclicShiftMirrorBCLeft₉ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (cyclicShiftMirrorBHPre₄' R R' S S' ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) (whiskerRightIso (pentagonator S' S R' R) ((𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R)))) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₄' R R' S S') (whiskerRightIso (assocNat (braid S S') (𝟙 R') (𝟙 R)) (assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R)))) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₄' R R' S S' ≫ assoc (S ⊗ S') R' R) (whiskerRightIso (tensorIdRight (braid S S') R' R) (assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R)))) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₄' R R' S S' ≫ assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) (assocNat (𝟙 S') (𝟙 S) (braid R' R)).symm ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₄' R R' S S' ≫ assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) (whiskerRightIso (tensorIdLeft S' S (braid R' R)) (assoc S' S (R ⊗ R'))) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftBCKill` (lower module Region6f5c1a). -/
def cyclicShiftMirrorBCKill (R R' S S' : B) :
    (braid S S' ⊗ₘ 𝟙 (R ⊗ R')) ≫ assocInv (S' ⊗ S) R R' ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≅
      assocInv (S ⊗ S') R R' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((braid S S' ⊗ₘ 𝟙 (R ⊗ R'))) (assocInvNat (braid S' S) (𝟙 R) (𝟙 R')).symm ≪⊗≫
    whiskerLeftIso ((braid S S' ⊗ₘ 𝟙 (R ⊗ R'))) (whiskerRightIso (tensorIdRight (braid S' S) R R') (assocInv (S ⊗ S') R R')) ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (syllepsis S S') (R ⊗ R')) (assocInv (S ⊗ S') R R') ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftBCTen` (lower module Region6f5c1a). -/
def cyclicShiftMirrorBCTen (R R' S S' : B) :
    cyclicShiftMirrorBCW₉k R R' S S' ≅ cyclicShiftMirrorOpenWord₅Fr R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (cyclicShiftMirrorBHPre₃' R R' S S' ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) (whiskerRightIso (assocUnit S (S' ⊗ R') R) ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assocInv (S ⊗ S') R R' ≫ cyclicShiftMirrorBHM₂ R R' S S')) ≪⊗≫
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

end BraidedMonoidalBicategory
end Cattrace

