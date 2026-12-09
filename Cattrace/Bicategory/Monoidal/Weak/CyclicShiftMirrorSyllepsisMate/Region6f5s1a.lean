import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5s0
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5c1g

/-!
# Region 6f5s1a of the MIRROR mate identity: the path after B1.1 as its segments — definitions and the two chain splittings

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5s1a` (md5 5c4790f0; DESIGN57.md §7.6.P0 M-(B), block B1). `cyclicShiftMirrorBJTenHead/TenSuffix/RedSuffix`, `bcTenMirror_eq_head_suffix`, `bjPathMirror₂_eq_head_suffix` and the tail cells.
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

/-- The letterwise mirror of `cyclicShiftBJTenHead` (lower module Region6f5s1a). -/
def cyclicShiftMirrorBJTenHead (R R' S S' : B) :=
  whiskerLeftIso (cyclicShiftMirrorBHPre₃' R R' S S' ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) (whiskerRightIso (assocUnit S (S' ⊗ R') R) ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assocInv (S ⊗ S') R R' ≫ cyclicShiftMirrorBHM₂ R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₃' R R' S S') (whiskerRightIso (assocNat (𝟙 S) (braid R' S') (𝟙 R)) (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assocInv (S ⊗ S') R R' ≫ cyclicShiftMirrorBHM₂ R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₃' R R' S S' ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R))) (whiskerRightIso (pentVar₁Mirror S S' R' R).symm ((𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assocInv (S ⊗ S') R R' ≫ cyclicShiftMirrorBHM₂ R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₃' R R' S S' ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R)) (whiskerRightIso (tensorIdLeft S S' (braid R' R)).symm (assocInv (S ⊗ S') R R' ≫ cyclicShiftMirrorBHM₂ R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₃' R R' S S' ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R)) (whiskerRightIso (assocInvNat (𝟙 S) (𝟙 S') (braid R' R)).symm (assocInv (S ⊗ S') R R' ≫ cyclicShiftMirrorBHM₂ R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₉' R R' S S' ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid S' R) ⊗ₘ 𝟙 R')) (whiskerRightIso (assocUnit S (R ⊗ S') R') ((assocInv S R S' ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (braid S R ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₉' R R' S S' ≫ (assoc S S' R ⊗ₘ 𝟙 R')) (whiskerRightIso (assocNat (𝟙 S) (braid S' R) (𝟙 R')) (assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (braid S R ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₉' R R' S S' ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R'))) (whiskerRightIso (pentVar₁Mirror S R S' R').symm ((𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (braid S R ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₉' R R' S S' ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ assocInv S R (S' ⊗ R')) (whiskerRightIso (tensorIdLeft S R (braid S' R')).symm ((braid S R ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₉' R R' S S' ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R')) (whiskerRightIso (assocInvNat (𝟙 S) (𝟙 R) (braid S' R')).symm ((braid S R ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S'))

/-- The letterwise mirror of `cyclicShiftBJTenSuffix` (lower module Region6f5s1a). -/
def cyclicShiftMirrorBJTenSuffix (R R' S S' : B) :=
  whiskerLeftIso (cyclicShiftMirrorBHPre₁₅' R R' S S' ≫ (braid S R ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerRightIso ((assocCounit (R ⊗ S) R' S').symm) (assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₅' R R' S S') (whiskerRightIso (tensorIdRight (braid S R) R' S').symm (assocInv (R ⊗ S) R' S' ≫ assoc (R ⊗ S) R' S' ≫ assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₅' R R' S S') (whiskerRightIso (assocInvNat (braid S R) (𝟙 R') (𝟙 S')) (assoc (R ⊗ S) R' S' ≫ assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₅' R R' S S' ≫ assocInv (S ⊗ R) R' S' ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S')) (whiskerRightIso (pentagonator R S R' S').symm (cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₅' R R' S S' ≫ assocInv (S ⊗ R) R' S' ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ assoc R (S ⊗ R') S') (whiskerRightIso (whiskerLeftEquivCounit R ((assocUnit S R' S').symm)) (assocInv R (S ⊗ R') S' ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₅' R R' S S' ≫ assocInv (S ⊗ R) R' S' ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso ((assocUnit R (S ⊗ R') S').symm) (((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₉' R R' S S' ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') (assocUnit R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₉' R R' S S' ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' ≫ assoc R R' (S ⊗ S')) (whiskerRightIso (whiskerLeftEquivUnit R ((assocCounit R' S S').symm)) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₉' R R' S S') (whiskerRightIso ((pentVar₃ R R' S S').symm) ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl (cyclicShiftMirrorOpenWord₅Fr R R' S S')

/-- The letterwise mirror of `cyclicShiftBJRedSuffix` (lower module Region6f5s1a). -/
def cyclicShiftMirrorBJRedSuffix (R R' S S' : B) :=
  whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) (whiskerRightIso (cyclicShiftMirrorFrameD R R' S S') ((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ assocInv S R (R' ⊗ S') ≫ (braid S R ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R) (whiskerRightIso (tensorLeftIso₆₆ S (breenFramedIsoMirrorR R' S' R).symm) ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ assocInv S R (R' ⊗ S') ≫ (braid S R ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid S' R)) ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ (braid R' R ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R R' S')) (whiskerRightIso (whiskerLeftEquivCounit S (whiskerLeftEquivCounit R (syllepsis R' S'))) (assocInv S R (R' ⊗ S') ≫ (braid S R ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    Iso.refl (cyclicShiftMirrorBJWord₂ R R' S S')

/-- The letterwise mirror of `bcTen_eq_head_suffix` (lower module Region6f5s1a). -/
theorem bcTenMirror_eq_head_suffix (R R' S S' : B) :
    cyclicShiftMirrorBCTen R R' S S' = Iso.refl _ ≪⊗≫
      cyclicShiftMirrorBJTenHead R R' S S' ≪⊗≫ cyclicShiftMirrorBJTenSuffix R R' S S' := by
  simp only [cyclicShiftMirrorBCTen, cyclicShiftMirrorBJTenHead, cyclicShiftMirrorBJTenSuffix, bicategoricalIsoComp, Iso.trans_assoc]

/-- The letterwise mirror of `bjPath₂_eq_head_suffix` (lower module Region6f5s1a). -/
theorem bjPathMirror₂_eq_head_suffix (R R' S S' : B) :
    cyclicShiftMirrorBJPath₂ R R' S S' = Iso.refl _ ≪⊗≫
      whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assocInv (S ⊗ S') R R' ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid S' R) ⊗ₘ 𝟙 R') ≫ (assocInv S R S' ⊗ₘ 𝟙 R')) (cyclicShiftMirrorBCSeven R R' S S') ≪⊗≫
      cyclicShiftMirrorBJTenHead R R' S S' ≪⊗≫ cyclicShiftMirrorBJRedSuffix R R' S S' := by
  simp only [cyclicShiftMirrorBJPath₂, cyclicShiftMirrorBJTenHead, cyclicShiftMirrorBJRedSuffix, bicategoricalIsoComp, Iso.trans_assoc]

/-- The letterwise mirror of `cyclicShiftBJWordTen` (lower module Region6f5s1a). -/
abbrev cyclicShiftMirrorBJWordTen (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') ≫ assocInv (S ⊗ S') R R' ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ assocInv S R (R' ⊗ S') ≫ (braid S R ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S'

/-- The letterwise mirror of `cyclicShiftBJEight` (lower module Region6f5s1a). -/
def cyclicShiftMirrorBJEight (R R' S S' : B) :
    cyclicShiftMirrorBHW₅ R R' S S' ≅ cyclicShiftMirrorBJWord₀ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (cyclicShiftMirrorBCEight R R' S S') (cyclicShiftMirrorBCMid R R' S S' ≫ cyclicShiftMirrorBCTail₅ R R' S S') ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftBJSevHead` (lower module Region6f5s1a). -/
def cyclicShiftMirrorBJSevHead (R R' S S' : B) :
    cyclicShiftMirrorBJWord₁ R R' S S' ≅ cyclicShiftMirrorBJWordTen R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assocInv (S ⊗ S') R R' ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid S' R) ⊗ₘ 𝟙 R') ≫ (assocInv S R S' ⊗ₘ 𝟙 R')) (cyclicShiftMirrorBCSeven R R' S S') ≪⊗≫
    cyclicShiftMirrorBJTenHead R R' S S' ≪⊗≫ Iso.refl _

/-- The letterwise mirror of `cyclicShiftBJTenTail` (lower module Region6f5s1a). -/
def cyclicShiftMirrorBJTenTail (R R' S S' : B) :
    cyclicShiftMirrorBJWordTen R R' S S' ≅ cyclicShiftMirrorOpenWord₅Fr R R' S S' :=
  Iso.refl _ ≪⊗≫ cyclicShiftMirrorBJTenSuffix R R' S S'

/-- The letterwise mirror of `cyclicShiftBJRedTail` (lower module Region6f5s1a). -/
def cyclicShiftMirrorBJRedTail (R R' S S' : B) :
    cyclicShiftMirrorBJWordTen R R' S S' ≅ cyclicShiftMirrorBJWord₂ R R' S S' :=
  Iso.refl _ ≪⊗≫ cyclicShiftMirrorBJRedSuffix R R' S S'

/-- The letterwise mirror of `cyclicShiftBJRedCore` (lower module Region6f5s1a). -/
def cyclicShiftMirrorBJRedCore (R R' S S' : B) :
    (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') ≫ assocInv (S ⊗ S') R R' ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≅
      (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid S' R)) ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ (braid R' R ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R R' S') :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) (whiskerRightIso (cyclicShiftMirrorFrameD R R' S S') ((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')))) ≪⊗≫
    whiskerRightIso (tensorLeftIso₆₆ S (breenFramedIsoMirrorR R' S' R).symm) ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R'))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid S' R)) ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ (braid R' R ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R R' S')) (whiskerLeftEquivCounit S (whiskerLeftEquivCounit R (syllepsis R' S'))) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftBJTenCore` (lower module Region6f5s1a). -/
def cyclicShiftMirrorBJTenCore (R R' S S' : B) :
    (braid S R ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S' ≅
      assocInv (S ⊗ R) R' S' ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((braid S R ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerRightIso ((assocCounit (R ⊗ S) R' S').symm) (assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerRightIso (tensorIdRight (braid S R) R' S').symm (assocInv (R ⊗ S) R' S' ≫ assoc (R ⊗ S) R' S' ≫ assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S') ≪⊗≫
    whiskerRightIso (assocInvNat (braid S R) (𝟙 R') (𝟙 S')) (assoc (R ⊗ S) R' S' ≫ assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (S ⊗ R) R' S' ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S')) (whiskerRightIso (pentagonator R S R' S').symm (cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv (S ⊗ R) R' S' ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ assoc R (S ⊗ R') S') (whiskerRightIso (whiskerLeftEquivCounit R ((assocUnit S R' S').symm)) (assocInv R (S ⊗ R') S' ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assocInv (S ⊗ R) R' S' ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso ((assocUnit R (S ⊗ R') S').symm) (((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assocInv (S ⊗ R) R' S' ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') (assocUnit R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (assocInv (S ⊗ R) R' S' ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' ≫ assoc R R' (S ⊗ S')) (whiskerRightIso (whiskerLeftEquivUnit R ((assocCounit R' S S').symm)) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (S ⊗ R) R' S' ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S')) (whiskerRightIso ((pentVar₃ R R' S S').symm) ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace

