import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5j0
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f0
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandRSlideCells
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# Region 6f5s2d of the MIRROR mate identity: the route of the third junction, cell by cell (surgery of block B1ᵐ, step s2ᵐ: `bjRoutesMirror_eq_first_kills`)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB2, 2026-12-02): the mirror of G3 hand GR's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5s2d` (md5 2bca81c3; DESIGN57.md §7.6.P0 M-(B), block B1). `bjRouteMirror₃_hom_eq`: the adapter from `cyclicShiftMirrorBJWord₂`, the slides 5 and 6 in the context of the generic exchange, the third
bracket. Coherence.
ASYMMETRY (as in Region6f5a0H1ᵐ): CS's end words `cyclicShiftOpenWord₀/₅` are `blockBraidWordR` words, the landed mirror words `blockBraidWordL`
words; the cells run between SU2's letterwise `cyclicShiftMirrorOpenWord₀Fr/₅Fr`, and a head `Wordᵐ₀ ≅ Wordᵐ₅` is framed by
`cyclicShiftMirrorFrame₀` in front and `(cyclicShiftMirrorFrame₅)⁻¹` behind.
Letterwise mirror by hand BB's generator (`gen_region.py` on `gm.py`, run from the copy `BB/s2m/` of BB3's tools: objects reversed, `assoc ↔ assocInv`, `hexR ↔ hexS`,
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

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `bjRoute₃_hom_eq` (lower module Region6f5s2d). -/
theorem bjRouteMirror₃_hom_eq (R R' S S' : B) :
    (cyclicShiftMirrorBJRoute₃ R R' S S').hom =
      (⊗𝟙 : assocInv (R' ⊗ S) S' R ≫ (((((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) ≫ ((assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid S' R)) ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ (braid R' R ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ (braid S R ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc R S (R' ⊗ S')) ≫ ((𝟙 R ⊗ₘ assocInv S R' S')))) ≫ (assocInv R (S ⊗ R') S' ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≅
      cyclicShiftMirrorBJWord₂ R R' S S').inv ≫ (assocInv (R' ⊗ S) S' R ◁ (((α_ (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid S' R)) ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ (braid R' R ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ (braid S R ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc R S (R' ⊗ S')) ((𝟙 R ⊗ₘ assocInv S R' S'))).inv ≫ (𝟙 ((((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) ≫ (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid S' R)) ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ (braid R' R ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ (braid S R ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc R S (R' ⊗ S'))) ⊗≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ◁ (strandRSlideAssoc R S' R' S).hom ⊗≫ (strandRSlideWhiskerRight R S' S R').hom ▷ (𝟙 R ⊗ₘ assoc S R' S') ⊗≫ 𝟙 (assoc (R' ⊗ S) S' R ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S'))) ▷ ((𝟙 R ⊗ₘ assocInv S R' S'))) ▷ (assocInv R (S ⊗ R') S' ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S'))) ≫ (𝟙 (assocInv (R' ⊗ S) S' R ≫ (((assoc (R' ⊗ S) S' R ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S')) ≫ ((𝟙 R ⊗ₘ assocInv S R' S'))) ≫ (assocInv R (S ⊗ R') S' ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S'))) ⊗≫
      (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S'))) ◁ ((whiskerLeftEquivCounit R ((assocUnit S R' S').symm)).hom ▷ (assocInv R (S ⊗ R') S' ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ⊗≫
      (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S') ◁ ((assocInvNat (𝟙 R) (braid R' S) (𝟙 S')).hom ▷ (((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ⊗≫
      (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ assocInv R (R' ⊗ S) S') ◁ ((whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis R' S)) S').hom ▷ ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ⊗≫
      (assocCounit (R' ⊗ S) S' R).hom ▷ ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ assocInv R (R' ⊗ S) S' ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ⊗≫
      ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S')) ◁ ((assocUnit R (R' ⊗ S) S').inv ▷ ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ⊗≫
      ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S')) ◁ ((whiskerRightEquivCounit ((assocUnit R R' S).symm) S').hom ▷ assoc (R ⊗ R') S S') ⊗≫
      𝟙 ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) := by
  simp only [cyclicShiftMirrorBJRoute₃, cyclicShiftMirrorMinWord, Iso.symm_hom, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace

