import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5s1a
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3d2

/-!
# Region 6f5s1c of the MIRROR mate identity: the one interchange — the frames behind the kill

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5s1c` (md5 6e01a092; DESIGN57.md §7.6.P0 M-(B), block B1). `bjTenTailMirror_red_eq_exchange`, `bjRedTailMirror_tenB_eq_exchange`, `bjTenTailMirror_red_eq`, `bjPathMirror₂_eq_sevHead_redTail` (the bare
interchange is CS's generic `whiskerIso_exchange_left_right`, lower Region6f3d2, cited).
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

/-- The letterwise mirror of `bjTenTail_red_eq_exchange` (lower module Region6f5s1c). -/
theorem bjTenTailMirror_red_eq_exchange (R R' S S' : B) :
    cyclicShiftMirrorBJTenTail R R' S S' ≪≫ cyclicShiftMirrorReduce₅Step1 R R' S S' ≪≫ cyclicShiftMirrorReduce₅Step2 R R' S S' =
      Iso.refl _ ≪⊗≫ (whiskerLeftIso ((assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R) ≫ ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') ≫ assocInv (S ⊗ S') R R' ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R'))) ≫ (assocInv S R (R' ⊗ S'))) (cyclicShiftMirrorBJTenCore R R' S S') ≪≫ whiskerRightIso (whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorBJRedCore R R' S S') (assocInv S R (R' ⊗ S')))) (assocInv (S ⊗ R) R' S' ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
      Iso.refl _ := by
  ext
  simp only [cyclicShiftMirrorBJTenTail, cyclicShiftMirrorBJTenSuffix, cyclicShiftMirrorReduce₅Step1, cyclicShiftMirrorReduce₅Step2, cyclicShiftMirrorBJTenCore, cyclicShiftMirrorBJRedCore, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The letterwise mirror of `bjRedTail_tenB_eq_exchange` (lower module Region6f5s1c). -/
theorem bjRedTailMirror_tenB_eq_exchange (R R' S S' : B) :
    cyclicShiftMirrorBJRedTail R R' S S' ≪≫ cyclicShiftMirrorBJTenB R R' S S' =
      Iso.refl _ ≪⊗≫ (whiskerRightIso (whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorBJRedCore R R' S S') (assocInv S R (R' ⊗ S')))) ((braid S R ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S') ≪≫ whiskerLeftIso ((assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R) ≫ ((𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid S' R)) ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ (braid R' R ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R R' S')) ≫ (assocInv S R (R' ⊗ S'))) (cyclicShiftMirrorBJTenCore R R' S S')) ≪⊗≫
      Iso.refl _ := by
  ext
  simp only [cyclicShiftMirrorBJRedTail, cyclicShiftMirrorBJRedSuffix, cyclicShiftMirrorBJTenB, cyclicShiftMirrorBJTenCore, cyclicShiftMirrorBJRedCore, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The letterwise mirror of `bjTenTail_red_eq` (lower module Region6f5s1c). -/
theorem bjTenTailMirror_red_eq (R R' S S' : B) :
    cyclicShiftMirrorBJTenTail R R' S S' ≪≫ cyclicShiftMirrorReduce₅Step1 R R' S S' ≪≫ cyclicShiftMirrorReduce₅Step2 R R' S S' =
      cyclicShiftMirrorBJRedTail R R' S S' ≪≫ cyclicShiftMirrorBJTenB R R' S S' := by
  rw [bjTenTailMirror_red_eq_exchange, bjRedTailMirror_tenB_eq_exchange, whiskerIso_exchange_left_right]

/-- The letterwise mirror of `bjPath₂_eq_sevHead_redTail` (lower module Region6f5s1c). -/
theorem bjPathMirror₂_eq_sevHead_redTail (R R' S S' : B) :
    cyclicShiftMirrorBJPath₂ R R' S S' = cyclicShiftMirrorBJSevHead R R' S S' ≪≫ cyclicShiftMirrorBJRedTail R R' S S' := by
  rw [bjPathMirror₂_eq_head_suffix]
  ext
  simp only [cyclicShiftMirrorBJSevHead, cyclicShiftMirrorBJRedTail, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace

