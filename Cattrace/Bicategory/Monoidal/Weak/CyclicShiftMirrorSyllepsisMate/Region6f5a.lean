import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5a3
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5a3M2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5a3N

/-!
# Region 6f5a of the MIRROR mate identity: the normal form of the P′ᵐ-side of `Mᵐ₁₆` — `cyclicShiftMirrorPPrimeNF`, `pPrimeMirror_eq_nf`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02): the mirror of RB2's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5a` (md5 5f67909f; Stage 3 HEAD block, Region6f5a `pPrime_eq_nf`: the normal form of the P′ᵐ-side of `Mᵐ₁₆`). `pPrimeCoreMirror_eq_nf` (the core is its normal form: the two blocks of cells differ in one pinned window, which the three moves rewrite),
`cyclicShiftMirrorPPrimeNF R R' S S' : Wordᵐ₀ ≅ vᵐ3` and `pPrimeMirror_eq_nf`: the first factor of `middleMMirror₁₆_split` equals it.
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

/-- The letterwise mirror of `pPrimeCore_eq_nf` (lower module Region6f5a). -/
theorem pPrimeCoreMirror_eq_nf (R R' S S' : B) :
    cyclicShiftMirrorPPrimeCore R R' S S' = cyclicShiftMirrorPPrimeCoreNF R R' S S' := by
  ext
  rw [pPrimeCoreMirror_hom_eq_cells, pPrimeCoreNFMirror_hom_eq_cells, (pPrimeCoreMirror_moves₁ R R' S S').trans ((pPrimeCoreMirror_moves₂ R R' S S'))]

/-- The letterwise mirror of `cyclicShiftPPrimeNF` (lower module Region6f5a). -/
def cyclicShiftMirrorPPrimeNF (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ R R' S S' ≅ cyclicShiftMirrorV3 R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S) (cyclicShiftMirrorPPrimeCoreNF R R' S S') ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `pPrime_eq_nf` (lower module Region6f5a). -/
theorem pPrimeMirror_eq_nf (R R' S S' : B) :
    (Iso.refl _ ≪⊗≫ cyclicShiftMirrorStage3F₀ R R' S S' ≪⊗≫
      cyclicShiftMirrorStage3Y₁ R R' S S' ≪⊗≫ cyclicShiftMirrorStage3Y₂ R R' S S' ≪⊗≫
      cyclicShiftMirrorStage3GBF R R' S S' : cyclicShiftMirrorOpenWord₀ R R' S S' ≅
      cyclicShiftMirrorV3 R R' S S') = cyclicShiftMirrorPPrimeNF R R' S S' := by
  rw [pPrimeMirror_eq_core, pPrimeCoreMirror_eq_nf]
  rfl

end BraidedMonoidalBicategory
end Cattrace

