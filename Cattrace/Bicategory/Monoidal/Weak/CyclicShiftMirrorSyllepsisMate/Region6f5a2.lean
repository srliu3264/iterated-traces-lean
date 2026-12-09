import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4a

/-!
# Region 6f5a2 of the MIRROR mate identity: the P′ᵐ-side of `Mᵐ₁₆` on its own letters — `cyclicShiftMirrorPPrimeCore`, `pPrimeMirror_eq_core`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02): the mirror of RB2's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5a2` (md5 714f21ff; Stage 3 HEAD block, Region6f5a `pPrime_eq_nf`: the normal form of the P′ᵐ-side of `Mᵐ₁₆`). `cyclicShiftMirrorPPrimeCore R R' S S'` (the four cells `cyclicShiftMirrorPBFrame`, `cyclicShiftMirrorRCoreSuffixA`, `cyclicShiftMirrorPPartLeft`,
`cyclicShiftMirrorGBFrame` on the P′ᵐ-letters alone) and `pPrimeMirror_eq_core`: the first factor of `middleMMirror₁₆_split` (mirror Region6f4a) is the core
whiskered by the letters of the f'ᵐ-block and `a•_{S'⊗R,R',S}` (coherence; the four cells are atoms).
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

/-- The letterwise mirror of `cyclicShiftPPrimeCore` (lower module Region6f5a2). -/
def cyclicShiftMirrorPPrimeCore (R R' S S' : B) :
    strandBlockWord S' R R' S ≫ assocInv R R' (S ⊗ S') ≅
      braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≫ blockBraidFront S S' R R' ≫ blockBraidWordL S S' R R' ≫ blockBraidBack S S' R R' :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (cyclicShiftMirrorPBFrame R R' S S') (assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((hexRTgt S' R R' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (cyclicShiftMirrorRCoreSuffixA R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorPPartLeft R R' S S') (((assocInv S R R' ⊗ₘ 𝟙 S') ≫ (((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S')) ≫ (assocInv R R' S ⊗ₘ 𝟙 S')) ≫ assoc (R ⊗ R') S S') ≪⊗≫
    whiskerLeftIso (braid ((S' ⊗ R) ⊗ R') S) (cyclicShiftMirrorGBFrame R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `pPrime_eq_core` (lower module Region6f5a2). -/
theorem pPrimeMirror_eq_core (R R' S S' : B) :
    (Iso.refl _ ≪⊗≫ cyclicShiftMirrorStage3F₀ R R' S S' ≪⊗≫
      cyclicShiftMirrorStage3Y₁ R R' S S' ≪⊗≫ cyclicShiftMirrorStage3Y₂ R R' S S' ≪⊗≫
      cyclicShiftMirrorStage3GBF R R' S S' : cyclicShiftMirrorOpenWord₀ R R' S S' ≅
      cyclicShiftMirrorV3 R R' S S') = Iso.refl _ ≪⊗≫
      whiskerLeftIso ((blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S) (cyclicShiftMirrorPPrimeCore R R' S S') ≪⊗≫
      Iso.refl _ := by
  unfold cyclicShiftMirrorStage3F₀ cyclicShiftMirrorStage3Y₁ cyclicShiftMirrorStage3Y₂ cyclicShiftMirrorStage3GBF cyclicShiftMirrorPPrimeCore
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace

