import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4b10c

/-!
# Region 6f₄b₁₀ of the MIRROR mate identity: the normal form of `Λ_Rᵐ`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02): the mirror of SU2's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4b10` (md5 91bb7d6e; Stage 3 M-half (A), normal form of `Λ_Rᵐ`). `cyclicShiftMirrorLambdaRNF` and `lambdaRMirror_eq_nf : cyclicShiftMirrorLambdaR = cyclicShiftMirrorLambdaRNF`.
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

/-- The letterwise mirror of `cyclicShiftLambdaRNF` (lower module Region6f4b10). -/
def cyclicShiftMirrorLambdaRNF (R R' S S' : B) :
    cyclicShiftMirrorV3 R R' S S' ≅ cyclicShiftMirrorOpenWord₅ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (cyclicShiftMirrorFPartFrame R R' S S') (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≫ blockBraidFront S S' R R' ≫ blockBraidWordL S S' R R' ≫ blockBraidBack S S' R R') ≪⊗≫
    (Iso.refl _ ≪⊗≫ whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ assocInv R' (S' ⊗ R) S) (whiskerRightIso (slideRHexRMidNFHead S R S' R') ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≫ blockBraidFront S S' R R' ≫ blockBraidWordL S S' R R' ≫ blockBraidBack S S' R R')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso ((Iso.refl _ ≪⊗≫ whiskerRightIso (cyclicShiftMirrorBnd7YNF R R' S S') ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ (𝟙 S ⊗ₘ assocInv S' R R')) ≪⊗≫ Iso.refl _ : (𝟙 R' ⊗ₘ assocInv S' R S) ≫ assocInv R' (S' ⊗ R) S ≫ assoc R' (S' ⊗ R) S ≫ (𝟙 R' ⊗ₘ assoc S' R S) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid R S)) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ (𝟙 R' ⊗ₘ (braid S' S ⊗ₘ 𝟙 R)) ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≅ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid R S)) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ (𝟙 R' ⊗ₘ (braid S' S ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ assocInv R' S (S' ⊗ R) ≫ (braid R' S ⊗ₘ 𝟙 (S' ⊗ R)) ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ (𝟙 S ⊗ₘ assocInv S' R R'))) ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≫ blockBraidFront S S' R R' ≫ blockBraidWordL S S' R R' ≫ blockBraidBack S S' R R')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerRightIso (cyclicShiftMirrorKillClose R R' S S') (assocInv R' S (S' ⊗ R) ≫ (braid R' S ⊗ₘ 𝟙 (S' ⊗ R)) ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≫ blockBraidFront S S' R R' ≫ blockBraidWordL S S' R R' ≫ blockBraidBack S S' R R')) ≪⊗≫
    whiskerRightIso ((assocUnit R' S (S' ⊗ R)).symm) ((braid R' S ⊗ₘ 𝟙 (S' ⊗ R)) ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≫ blockBraidFront S S' R R' ≫ blockBraidWordL S S' R R' ≫ blockBraidBack S S' R R') ≪⊗≫
    whiskerRightIso ((assocCounit (R' ⊗ S) S' R).symm) ((braid R' S ⊗ₘ 𝟙 (S' ⊗ R)) ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≫ blockBraidFront S S' R R' ≫ blockBraidWordL S S' R R' ≫ blockBraidBack S S' R R') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (strandBlockHexToHalfLeft R' S S' R) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≫ blockBraidFront S S' R R' ≫ blockBraidWordL S S' R R' ≫ blockBraidBack S S' R R')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R) (whiskerRightIso (whiskerLeftEquivCounit S ((assocUnit R' S' R).symm)) ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≫ blockBraidFront S S' R R' ≫ blockBraidWordL S S' R R' ≫ blockBraidBack S S' R R')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) (whiskerRightIso ((whiskerLeftEquivCounit S (assocCounit S' R R'))) (assocInv S S' (R ⊗ R') ≫ blockBraidFront S S' R R' ≫ blockBraidWordL S S' R R' ≫ blockBraidBack S S' R R')) ≪⊗≫
    Iso.refl _ : (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ assocInv R' (S' ⊗ R) S) ≫ ((((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ (hexRTgt R' S' R ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S)) ≫ braid ((S' ⊗ R) ⊗ R') S) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≫ blockBraidFront S S' R R' ≫ blockBraidWordL S S' R R' ≫ blockBraidBack S S' R R')) ≅
    cyclicShiftMirrorOpenWord₅ R R' S S')

/-- The letterwise mirror of `lambdaR_eq_nf` (lower module Region6f4b10). -/
theorem lambdaRMirror_eq_nf (R R' S S' : B) :
    cyclicShiftMirrorLambdaR R R' S S' = cyclicShiftMirrorLambdaRNF R R' S S' := by
  rw [lambdaRMirror_eq_flat]
  unfold cyclicShiftMirrorLambdaRFlat cyclicShiftMirrorLambdaRNF
  rw [lambdaRFlatMirror_mid_regroup, cyclicShiftMirrorTail7Y_eq_NF]

end BraidedMonoidalBicategory
end Cattrace

