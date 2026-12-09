import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4b10c

/-!
# Region 6f₄b₁₀: the normal form of `Λ_R`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand SU2, 2026-12-02; Stage 3 M-half (A), Region6f4b). `cyclicShiftLambdaRNF` is
`Λ_R` with the five hexagon boundaries of its slide block cancelled: `Ff`'s frame; the slide block in normal form up to the last associator
slide (`slideHexSMidNFHead S R S' R'`: the opening `O`, the Yang–Baxter `YBi(S;R,R')`, the far moves, the Yang–Baxter `YBi(S;S',R')` and the
frames between them); the boundary c7 | Y₄ in normal form (`cyclicShiftBnd7YNF`); the kill `syllepsisHexSStrandsWR R S' S R'` with its closing
unit (`cyclicShiftKillClose`); the counit `d3`, the unit `d4`, `blockStrandHexToHalfLeft`; `F₅`'s two frame counits.
`lambdaR_eq_nf : cyclicShiftLambdaR = cyclicShiftLambdaRNF` by `lambdaR_eq_flat`, `lambdaRFlat_mid_regroup` and `cyclicShiftTail7Y_eq_NF`.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The normal form of `Λ_R`: the five hexagon boundaries of its slide block cancelled. -/
def cyclicShiftLambdaRNF (R R' S S' : B) : cyclicShiftV3 R R' S S' ≅ cyclicShiftOpenWord₅ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftFPartFrame R R' S S') (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ blockBraidWordR R' R S' S ≫ blockBraidBack R' R S' S) ≪⊗≫
    (Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R') (whiskerRightIso (slideHexSMidNFHead S R S' R') ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ blockBraidWordR R' R S' S ≫ blockBraidBack R' R S' S)) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso ((Iso.refl _ ≪⊗≫
      whiskerRightIso (cyclicShiftBnd7YNF R R' S S') (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R' R S' ⊗ₘ 𝟙 S)) ≪⊗≫
      Iso.refl _ :
      (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R' R S' ⊗ₘ 𝟙 S) ≅
      ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R' R S' ⊗ₘ 𝟙 S))) ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ blockBraidWordR R' R S' S ≫ blockBraidBack R' R S' S)) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R') (whiskerRightIso (cyclicShiftKillClose R R' S S') (assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R' R S' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ blockBraidWordR R' R S' S ≫ blockBraidBack R' R S' S)) ≪⊗≫
    whiskerRightIso (assocCounit (R ⊗ S') S R') ((𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R' R S' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ blockBraidWordR R' R S' S ≫ blockBraidBack R' R S' S) ≪⊗≫
    whiskerRightIso (assocUnit R S' (S ⊗ R')) ((𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R' R S' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ blockBraidWordR R' R S' S ≫ blockBraidBack R' R S' S) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (blockStrandHexToHalfLeft R S' S R') ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R' R S' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ blockBraidWordR R' R S' S ≫ blockBraidBack R' R S' S)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S' R') S) (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R' R S' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ blockBraidWordR R' R S' S ≫ blockBraidBack R' R S' S)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso ((whiskerRightEquivCounit (assocUnit R' R S').symm S)) (assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ blockBraidWordR R' R S' S ≫ blockBraidBack R' R S' S)) ≪⊗≫
    Iso.refl _ :
      (assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R') ≫ ((((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ hexSTgt R S' R') ≫ (𝟙 S ⊗ₘ assoc R' R S')) ≫ braid S (R' ⊗ (R ⊗ S'))) ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ blockBraidWordR R' R S' S ≫ blockBraidBack R' R S' S)) ≅ cyclicShiftOpenWord₅ R R' S S')

/-- **The normal form of `Λ_R`.** -/
theorem lambdaR_eq_nf (R R' S S' : B) : cyclicShiftLambdaR R R' S S' = cyclicShiftLambdaRNF R R' S S' := by
  rw [lambdaR_eq_flat]
  unfold cyclicShiftLambdaRFlat cyclicShiftLambdaRNF
  rw [lambdaRFlat_mid_regroup, cyclicShiftTail7Y_eq_NF]

end BraidedMonoidalBicategory
end Cattrace
