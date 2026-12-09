import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region7a
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region5r

/-!
# Region 6e₁ of the lower mate identity: `M₃ = M₄` — `P'`'s opening in node G′'s frame

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-11-18; DESIGN57.md §7.4.3, step 6e₁). The first local move of the
chain `M₃ = … = Θ₃`: in `Λ_R² = Head_R ≪⊗≫ KitR² ≪⊗≫ Tail¹` (Region6c) the cells R0–R3 of the node (`cyclicShiftBraidRHead`) open `P'`'s block
braiding to `(S ⊗ b_{W,S'}) ⊙ a•_{S,S',W} ⊙ (b_{S,S'} ⊗ W)`; by CR's Region5r (`cyclicShiftBraidRHead_eq_framedLast`) they are `cyclicShiftFramedLast
S S' R R'` followed by G′'s first-stage opening `blockStrandNestedFirst S R' R S'` (the hexagon `S_{S,W,S'}`) in G′'s frame and the counit `ε_{V,R',R}`.

* `cyclicShiftLambdaRStrand₁ : P' ≅ Mid ⊙ g'` (= `Λ_R²₁`): `Λ_R²` with `Head_R` replaced by that composite;
  `lambdaR_strand_eq₁ : cyclicShiftLambdaRStrand = cyclicShiftLambdaRStrand₁` (one `rw`).
* `cyclicShiftMateStrand₁ : f' ⊙ P' ≅ P ⊙ g'` (= `M₄`): `M₃` with `Λ_R²` replaced by `Λ_R²₁`; `mateStrand_eq₁ : cyclicShiftMateStrand = cyclicShiftMateStrand₁`.

Mirror dictionary for BB: atom map as in 6a–6c; `cyclicShiftBraidRHead_eq_framedLast ↦` its mirror in BB's Region5r mirror (`strandBlockNestedFirst`,
`cyclicShiftMirrorFramedLast`); otherwise a transcription.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `Λ_R²₁`: `Λ_R²` with the node's R0–R3 written as `cyclicShiftFramedLast S S' R R'` ≪≫ G′'s `blockStrandNestedFirst S R' R S'` (framed) ≪⊗≫ `ε_{V,R',R}`. -/
def cyclicShiftLambdaRStrand₁ (R R' S S' : B) :
    cyclicShift S S' R R' ≅ cyclicShiftMid R R' S S' ≫ braid (R' ⊗ R) (S' ⊗ S) :=
  (cyclicShiftFramedLast S S' R R' ≪≫
      whiskerLeftIso (assoc S R' (R ⊗ S'))
        (whiskerRightIso (blockStrandNestedFirst S R' R S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
      whiskerLeftIso (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫
          assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)))
        (assocCounit (S' ⊗ S) R' R) ≪⊗≫
      Iso.refl (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)))) ≪⊗≫
    cyclicShiftKitRStrand R R' S S' ≪⊗≫ cyclicShiftBraidRTailSlide R R' S S'

theorem lambdaR_strand_eq₁ (R R' S S' : B) :
    cyclicShiftLambdaRStrand R R' S S' = cyclicShiftLambdaRStrand₁ R R' S S' := by
  unfold cyclicShiftLambdaRStrand cyclicShiftLambdaRStrand₁
  rw [cyclicShiftBraidRHead_eq_framedLast]

/-- `M₄`: `M₃` with `Λ_R²` replaced by `Λ_R²₁`. -/
def cyclicShiftMateStrand₁ (R R' S S' : B) :
    braid (R ⊗ S') (S ⊗ R') ≫ cyclicShift S S' R R' ≅ cyclicShift R R' S S' ≫ braid (R' ⊗ R) (S' ⊗ S) :=
  whiskerLeftIso (braid (R ⊗ S') (S ⊗ R')) (cyclicShiftLambdaRStrand₁ R R' S S') ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (cyclicShiftLambdaLStrand R R' S S') (braid (R' ⊗ R) (S' ⊗ S))

theorem mateStrand_eq₁ (R R' S S' : B) :
    cyclicShiftMateStrand R R' S S' = cyclicShiftMateStrand₁ R R' S S' := by
  unfold cyclicShiftMateStrand cyclicShiftMateStrand₁
  rw [lambdaR_strand_eq₁]

end BraidedMonoidalBicategory
end Cattrace
