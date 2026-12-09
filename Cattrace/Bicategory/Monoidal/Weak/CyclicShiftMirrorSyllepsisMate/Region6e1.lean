import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region7a
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region5r

/-!
# Region 6e₁ of the MIRROR mate identity: `Mᵐ₃ = Mᵐ₄` — `P'ᵐ`'s opening in node G's frame

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e1` (landing 2723362, md5 bbb4f5ce) through the dictionary
(`lean/.sandbox/G1/direct_plans/BB/cs/DICTIONARY.md`; generator `gen_region7a_6e_mirror.py`). The first local move of the mirror chain
`Mᵐ₃ = … = Θᵐ₃`: in `Λᵐ_R² = Headᵐ_R ≪⊗≫ KitRᵐ² ≪⊗≫ Tailᵐ¹` (the mirror Region6c) the cells R0ᵐ–R3ᵐ of the mirror node (`cyclicShiftMirrorBraidRHead`)
open `P'ᵐ`'s block braiding; by the mirror Region5r (`cyclicShiftMirrorBraidRHead_eq_framedLast`, L2ᵐ) they are `cyclicShiftMirrorFramedLast S S' R R'`
followed by node G's first-stage opening `strandBlockNestedFirst S' R R' S` (the hexagon `R_{S',Wᵐ,S}`) in G's frame and the unit `η⁻¹_{R,R',Vᵐ}`
(`(assocUnit R R' (S ⊗ S')).symm`).

* `cyclicShiftMirrorLambdaRStrand₁ : P'ᵐ ≅ Midᵐ ⊙ g'ᵐ` (= `Λᵐ_R²₁`): `Λᵐ_R²` with `Headᵐ_R` replaced by that composite;
  `lambdaRMirror_strand_eq₁ : cyclicShiftMirrorLambdaRStrand = cyclicShiftMirrorLambdaRStrand₁` (one `rw`).
* `cyclicShiftMirrorMateStrand₁ : f'ᵐ ⊙ P'ᵐ ≅ Pᵐ ⊙ g'ᵐ` (= `Mᵐ₄`): `Mᵐ₃` with `Λᵐ_R²` replaced by `Λᵐ_R²₁`;
  `mateStrandMirror_eq₁ : cyclicShiftMirrorMateStrand = cyclicShiftMirrorMateStrand₁`.

Dictionary of this module (on top of the Region-6a–6c atoms): G′'s framed strand-past-block words at `(S, R', R, S')` ↦ G's at `(S', R, R', S)`
(`blockStrandFramed S R' R S' ↦ strandBlockFramed S' R R' S`, `blockStrandNestedFirst S R' R S' ↦ strandBlockNestedFirst S' R R' S`),
`a_{V,R',R} = assoc (S' ⊗ S) R' R ↦ a•_{R,R',Vᵐ} = assocInv R R' (S ⊗ S')`, the counit `assocCounit (S' ⊗ S) R' R ↦ (assocUnit R R' (S ⊗ S')).symm`;
otherwise a transcription (every tactic line unchanged).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `Λᵐ_R²₁`: `Λᵐ_R²` with the node's R0ᵐ–R3ᵐ written as `cyclicShiftMirrorFramedLast S S' R R'` ≪≫ G's `strandBlockNestedFirst S' R R' S` (framed) ≪⊗≫
`η⁻¹_{R,R',Vᵐ}` — the mirror of `cyclicShiftLambdaRStrand₁` (G′'s `blockStrandNestedFirst S R' R S'` ↦ G's `strandBlockNestedFirst S' R R' S`, the counit
`ε_{V,R',R}` ↦ the unit `(assocUnit R R' (S ⊗ S')).symm`, as in the mirror Region5r). -/
def cyclicShiftMirrorLambdaRStrand₁ (R R' S S' : B) :
    cyclicShiftMirror S S' R R' ≅ cyclicShiftMirrorMid R R' S S' ≫ braid (S ⊗ S') (R ⊗ R') :=
  (cyclicShiftMirrorFramedLast S S' R R' ≪≫
      whiskerLeftIso (assocInv (S' ⊗ R) R' S)
        (whiskerRightIso (strandBlockNestedFirst S' R R' S) (assocInv R R' (S ⊗ S'))) ≪⊗≫
      whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S))
        (assocUnit R R' (S ⊗ S')).symm ≪⊗≫
      Iso.refl (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S))) ≪⊗≫
    cyclicShiftMirrorKitRStrand R R' S S' ≪⊗≫ cyclicShiftMirrorBraidRTailSlide R R' S S'

/-- `Λᵐ_R² = Λᵐ_R²₁` (one `rw` with the mirror Region5r's `cyclicShiftMirrorBraidRHead_eq_framedLast`). -/
theorem lambdaRMirror_strand_eq₁ (R R' S S' : B) :
    cyclicShiftMirrorLambdaRStrand R R' S S' = cyclicShiftMirrorLambdaRStrand₁ R R' S S' := by
  unfold cyclicShiftMirrorLambdaRStrand cyclicShiftMirrorLambdaRStrand₁
  rw [cyclicShiftMirrorBraidRHead_eq_framedLast]

/-- `Mᵐ₄`: `Mᵐ₃` with `Λᵐ_R²` replaced by `Λᵐ_R²₁`. -/
def cyclicShiftMirrorMateStrand₁ (R R' S S' : B) :
    braid (R' ⊗ S) (S' ⊗ R) ≫ cyclicShiftMirror S S' R R' ≅ cyclicShiftMirror R R' S S' ≫ braid (S ⊗ S') (R ⊗ R') :=
  whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R)) (cyclicShiftMirrorLambdaRStrand₁ R R' S S') ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (cyclicShiftMirrorLambdaLStrand R R' S S') (braid (S ⊗ S') (R ⊗ R'))

/-- `Mᵐ₃ = Mᵐ₄`. -/
theorem mateStrandMirror_eq₁ (R R' S S' : B) :
    cyclicShiftMirrorMateStrand R R' S S' = cyclicShiftMirrorMateStrand₁ R R' S S' := by
  unfold cyclicShiftMirrorMateStrand cyclicShiftMirrorMateStrand₁
  rw [lambdaRMirror_strand_eq₁]

end BraidedMonoidalBicategory
end Cattrace
