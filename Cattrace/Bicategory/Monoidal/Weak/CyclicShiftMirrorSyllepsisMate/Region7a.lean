import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6c
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6d
import Cattrace.Bicategory.Monoidal.Weak.SyllepsisCompatVmate

/-!
# Region 7a of the MIRROR mate identity: reduction to the two strand-level normal forms

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region7a` (landing 2643761, md5 5143236d) through the Region-6a–6d dictionary
(`lean/.sandbox/G1/direct_plans/BB/cs/DICTIONARY.md`; generator `gen_region7a_6e_mirror.py`). Letters `Qᵐ = R' ⊗ S`, `Zᵐ = S' ⊗ R`, `Wᵐ = R ⊗ R'`,
`Vᵐ = S ⊗ S'`. With the mirror Regions 4a/4b, 6a/6b/6c (the `Mᵐ` side) and 6d (the `Θᵐ` side) the mirror claim reduces to the equality of two
explicit strand-level 2-cells:

* `cyclicShiftMirrorMateStrand R R' S S' := (f'ᵐ ◁ Λᵐ_R²) ≪≫ a°⁻¹ ≪≫ (Λᵐ_L² ▷ g'ᵐ)` (= `Mᵐ₃`), with `Λᵐ_R² = cyclicShiftMirrorLambdaRStrand`,
  `Λᵐ_L² = cyclicShiftMirrorLambdaLStrand` (the mirror Region6c);
* `cyclicShiftMirrorThetaStrand R R' S S' := cyclicShiftMirrorThetaLStrand ≪≫ (cyclicShiftMirrorThetaRStrand).symm` (= `Θᵐ₃`, the mirror Region6d);
* `vmate_cyclicShiftMirrorBraid_eq_strand : vmate ν_{Qᵐ,Zᵐ} ν_{Wᵐ,Vᵐ}⁻¹ (cyclicShiftMirrorBraid R R' S S') = cyclicShiftMirrorMateStrand R R' S S'` — PROVED
  (`vmate_trans_symm`, `lambdaRMirror_eq`, `lambdaLMirror_eq`, `lambdaRMirror_eq_slide`, `lambdaLMirror_eq_slide`, `lambdaRMirror_eq_strand`,
  `lambdaLMirror_eq_strand`); the vmate is along `ν_{Qᵐ,Zᵐ} = syllepsis (R' ⊗ S) (S' ⊗ R)` and `ν_{Wᵐ,Vᵐ}⁻¹ = (syllepsis (R ⊗ R') (S ⊗ S')).symm`, the
  forms fixed by the mirror Regions 4a/4b;
* `cyclicShiftMirrorStrand_eq : cyclicShiftMirrorMateStrand R R' S S' = cyclicShiftMirrorThetaStrand R R' S S'` — the remaining content (γᵐ) — is proved in
  Region7bᵐ (the mirror node's regions 6e/6f: both middles between the fully opened words are `Reduceᵐ₀ ≪≫ (Reduceᵐ₅)⁻¹`, Region6f6ᵐ and
  Region6fT22ᵐ);
* the mirror node's claim `cyclicShiftMirrorBraid_syllepsis_compat` (its statement module) is NOT restated here (dup_cross RAW): once
  `cyclicShiftMirrorStrand_eq` is proved, the statement module is re-landed proofs-only with the mirror of CS's one-liner
  (`vmate_cyclicShiftMirrorBraid_eq_strand`, `cyclicShiftMirrorStrand_eq`, `cyclicShiftMirrorBraid_eq_strand`), importing this module and the mirror Region6d.

A transcription of CS's text through the dictionary (names and letters only; `vmate_trans_symm` is generic and cited as is). No F-brick cell and
no `pentVar₂` question arises here.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `Mᵐ₃ = (f'ᵐ ◁ Λᵐ_R²) ≪≫ a°⁻¹ ≪≫ (Λᵐ_L² ▷ g'ᵐ)` — the mirror of `cyclicShiftMateStrand`. -/
def cyclicShiftMirrorMateStrand (R R' S S' : B) :
    braid (R' ⊗ S) (S' ⊗ R) ≫ cyclicShiftMirror S S' R R' ≅ cyclicShiftMirror R R' S S' ≫ braid (S ⊗ S') (R ⊗ R') :=
  whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R)) (cyclicShiftMirrorLambdaRStrand R R' S S') ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (cyclicShiftMirrorLambdaLStrand R R' S S') (braid (S ⊗ S') (R ⊗ R'))

/-- `Θᵐ₃ = Θᵐ_L'³ ≪≫ (Θᵐ_R'³)⁻¹` — the mirror of `cyclicShiftThetaStrand`. -/
def cyclicShiftMirrorThetaStrand (R R' S S' : B) :
    braid (R' ⊗ S) (S' ⊗ R) ≫ cyclicShiftMirror S S' R R' ≅ cyclicShiftMirror R R' S S' ≫ braid (S ⊗ S') (R ⊗ R') :=
  cyclicShiftMirrorThetaLStrand R R' S S' ≪≫ (cyclicShiftMirrorThetaRStrand R R' S S').symm

/-- The mate of `Θᵐ_{R,S}` is `Mᵐ₃`: the mirror Regions 4a/4b (the half-mates), 6a/6b (the two triangle-slides), 6c (the strand level) —
CS's `vmate_cyclicShiftBraid_eq_strand` through the dictionary (`vmate_trans_symm` is generic). -/
theorem vmate_cyclicShiftMirrorBraid_eq_strand (R R' S S' : B) :
    vmate (syllepsis (R' ⊗ S) (S' ⊗ R)) (syllepsis (R ⊗ R') (S ⊗ S')).symm (cyclicShiftMirrorBraid R R' S S') =
      cyclicShiftMirrorMateStrand R R' S S' := by
  unfold cyclicShiftMirrorBraid cyclicShiftMirrorMateStrand
  rw [vmate_trans_symm, lambdaRMirror_eq, lambdaLMirror_eq, lambdaRMirror_eq_slide, lambdaLMirror_eq_slide, lambdaRMirror_eq_strand, lambdaLMirror_eq_strand]

end BraidedMonoidalBicategory
end Cattrace
