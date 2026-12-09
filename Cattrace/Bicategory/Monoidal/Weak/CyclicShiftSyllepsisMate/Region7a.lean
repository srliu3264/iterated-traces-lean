import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6c
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6d
import Cattrace.Bicategory.Monoidal.Weak.SyllepsisCompatVmate

/-!
# Region 7a of the lower mate identity: reduction to the two strand-level normal forms

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-11-18; DESIGN57.md §7.4). With Regions 4a/4b, 6a/6b/6c (M side) and
CR's Region6d (Θ side) the claim `cyclicShiftBraid_swap_eq_vmate` reduces to the equality of two explicit strand-level 2-cells:

* `cyclicShiftMateStrand R R' S S' := (f' ◁ Λ_R²) ≪≫ a°⁻¹ ≪≫ (Λ_L² ▷ g')` (= `M₃`), with `Λ_R² = cyclicShiftLambdaRStrand`, `Λ_L² = cyclicShiftLambdaLStrand`;
* `cyclicShiftThetaStrand R R' S S' := cyclicShiftThetaLStrand ≪≫ (cyclicShiftThetaRStrand).symm` (= `Θ₃`);
* `vmate_cyclicShiftBraid_eq_strand : vmate ν_{Z,Q} ν_{V,W}⁻¹ (cyclicShiftBraid R R' S S') = cyclicShiftMateStrand R R' S S'` — PROVED
  (`vmate_trans_symm`, `lambdaR_eq`, `lambdaL_eq`, `lambdaR_eq_slide`, `lambdaL_eq_slide`, `lambdaR_eq_strand`, `lambdaL_eq_strand`);
* `cyclicShiftStrand_eq : cyclicShiftMateStrand R R' S S' = cyclicShiftThetaStrand R R' S S'` — the remaining content (γ) — is proved in
  Region7b (the node's regions 6e/6f: both middles between the fully opened words are `Reduce₀ ≪≫ Reduce₅⁻¹`, Region6f₆ and Region6fT22);
* The node's claim `cyclicShiftBraid_swap_eq_vmate` (its statement module) is NOT restated here (dup_cross RAW): once `cyclicShiftStrand_eq` is
  proved, the statement module is re-landed proofs-only with `rw [vmate_cyclicShiftBraid_eq_strand, cyclicShiftStrand_eq, cyclicShiftBraid_eq_strand]; rfl`
  (importing this module and Region6d).

Mirror dictionary for BB: atom map as in 6a–6d; `vmate_trans_symm` is generic; the mirror of this module is the same four declarations over the
mirror's Λ/Θ strand forms.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `M₃ = (f' ◁ Λ_R²) ≪≫ a°⁻¹ ≪≫ (Λ_L² ▷ g')`. -/
def cyclicShiftMateStrand (R R' S S' : B) :
    braid (R ⊗ S') (S ⊗ R') ≫ cyclicShift S S' R R' ≅ cyclicShift R R' S S' ≫ braid (R' ⊗ R) (S' ⊗ S) :=
  whiskerLeftIso (braid (R ⊗ S') (S ⊗ R')) (cyclicShiftLambdaRStrand R R' S S') ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (cyclicShiftLambdaLStrand R R' S S') (braid (R' ⊗ R) (S' ⊗ S))

/-- `Θ₃ = Θ_L'³ ≪≫ (Θ_R'³)⁻¹`. -/
def cyclicShiftThetaStrand (R R' S S' : B) :
    braid (R ⊗ S') (S ⊗ R') ≫ cyclicShift S S' R R' ≅ cyclicShift R R' S S' ≫ braid (R' ⊗ R) (S' ⊗ S) :=
  cyclicShiftThetaLStrand R R' S S' ≪≫ (cyclicShiftThetaRStrand R R' S S').symm

/-- The mate of `Θ_{R,S}` is `M₃`: Regions 4a/4b (the half-mates), 6a/6b (the two triangle-slides), 6c (the strand level). -/
theorem vmate_cyclicShiftBraid_eq_strand (R R' S S' : B) :
    vmate (syllepsis (R ⊗ S') (S ⊗ R')) (syllepsis (S' ⊗ S) (R' ⊗ R)).symm (cyclicShiftBraid R R' S S') =
      cyclicShiftMateStrand R R' S S' := by
  unfold cyclicShiftBraid cyclicShiftMateStrand
  rw [vmate_trans_symm, lambdaR_eq, lambdaL_eq, lambdaR_eq_slide, lambdaL_eq_slide, lambdaR_eq_strand, lambdaL_eq_strand]

end BraidedMonoidalBicategory
end Cattrace
