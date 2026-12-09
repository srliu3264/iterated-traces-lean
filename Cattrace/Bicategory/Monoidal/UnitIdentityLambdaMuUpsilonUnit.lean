import Cattrace.Bicategory.Monoidal.UnitIdentityLambdaMuUpsilonBricks
import Cattrace.Bicategory.Monoidal.UnitIdentityLambdaMuUpsilon

/-!
# The unit identity `λ/μ/υ` at the strand `Z = I`, proved by hand (no coherence theorem)

Region 1 of the direct route of DAG node `lem_syllepsis_unit_left_weak` (G1 hand SU2, 2026-11-17; the maintainer's approval of
the (B4)-first order under a 2-hand-day stop budget): step 1 of DAG node `lem_unit_identity_lambda_mu_upsilon` — the ELEMENTARY
case `Z = I` of `unit_identity_lambda_mu_upsilon`, in which the left side is `θ₂ = unitorsAgreeStep₂` of `lem_unit_equivalences_agree`
and the claim `θ₂ = υ_I ⊗ U_I` is `υ_I`'s defining property read back. Proved on the standard axioms, with NO use of
`coherence_II_unique` (the landed theorem's proof for every `Z`). The statements are untouched: `unit_identity_lambda_mu_upsilon_unit`
below is the landed statement at `Z = unitObj B` term for term (`unit_identity_lambda_mu_upsilon_unit_is_instance`).

**Proof** (the node's step 1). (i) The section identity of the left cancellation along the adjoint equivalence `R_{I⊗I}`:
`R_{I⊗I} ◁ υ_I = θ₃ = R_{L_I}⁻¹ ; (θ₂ ▷ R_I) ; R_{R_I}` — LANDED as `runit_whiskerLeft_unitorsAgree` (G2 hand et, 2026-11-15,
`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenTensorEvaluator`, section UnitTail, over `[MonoidalBicategoryWeak B]`).
(ii) The pseudonaturality of `R` in the 2-cell `υ_I` (`runitNat_natural`) gives `(θ₂ ▷ R_I) ; R_{R_I} = ((υ_I ⊗ U_I) ▷ R_I) ; R_{R_I}`, and
cancelling `R_{R_I}`: `θ₂ ▷ R_I = (υ_I ⊗ U_I) ▷ R_I` — LANDED as `unitorsAgreeStep₂_whiskerRight_runit` (et, same module). (iii) Cancel
the right whiskering by the equivalence `R_I` (`Bicategory.rightCancel_whiskerRight`, `lem_whisker_cancel_equivalence_section`):
`θ₂ = υ_I ⊗ U_I` (`unitorsAgreeStep₂_hom_eq`, new). The theorem is this equation with `θ₂` unfolded. The two landed bricks are cited, not
restated (rule 5); their module is a ThreeBlockCells module — the lead may prefer them moved to a lower module by their owner (G2). ∎

Re-cut 2026-11-17 (G1 hand CR, `coord/changes/unit_identity_lambda_recut.md`): `unitorsAgreeStep₂_hom_eq` now lives in
`Cattrace.Bicategory.Monoidal.UnitIdentityLambdaMuUpsilonBricks` (moved verbatim; imported here), below the statement module, whose proof became
the direct one (`Cattrace.Bicategory.Monoidal.UnitIdentityLambdaMuUpsilonDirect`) and needs it. The two theorems below are byte-identical.

Conventions as in `Cattrace.Bicategory.Monoidal.UnitorsAgree`.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **The unit identity `λ/μ/υ` at `Z = I`, by hand** (DAG node `lem_unit_identity_lambda_mu_upsilon`, step 1): the landed statement
`unit_identity_lambda_mu_upsilon` at `Z = unitObj B`, proved on the standard axioms from `υ_I`'s definition
(`unitorsAgreeStep₂_hom_eq`), without `coherence_II_unique`. -/
theorem unit_identity_lambda_mu_upsilon_unit :
    (leftTwoUnitor (unitObj B) (unitObj B)).hom ≫
        assoc (unitObj B) (unitObj B) (unitObj B) ◁
          (Bicategory.rightCancelIso (e := lunit (unitObj B)) (e' := lunitInv (unitObj B))
            (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) (unitObj B))
            (lunitNat (lunit (unitObj B)))).inv ≫
        (middleTwoUnitor (unitObj B) (unitObj B)).inv =
      (tensorFun B).map₂ ((unitorsAgree ×ₘ 𝟙 (𝟙 (unitObj B)) :
        (lunit (unitObj B) ×ₘ 𝟙 (unitObj B)) ⟶ (runit (unitObj B) ×ₘ 𝟙 (unitObj B)))) := by
  have h : (unitorsAgreeStep₂ (B := B)).hom =
      (leftTwoUnitor (unitObj B) (unitObj B)).hom ≫
        assoc (unitObj B) (unitObj B) (unitObj B) ◁
          (Bicategory.rightCancelIso (e := lunit (unitObj B)) (e' := lunitInv (unitObj B))
            (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) (unitObj B))
            (lunitNat (lunit (unitObj B)))).inv ≫
        (middleTwoUnitor (unitObj B) (unitObj B)).inv := by
    simp [unitorsAgreeStep₂, unitorsAgreeStep₁]
  rw [← h]
  exact unitorsAgreeStep₂_hom_eq

/-- The statement above IS the landed theorem's instance at `Z = unitObj B` (term for term). -/
theorem unit_identity_lambda_mu_upsilon_unit_is_instance :
    (leftTwoUnitor (unitObj B) (unitObj B)).hom ≫
        assoc (unitObj B) (unitObj B) (unitObj B) ◁
          (Bicategory.rightCancelIso (e := lunit (unitObj B)) (e' := lunitInv (unitObj B))
            (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) (unitObj B))
            (lunitNat (lunit (unitObj B)))).inv ≫
        (middleTwoUnitor (unitObj B) (unitObj B)).inv =
      (tensorFun B).map₂ ((unitorsAgree ×ₘ 𝟙 (𝟙 (unitObj B)) :
        (lunit (unitObj B) ×ₘ 𝟙 (unitObj B)) ⟶ (runit (unitObj B) ×ₘ 𝟙 (unitObj B)))) :=
  unit_identity_lambda_mu_upsilon (unitObj B)

end Cattrace.MonoidalBicategory

