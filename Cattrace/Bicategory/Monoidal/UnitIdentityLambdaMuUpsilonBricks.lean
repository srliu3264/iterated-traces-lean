import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.UnitorsAgreeStep2Lean
import Cattrace.Bicategory.EquivalenceCancelSection

/-!
# The brick `θ₂ = υ_I ⊗ U_I` of the unit identity `λ/μ/υ`, below the statement module

The one lemma of `Cattrace.Bicategory.Monoidal.UnitIdentityLambdaMuUpsilonUnit` (G1 hand SU2, 2026-11-17, landed as f16cf927) that the DIRECT
proof of `unit_identity_lambda_mu_upsilon` needs: `unitorsAgreeStep₂_hom_eq`, `θ₂ = υ_I ⊗ U_I`, the case `Z = I` of the identity (DAG node
`lem_unit_identity_lambda_mu_upsilon`, step 1). It is MOVED here VERBATIM (docstring, statement, proof byte-identical to the landed text) for the
import order: the statement module `Cattrace.Bicategory.Monoidal.UnitIdentityLambdaMuUpsilon` now imports the region lemmas of the direct proof
(`Cattrace.Bicategory.Monoidal.UnitIdentityLambdaMuUpsilonDirect`, G1 hand CR, 2026-11-17), which need this lemma, while the module it came from
imports the statement module (for `unit_identity_lambda_mu_upsilon_unit_is_instance`) — dag/README.md layout rule 1 (what a statement module's
proof needs lives below it). Re-cut record: `coord/changes/unit_identity_lambda_recut.md`. Nothing is restated: it is G3's parent-clean
`unitorsAgreeStep₂_hom_eq_tensorRightHom` (`BraidingUnitAgreeWeak.UnitorsAgreeStep2Lean`, 2026-11-18), whose right-hand side
`tensorRightHom₁₁ unitorsAgree I` is this one through the `abbrev` `tensorRightHom₁₁`; the module no longer imports
`Weak.ThreeBlockCells.EvalGenTensorEvaluator` (whose cone reaches `SlotGenericCells`), so the chains of T1 and T2 stay below the parent module.

Conventions as in `Cattrace.Bicategory.Monoidal.UnitorsAgree`.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **`θ₂ = υ_I ⊗ U_I`** (DAG node `lem_unit_identity_lambda_mu_upsilon`, step 1, the case `Z = I`): G3's parent-clean
`unitorsAgreeStep₂_hom_eq_tensorRightHom` (`θ₂ = tensorRightHom₁₁ υ_I I`, `BraidingUnitAgreeWeak.UnitorsAgreeStep2Lean`), read through the
`abbrev` `tensorRightHom₁₁` (originally from the landed `unitorsAgreeStep₂_whiskerRight_runit` of G2 hand et with the right whiskering by `R_I`
cancelled). -/
theorem unitorsAgreeStep₂_hom_eq :
    (unitorsAgreeStep₂ (B := B)).hom =
      (tensorFun B).map₂ ((unitorsAgree ×ₘ 𝟙 (𝟙 (unitObj B)) :
        (lunit (unitObj B) ×ₘ 𝟙 (unitObj B)) ⟶ (runit (unitObj B) ×ₘ 𝟙 (unitObj B)))) := by
  exact unitorsAgreeStep₂_hom_eq_tensorRightHom

end Cattrace.MonoidalBicategory
