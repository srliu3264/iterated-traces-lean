import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Bridge

/-!
# T2 at `Z = I`, parent-clean: `θ₂ = υ_I ⊗ U_I`

G3 hand BU, 2026-11-18 (the lead's item of 00:59Z; PLAN.md §13.2 cut (a)). The content of G1's `unitorsAgreeStep₂_hom_eq`
(`UnitIdentityLambdaMuUpsilonBricks`; from G2 hand et's `unitorsAgreeStep₂_whiskerRight_runit`) — the fact `UnitResidualZeros` uses
(`unit_loop_T2`, hence `chiHat'_eq_refl`) — re-proved from parent-CLEAN modules only, so that the assembly of the parent
`Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak` can import `UnitResidualZeros` without an import cycle (`Bricks` reaches the parent
through `EvalGenTensorEvaluator → … → SlotGenericCells → UnitEndomorphismSymmetric → UnitEndomorphismComparison`). Import closure of this
module: that of `Bridge` (33 modules; `UnitorsAgree`, `SyllepsisUnitLeftWeak`, `EquivalenceCancelSection`, …), none of them the parent.

The elementary proof (PLAN C2, "T2 at `Z = I` is elementary"): `θ₃ := R_{L_I}⁻¹ ; (θ₂ ▷ R_I) ; R_{R_I}` by definition (`unitorsAgreeStep₃`), and
`R_{I⊗I} ◁ υ = θ₃` (the left cancellation defining `υ`, `whiskerLeft_leftCancel`); the pseudonaturality of `R` in the 2-cell `υ`
(`runitNat_natural₂ υ : ((υ ⊗ U) ▷ R_I) ; R_{R_I} = R_{L_I} ; (R_{I⊗I} ◁ υ)`) then gives `(θ₂ ▷ R_I) ; R_{R_I} = ((υ ⊗ U) ▷ R_I) ; R_{R_I}`; cancel the
isomorphism `R_{R_I}`, then cancel the right whiskering by the adjoint equivalence `R_I` (`rightCancel_whiskerRight`).

Statements (not text-identical to the twins, rule 5; cite `unitorsAgreeStep₂_hom_eq` as the twin): `runit_whiskerLeft_unitorsAgree_hom`
(`R_{I⊗I} ◁ υ = θ₃.hom`), `unitorsAgreeStep₂_whiskerRight_runit_eq` (`θ₂.hom ▷ R_I = tensorRightHom₁₁ υ I ▷ R_I`),
`unitorsAgreeStep₂_hom_eq_tensorRightHom` (`θ₂.hom = tensorRightHom₁₁ υ I`), `map₂_unitorsAgree_eq_unitorsAgreeStep₂_hom` (the hom form with the
sides swapped, for `rw`), and the iso form `unitorsAgreeStep₂_eq_map₂Iso`.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

local notation "I" => unitObj B

/-- `R_{I⊗I} ◁ υ_I = θ₃` (the defining property of `υ_I = leftCancelIso … θ₃`; the `hom` twin of `Bridge.runit_whiskerLeft_unitorsAgreeInv`, and of
`runit_whiskerLeft_unitorsAgree` in `Weak.ThreeBlockCells.EvalGenTensorEvaluator`, which is not parent-clean — stated here with `unitorsAgree`). -/
theorem runit_whiskerLeft_unitorsAgree_hom :
    runit (I ⊗ I) ◁ unitorsAgree = (unitorsAgreeStep₃ (B := B)).hom :=
  ((runitEquiv B).app (I ⊗ I)).whiskerLeft_leftCancel (unitorsAgreeStep₃ (B := B)).hom

/-- `θ₂ ▷ R_I = (υ_I ⊗ U_I) ▷ R_I`: from the definition of `θ₃`, `R_{I⊗I} ◁ υ = θ₃` and `runitNat_natural₂ υ`, cancelling the isomorphism `R_{R_I}`. -/
theorem unitorsAgreeStep₂_whiskerRight_runit_eq :
    (unitorsAgreeStep₂ (B := B)).hom ▷ runit I = tensorRightHom₁₁ unitorsAgree I ▷ runit I := by
  have h3 : (runitNat (lunit I)).hom ≫ runit (I ⊗ I) ◁ unitorsAgree =
      (unitorsAgreeStep₂ (B := B)).hom ▷ runit I ≫ (runitNat (runit I)).hom := by
    rw [runit_whiskerLeft_unitorsAgree_hom]
    simp [unitorsAgreeStep₃]
  have hn := runitNat_natural₂ (B := B) (unitorsAgree (B := B))
  rw [← cancel_mono (runitNat (runit I)).hom, ← h3, hn]

/-- **T2 at `Z = I`: `θ₂ = υ_I ⊗ U_I`** as 2-cells (the twin of G1's `unitorsAgreeStep₂_hom_eq`, parent-clean). -/
theorem unitorsAgreeStep₂_hom_eq_tensorRightHom :
    (unitorsAgreeStep₂ (B := B)).hom = tensorRightHom₁₁ unitorsAgree I := by
  have h := congrArg (fun t => Bicategory.rightCancel (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) I) t)
    (unitorsAgreeStep₂_whiskerRight_runit_eq (B := B))
  exact (Bicategory.rightCancel_whiskerRight _ _).symm.trans (h.trans (Bicategory.rightCancel_whiskerRight _ _))

/-- The hom form with the sides swapped (for `rw`): `(tensorFun B).map₂ (υ ×ₘ 𝟙) = θ₂.hom`. -/
theorem map₂_unitorsAgree_eq_unitorsAgreeStep₂_hom :
    (tensorFun B).map₂ (unitorsAgree ×ₘ 𝟙 (𝟙 (unitObj B))) = (unitorsAgreeStep₂ (B := B)).hom :=
  (unitorsAgreeStep₂_hom_eq_tensorRightHom (B := B)).symm

/-- **T2 at `Z = I`, iso form: `θ₂ = ⊗(υ_I, 𝟙)`.** -/
theorem unitorsAgreeStep₂_eq_map₂Iso :
    unitorsAgreeStep₂ (B := B) = (tensorFun B).map₂Iso (Iso.prod unitorsAgreeIso (Iso.refl (𝟙 I))) := by
  ext
  rw [unitorsAgreeStep₂_hom_eq_tensorRightHom]
  rfl

end Cattrace.MonoidalBicategory
