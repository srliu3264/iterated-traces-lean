import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.BraidUnitWordTrivializationMirror
import Cattrace.Bicategory.Monoidal.UnitIdentityRhoMuUpsilonWeak
import Cattrace.Bicategory.EquivalenceCancelSection
import Cattrace.Bicategory.VerticalMate

/-!
# The mirror of T2 at `I`: `θ₂° = U_I ⊗ υ_I⁻¹`

G3 hand PX, 2026-12-02, for Prefix°, Suffix° of the upper swaps residue (Σ°) (instances of DAG node `lem_three_block_cyclic_shift_compat_weak`).
The lower side uses T2 at `I`, `θ₂ = υ_I ⊗ U_I` (`unitorsAgreeStep₂_eq_map₂Iso`, `BraidingUnitAgreeWeak/UnitorsAgreeStep2Lean`), where
`θ₂ = unitorsAgreeStep₂ : L_I ⊗ U ≅ R_I ⊗ U` is `λ_{I,I} ; a ◁ θ₁⁻¹ ; μ_{I,I}⁻¹`. Its mirror concerns `θ₂° = unitorsAgreeStep₂Mirror : U ⊗ R_I ≅ U ⊗ L_I`
(`BraidUnitWordTrivializationMirror`), which is `ρ̂⁻¹ ; a• ◁ θ₁°⁻¹ ; μ̂⁻¹` with `ρ̂ = rightTwoUnitorAssocInv I I`, `μ̂ = middleTwoUnitorMirror I I`
and `θ₁° = unitorsAgreeStep₁Mirror` the right cancellation of `R_{R_I}`. It is NOT the token mirror of the lower proof (the same `υ_I` stands on both
sides, inverted): it is the landed unit identity T3 `unit_identity_rho_mu_upsilon_weak Z` at `Z = I`, read backwards.

* `unitorsAgreeStep₂Mirror_whiskerRight_runit_eq`: `θ₂° ▷ R_I = (U ⊗ υ_I⁻¹) ▷ R_I` — the left side of T3 at `I` is `θ₂° ▷ R_I`: `ρ̂` is
  `varTgtFirst ε^a ρ_{I,I}` by definition, `μ̂` is `varSrcFirst ε^a μ_{I,I}⁻¹` by `varTgtFirst_symm`, and `R_{R_I}⁻¹ = θ₁°⁻¹ ▷ R_I` by the section
  identity of the right cancellation (`whiskerRight_rightCancel` with the left triangle of `R_I`); the rest is coherence.
* `unitorsAgreeStep₂Mirror_hom_eq`: `θ₂° = U ⊗ υ_I⁻¹` on `hom`, by cancelling `▷ R_I` (`rightCancel_whiskerRight`).
* `unitorsAgreeStep₂_eq_map₂Iso_mirror`: the iso form, the mirror of `unitorsAgreeStep₂_eq_map₂Iso`.

Monoidal, no braiding; binder `[MonoidalBicategoryWeak B]`, namespace `Cattrace.MonoidalBicategory`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

local notation "I" => unitObj B

/-- `θ₂° ▷ R_I = (U ⊗ υ_I⁻¹) ▷ R_I`: T3 at `I` (`unit_identity_rho_mu_upsilon_weak I`), whose left side is `θ₂° ▷ R_I` letter for letter. -/
theorem unitorsAgreeStep₂Mirror_whiskerRight_runit_eq :
    (unitorsAgreeStep₂Mirror (B := B)).hom ▷ runit I =
      (tensorFun B).map₂ ((𝟙 (𝟙 I) ×ₘ unitorsAgreeInv : (𝟙 I ×ₘ runit I) ⟶ (𝟙 I ×ₘ lunit I))) ▷ runit I := by
  have h := unit_identity_rho_mu_upsilon_weak (B := B) I
  have hθ : (unitorsAgreeStep₁Mirror (B := B)).hom ▷ runit I = (runitNat (runit I)).hom :=
    Bicategory.whiskerRight_rightCancel (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) I)
      (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) I) ((runitEquiv B).app I).left_triangle_hom (runitNat (runit I)).hom
  have hθ' : (runitNat (runit I)).inv = (unitorsAgreeStep₁Mirror (B := B)).inv ▷ runit I := by
    rw [← cancel_epi (runitNat (runit I)).hom, Iso.hom_inv_id, ← hθ, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight]
  have hμ : varSrcFirst (assocCounit I I I) (middleTwoUnitor I I).symm = middleTwoUnitorMirror (B := B) I I :=
    (varTgtFirst_symm (assocCounit I I I) (middleTwoUnitor I I)).symm
  rw [← h, hθ', hμ]
  simp only [unitorsAgreeStep₂Mirror, rightTwoUnitorAssocInv, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
  bicategory

/-- `θ₂° = U ⊗ υ_I⁻¹` on `hom`: cancel `▷ R_I` along the adjoint equivalence `R_I`. -/
theorem unitorsAgreeStep₂Mirror_hom_eq :
    (unitorsAgreeStep₂Mirror (B := B)).hom =
      (tensorFun B).map₂ ((𝟙 (𝟙 I) ×ₘ unitorsAgreeInv : (𝟙 I ×ₘ runit I) ⟶ (𝟙 I ×ₘ lunit I))) := by
  have h := congrArg (fun t => Bicategory.rightCancel (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) I) t)
    (unitorsAgreeStep₂Mirror_whiskerRight_runit_eq (B := B))
  exact (Bicategory.rightCancel_whiskerRight _ _).symm.trans (h.trans (Bicategory.rightCancel_whiskerRight _ _))

/-- **The mirror of T2 at `I`, iso form: `θ₂° = ⊗(𝟙, υ_I⁻¹)`** (mirror of `unitorsAgreeStep₂_eq_map₂Iso`). -/
theorem unitorsAgreeStep₂_eq_map₂Iso_mirror :
    unitorsAgreeStep₂Mirror (B := B) = (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 I)) unitorsAgreeIso.symm) := by
  ext
  rw [unitorsAgreeStep₂Mirror_hom_eq]
  rfl

end Cattrace.MonoidalBicategory
