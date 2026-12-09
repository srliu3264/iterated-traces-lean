import Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeak.B3c
import Cattrace.Bicategory.Monoidal.UnitIdentityRhoMuUpsilonWeak
import Cattrace.Bicategory.Monoidal.UnitIdentityLambdaMuUpsilon

/-!
# Region B4pre: the bricks of the ζ-half — `υ_I`'s inverses and T1 rearranged

Part module of DAG node `lem_syllepsis_unit_left_weak` (G1 hand SU2, 2026-11-18; `PAPER_W.md` §7.6, split from B4 for the ≤ 30 s budget, 03:2xZ).
* `upsilonZ_comp_inv`, `upsilonZ_inv_comp`, `upsilonI_comp_inv`, `upsilonI_inv_comp`: `(U_Z ⊗ υ_I) ; (U_Z ⊗ υ_I⁻¹) = 𝟙` and its three companions
  (`− ⊗ −` on the inverse pair `unitorsAgree`, `unitorsAgreeInv`);
* `rho_mu_upsilon_segment`: T1 (`unit_identity_rho_mu_upsilon_weak`) rearranged for the loop: `a^• ◁ (μ_{Z,I}⁻¹ ; R_{R_Z} ; ρ_{Z,I}) ; ε^a_{Z,I,I} =
  ε^a_{Z,I,I} ; ((U_Z ⊗ υ_I) ▷ R_Z)`.
Binder: the sylleptic data (T1, T2 are stated over `MonoidalBicategoryWeak`). Conventions as in `SyllepsisUnitLeftWeak`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

section Bricks

/-- `(U_Z ⊗ υ_I) ; (U_Z ⊗ υ_I⁻¹) = 𝟙`. -/
theorem upsilonZ_comp_inv (Z : B) : ((tensorFun B).map₂ ((𝟙 (𝟙 Z) ×ₘ unitorsAgree : (𝟙 Z ×ₘ lunit (unitObj B)) ⟶ (𝟙 Z ×ₘ runit (unitObj B))))) ≫ ((tensorFun B).map₂ ((𝟙 (𝟙 Z) ×ₘ unitorsAgreeInv : (𝟙 Z ×ₘ runit (unitObj B)) ⟶ (𝟙 Z ×ₘ lunit (unitObj B))))) = 𝟙 _ := by
  rw [← PrelaxFunctor.map₂_comp]
  show (tensorFun B).map₂ (((𝟙 (𝟙 Z) ≫ 𝟙 (𝟙 Z)) ×ₘ (unitorsAgree ≫ unitorsAgreeInv) : (𝟙 Z ×ₘ lunit (unitObj B)) ⟶ (𝟙 Z ×ₘ lunit (unitObj B)))) = _
  rw [Category.comp_id, unitorsAgree_comp_inv]
  show (tensorFun B).map₂ (𝟙 _) = _
  rw [PrelaxFunctor.map₂_id]

/-- `(U_Z ⊗ υ_I⁻¹) ; (U_Z ⊗ υ_I) = 𝟙`. -/
theorem upsilonZ_inv_comp (Z : B) : ((tensorFun B).map₂ ((𝟙 (𝟙 Z) ×ₘ unitorsAgreeInv : (𝟙 Z ×ₘ runit (unitObj B)) ⟶ (𝟙 Z ×ₘ lunit (unitObj B))))) ≫ ((tensorFun B).map₂ ((𝟙 (𝟙 Z) ×ₘ unitorsAgree : (𝟙 Z ×ₘ lunit (unitObj B)) ⟶ (𝟙 Z ×ₘ runit (unitObj B))))) = 𝟙 _ := by
  rw [← PrelaxFunctor.map₂_comp]
  show (tensorFun B).map₂ (((𝟙 (𝟙 Z) ≫ 𝟙 (𝟙 Z)) ×ₘ (unitorsAgreeInv ≫ unitorsAgree) : (𝟙 Z ×ₘ runit (unitObj B)) ⟶ (𝟙 Z ×ₘ runit (unitObj B)))) = _
  rw [Category.comp_id, unitorsAgreeInv_comp]
  show (tensorFun B).map₂ (𝟙 _) = _
  rw [PrelaxFunctor.map₂_id]

/-- `(υ_I ⊗ U_Z) ; (υ_I⁻¹ ⊗ U_Z) = 𝟙`. -/
theorem upsilonI_comp_inv (Z : B) : ((tensorFun B).map₂ ((unitorsAgree ×ₘ 𝟙 (𝟙 Z) : (lunit (unitObj B) ×ₘ 𝟙 Z) ⟶ (runit (unitObj B) ×ₘ 𝟙 Z)))) ≫ ((tensorFun B).map₂ ((unitorsAgreeInv ×ₘ 𝟙 (𝟙 Z) : (runit (unitObj B) ×ₘ 𝟙 Z) ⟶ (lunit (unitObj B) ×ₘ 𝟙 Z)))) = 𝟙 _ := by
  rw [← PrelaxFunctor.map₂_comp]
  show (tensorFun B).map₂ (((unitorsAgree ≫ unitorsAgreeInv) ×ₘ (𝟙 (𝟙 Z) ≫ 𝟙 (𝟙 Z)) : (lunit (unitObj B) ×ₘ 𝟙 Z) ⟶ (lunit (unitObj B) ×ₘ 𝟙 Z))) = _
  rw [Category.comp_id, unitorsAgree_comp_inv]
  show (tensorFun B).map₂ (𝟙 _) = _
  rw [PrelaxFunctor.map₂_id]

/-- `(υ_I⁻¹ ⊗ U_Z) ; (υ_I ⊗ U_Z) = 𝟙`. -/
theorem upsilonI_inv_comp (Z : B) : ((tensorFun B).map₂ ((unitorsAgreeInv ×ₘ 𝟙 (𝟙 Z) : (runit (unitObj B) ×ₘ 𝟙 Z) ⟶ (lunit (unitObj B) ×ₘ 𝟙 Z)))) ≫ ((tensorFun B).map₂ ((unitorsAgree ×ₘ 𝟙 (𝟙 Z) : (lunit (unitObj B) ×ₘ 𝟙 Z) ⟶ (runit (unitObj B) ×ₘ 𝟙 Z)))) = 𝟙 _ := by
  rw [← PrelaxFunctor.map₂_comp]
  show (tensorFun B).map₂ (((unitorsAgreeInv ≫ unitorsAgree) ×ₘ (𝟙 (𝟙 Z) ≫ 𝟙 (𝟙 Z)) : (runit (unitObj B) ×ₘ 𝟙 Z) ⟶ (runit (unitObj B) ×ₘ 𝟙 Z))) = _
  rw [Category.comp_id, unitorsAgreeInv_comp]
  show (tensorFun B).map₂ (𝟙 _) = _
  rw [PrelaxFunctor.map₂_id]

/-- **T1 rearranged** (`unit_identity_rho_mu_upsilon_weak`): the loop's cells `μ_{Z,I}⁻¹ ; R_{R_Z} ; ρ_{Z,I}` under `a^•_{Z,I,I} ◁`, followed by
`ε^a_{Z,I,I}`, equal `ε^a_{Z,I,I}` followed by `(U_Z ⊗ υ_I) ▷ R_Z`. -/
theorem rho_mu_upsilon_segment (Z : B) :
    𝟙 (assocInv Z (unitObj B) (unitObj B) ≫ (assoc Z (unitObj B) (unitObj B) ≫ (𝟙 Z ⊗ₘ lunit (unitObj B))) ≫ runit Z) ⊗≫ assocInv Z (unitObj B) (unitObj B) ◁ ((middleTwoUnitor Z (unitObj B)).inv ▷ runit Z) ⊗≫ assocInv Z (unitObj B) (unitObj B) ◁ (runitNat (runit Z)).hom ⊗≫
        assocInv Z (unitObj B) (unitObj B) ◁ ((rightTwoUnitor Z (unitObj B)).hom ▷ runit Z) ⊗≫ (assocCounit Z (unitObj B) (unitObj B)).hom ▷ ((𝟙 Z ⊗ₘ runit (unitObj B)) ≫ runit Z) ⊗≫ 𝟙 ((𝟙 Z ⊗ₘ runit (unitObj B)) ≫ runit Z) =
      𝟙 (assocInv Z (unitObj B) (unitObj B) ≫ (assoc Z (unitObj B) (unitObj B) ≫ (𝟙 Z ⊗ₘ lunit (unitObj B))) ≫ runit Z) ⊗≫ (assocCounit Z (unitObj B) (unitObj B)).hom ▷ ((𝟙 Z ⊗ₘ lunit (unitObj B)) ≫ runit Z) ⊗≫ ((tensorFun B).map₂ ((𝟙 (𝟙 Z) ×ₘ unitorsAgree : (𝟙 Z ×ₘ lunit (unitObj B)) ⟶ (𝟙 Z ×ₘ runit (unitObj B))))) ▷ runit Z ⊗≫ 𝟙 ((𝟙 Z ⊗ₘ runit (unitObj B)) ≫ runit Z) := by
  have key : (𝟙 (assocInv Z (unitObj B) (unitObj B) ≫ (assoc Z (unitObj B) (unitObj B) ≫ (𝟙 Z ⊗ₘ lunit (unitObj B))) ≫ runit Z) ⊗≫ assocInv Z (unitObj B) (unitObj B) ◁ ((middleTwoUnitor Z (unitObj B)).inv ▷ runit Z) ⊗≫ assocInv Z (unitObj B) (unitObj B) ◁ (runitNat (runit Z)).hom ⊗≫
        assocInv Z (unitObj B) (unitObj B) ◁ ((rightTwoUnitor Z (unitObj B)).hom ▷ runit Z) ⊗≫ (assocCounit Z (unitObj B) (unitObj B)).hom ▷ ((𝟙 Z ⊗ₘ runit (unitObj B)) ≫ runit Z) ⊗≫ 𝟙 ((𝟙 Z ⊗ₘ runit (unitObj B)) ≫ runit Z)) ≫ ((tensorFun B).map₂ ((𝟙 (𝟙 Z) ×ₘ unitorsAgreeInv : (𝟙 Z ×ₘ runit (unitObj B)) ⟶ (𝟙 Z ×ₘ lunit (unitObj B))))) ▷ runit Z = 𝟙 (assocInv Z (unitObj B) (unitObj B) ≫ (assoc Z (unitObj B) (unitObj B) ≫ (𝟙 Z ⊗ₘ lunit (unitObj B))) ≫ runit Z) ⊗≫ (assocCounit Z (unitObj B) (unitObj B)).hom ▷ ((𝟙 Z ⊗ₘ lunit (unitObj B)) ≫ runit Z) ⊗≫ 𝟙 ((𝟙 Z ⊗ₘ lunit (unitObj B)) ≫ runit Z) := by
    calc _ = 𝟙 (assocInv Z (unitObj B) (unitObj B) ≫ (assoc Z (unitObj B) (unitObj B) ≫ (𝟙 Z ⊗ₘ lunit (unitObj B))) ≫ runit Z) ⊗≫ assocInv Z (unitObj B) (unitObj B) ◁ ((middleTwoUnitor Z (unitObj B)).inv ▷ runit Z) ⊗≫ assocInv Z (unitObj B) (unitObj B) ◁ (runitNat (runit Z)).hom ⊗≫ assocInv Z (unitObj B) (unitObj B) ◁ ((rightTwoUnitor Z (unitObj B)).hom ▷ runit Z) ⊗≫ (assocCounit Z (unitObj B) (unitObj B)).hom ▷ ((𝟙 Z ⊗ₘ runit (unitObj B)) ≫ runit Z) ⊗≫ (((tensorFun B).map₂ ((𝟙 (𝟙 Z) ×ₘ unitorsAgreeInv : (𝟙 Z ×ₘ runit (unitObj B)) ⟶ (𝟙 Z ×ₘ lunit (unitObj B))))) ▷ runit Z) := by
          bicategory
      _ = 𝟙 (assocInv Z (unitObj B) (unitObj B) ≫ (assoc Z (unitObj B) (unitObj B) ≫ (𝟙 Z ⊗ₘ lunit (unitObj B))) ≫ runit Z) ⊗≫ assocInv Z (unitObj B) (unitObj B) ◁ ((middleTwoUnitor Z (unitObj B)).inv ▷ runit Z) ⊗≫ assocInv Z (unitObj B) (unitObj B) ◁ (runitNat (runit Z)).hom ⊗≫ assocInv Z (unitObj B) (unitObj B) ◁ ((rightTwoUnitor Z (unitObj B)).hom ▷ runit Z) ⊗≫ (assocCounit Z (unitObj B) (unitObj B)).hom ▷ ((𝟙 Z ⊗ₘ runit (unitObj B)) ≫ runit Z) ⊗≫ ((varTgtFirst (assocCounit Z (unitObj B) (unitObj B)) (rightTwoUnitor Z (unitObj B))).inv ▷ runit Z ≫ (α_ _ _ _).hom ≫
            assocInv Z (unitObj B) (unitObj B) ◁ (runitNat (runit Z)).inv ≫ (α_ _ _ _).inv ≫ (varSrcFirst (assocCounit Z (unitObj B) (unitObj B)) (middleTwoUnitor Z (unitObj B)).symm).inv ▷ runit Z) := by
          rw [← unit_identity_rho_mu_upsilon_weak]
      _ = 𝟙 (assocInv Z (unitObj B) (unitObj B) ≫ (assoc Z (unitObj B) (unitObj B) ≫ (𝟙 Z ⊗ₘ lunit (unitObj B))) ≫ runit Z) ⊗≫ assocInv Z (unitObj B) (unitObj B) ◁ ((middleTwoUnitor Z (unitObj B)).inv ▷ runit Z) ⊗≫ assocInv Z (unitObj B) (unitObj B) ◁ (runitNat (runit Z)).hom ⊗≫ assocInv Z (unitObj B) (unitObj B) ◁ ((rightTwoUnitor Z (unitObj B)).hom ▷ runit Z) ⊗≫ ((assocCounit Z (unitObj B) (unitObj B)).hom ▷ ((𝟙 Z ⊗ₘ runit (unitObj B)) ≫ runit Z) ≫ (assocCounit Z (unitObj B) (unitObj B)).inv ▷ ((𝟙 Z ⊗ₘ runit (unitObj B)) ≫ runit Z)) ⊗≫ assocInv Z (unitObj B) (unitObj B) ◁ ((rightTwoUnitor Z (unitObj B)).inv ▷ runit Z) ⊗≫
            assocInv Z (unitObj B) (unitObj B) ◁ (runitNat (runit Z)).inv ⊗≫ assocInv Z (unitObj B) (unitObj B) ◁ ((middleTwoUnitor Z (unitObj B)).hom ▷ runit Z) ⊗≫ (assocCounit Z (unitObj B) (unitObj B)).hom ▷ ((𝟙 Z ⊗ₘ lunit (unitObj B)) ≫ runit Z) ⊗≫ 𝟙 ((𝟙 Z ⊗ₘ lunit (unitObj B)) ≫ runit Z) := by
          simp only [varTgtFirst, varSrcFirst, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
            Category.assoc]
          bicategory
      _ = 𝟙 (assocInv Z (unitObj B) (unitObj B) ≫ (assoc Z (unitObj B) (unitObj B) ≫ (𝟙 Z ⊗ₘ lunit (unitObj B))) ≫ runit Z) ⊗≫ assocInv Z (unitObj B) (unitObj B) ◁ ((middleTwoUnitor Z (unitObj B)).inv ▷ runit Z) ⊗≫ assocInv Z (unitObj B) (unitObj B) ◁ (runitNat (runit Z)).hom ⊗≫ (assocInv Z (unitObj B) (unitObj B) ◁ ((rightTwoUnitor Z (unitObj B)).hom ▷ runit Z) ≫ assocInv Z (unitObj B) (unitObj B) ◁ ((rightTwoUnitor Z (unitObj B)).inv ▷ runit Z)) ⊗≫
            assocInv Z (unitObj B) (unitObj B) ◁ (runitNat (runit Z)).inv ⊗≫ assocInv Z (unitObj B) (unitObj B) ◁ ((middleTwoUnitor Z (unitObj B)).hom ▷ runit Z) ⊗≫ (assocCounit Z (unitObj B) (unitObj B)).hom ▷ ((𝟙 Z ⊗ₘ lunit (unitObj B)) ≫ runit Z) ⊗≫ 𝟙 ((𝟙 Z ⊗ₘ lunit (unitObj B)) ≫ runit Z) := by
          rw [hom_inv_whiskerRight]; bicategory
      _ = 𝟙 (assocInv Z (unitObj B) (unitObj B) ≫ (assoc Z (unitObj B) (unitObj B) ≫ (𝟙 Z ⊗ₘ lunit (unitObj B))) ≫ runit Z) ⊗≫ assocInv Z (unitObj B) (unitObj B) ◁ ((middleTwoUnitor Z (unitObj B)).inv ▷ runit Z) ⊗≫ (assocInv Z (unitObj B) (unitObj B) ◁ (runitNat (runit Z)).hom ≫ assocInv Z (unitObj B) (unitObj B) ◁ (runitNat (runit Z)).inv) ⊗≫
            assocInv Z (unitObj B) (unitObj B) ◁ ((middleTwoUnitor Z (unitObj B)).hom ▷ runit Z) ⊗≫ (assocCounit Z (unitObj B) (unitObj B)).hom ▷ ((𝟙 Z ⊗ₘ lunit (unitObj B)) ≫ runit Z) ⊗≫ 𝟙 ((𝟙 Z ⊗ₘ lunit (unitObj B)) ≫ runit Z) := by
          rw [← whiskerLeft_comp, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id]; bicategory
      _ = 𝟙 (assocInv Z (unitObj B) (unitObj B) ≫ (assoc Z (unitObj B) (unitObj B) ≫ (𝟙 Z ⊗ₘ lunit (unitObj B))) ≫ runit Z) ⊗≫ (assocInv Z (unitObj B) (unitObj B) ◁ ((middleTwoUnitor Z (unitObj B)).inv ▷ runit Z) ≫ assocInv Z (unitObj B) (unitObj B) ◁ ((middleTwoUnitor Z (unitObj B)).hom ▷ runit Z)) ⊗≫ (assocCounit Z (unitObj B) (unitObj B)).hom ▷ ((𝟙 Z ⊗ₘ lunit (unitObj B)) ≫ runit Z) ⊗≫ 𝟙 ((𝟙 Z ⊗ₘ lunit (unitObj B)) ≫ runit Z) := by
          rw [← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id]; bicategory
      _ = _ := by
          rw [← whiskerLeft_comp, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id]; bicategory
  calc _ = ((𝟙 (assocInv Z (unitObj B) (unitObj B) ≫ (assoc Z (unitObj B) (unitObj B) ≫ (𝟙 Z ⊗ₘ lunit (unitObj B))) ≫ runit Z) ⊗≫ assocInv Z (unitObj B) (unitObj B) ◁ ((middleTwoUnitor Z (unitObj B)).inv ▷ runit Z) ⊗≫ assocInv Z (unitObj B) (unitObj B) ◁ (runitNat (runit Z)).hom ⊗≫
        assocInv Z (unitObj B) (unitObj B) ◁ ((rightTwoUnitor Z (unitObj B)).hom ▷ runit Z) ⊗≫ (assocCounit Z (unitObj B) (unitObj B)).hom ▷ ((𝟙 Z ⊗ₘ runit (unitObj B)) ≫ runit Z) ⊗≫ 𝟙 ((𝟙 Z ⊗ₘ runit (unitObj B)) ≫ runit Z)) ≫ ((tensorFun B).map₂ ((𝟙 (𝟙 Z) ×ₘ unitorsAgreeInv : (𝟙 Z ×ₘ runit (unitObj B)) ⟶ (𝟙 Z ×ₘ lunit (unitObj B))))) ▷ runit Z) ≫ ((tensorFun B).map₂ ((𝟙 (𝟙 Z) ×ₘ unitorsAgree : (𝟙 Z ×ₘ lunit (unitObj B)) ⟶ (𝟙 Z ×ₘ runit (unitObj B))))) ▷ runit Z := by
        rw [Category.assoc, ← comp_whiskerRight, upsilonZ_inv_comp, id_whiskerRight, Category.comp_id]
    _ = (𝟙 (assocInv Z (unitObj B) (unitObj B) ≫ (assoc Z (unitObj B) (unitObj B) ≫ (𝟙 Z ⊗ₘ lunit (unitObj B))) ≫ runit Z) ⊗≫ (assocCounit Z (unitObj B) (unitObj B)).hom ▷ ((𝟙 Z ⊗ₘ lunit (unitObj B)) ≫ runit Z) ⊗≫ 𝟙 ((𝟙 Z ⊗ₘ lunit (unitObj B)) ≫ runit Z)) ≫ ((tensorFun B).map₂ ((𝟙 (𝟙 Z) ×ₘ unitorsAgree : (𝟙 Z ×ₘ lunit (unitObj B)) ⟶ (𝟙 Z ×ₘ runit (unitObj B))))) ▷ runit Z := by
        rw [key]
    _ = _ := by
        bicategory

end Bricks

end BraidedMonoidalBicategory
end Cattrace
