import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.UnitResidualZeros
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.UnitorsAgreeStep2Lean
import Cattrace.Bicategory.Monoidal.BraidingNaturality

/-!
# C2, step (iii): the braiding-naturality letters `b̂_{(R_I,U)}`, `b̂_{(U,L_I)}` against the spent constituents `b̂_{(L_I,U)}`, `b̂_{(U,R_I)}`

DAG node `lem_braiding_unit_agree_weak_unit_residual` (G3, hand NL; BU's PLAN.md §12.3 (A4)). The naturality of the braiding's pseudonaturality
cell in its 1-cell arguments at the 2-cell `υ : L_I ≅ R_I` (`braidNat_natural`) conjugates `b_{(R_I,U)}` to `b_{(L_I,U)}` by `(υ ⊗ U) ▷ b` and
`b₂ ◁ (U ⊗ υ)`, and `b_{(U,L_I)}` to `b_{(U,R_I)}` by `(U ⊗ υ) ▷ b` and `b₂' ◁ (υ ⊗ U)`. Read at the stock, the conjugating cells are absorbed by the
stock references — `refLU = (υ ⊗ U) ; refRU` is T2(I) (`unit_loop_T2`), `refAUL = (a ◁ (U ⊗ υ)) ; refAUR` is the route of `assocTensorLunit`,
`refUR = (U ⊗ υ⁻¹) ; refUL` is the route of `refUR` — so

* `bHatRU_eq_bHatLU : bHatRU β b₂a = bHatLU β b₂a`, `bHatUL_eq_bHatUR : bHatUL β b₂'ā = bHatUR β b₂'ā`,

and the written (M) becomes `braidUnitAgreeW B ↔ −tr_a(ŝ) − b̂_{(L_I,U)} + r̂ + tr_a(b̂_{(U,R_I)}) − m = 0` (`braidUnitAgreeW_iff_M_reduced'`). The classes
`bHatLU β b₂a`, `bHatUR β b₂'ā` are determined by the trivialisations `b₂a`, `b₂'ā` themselves (they are constituents of BU's
`braidTensorUnitLeftIso`, `braidTensorUnitRightIso`): their evaluation is the step after this one, at BU's canonical `b₂a`, `b₂'ā`.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory Cattrace.Bicategory LetterStock

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

local notation "I" => unitObj B

section BraidNat
variable (β : braid (unitObj B) (unitObj B) ≅ 𝟙 (unitObj B ⊗ unitObj B))
  (b₂a : braid (unitObj B ⊗ unitObj B) (unitObj B) ≅ assoc (unitObj B) (unitObj B) (unitObj B))
  (b₂'ā : braid (unitObj B) (unitObj B ⊗ unitObj B) ≅ assocInv (unitObj B) (unitObj B) (unitObj B))

/-- `b_{(R_I,U)} = ((υ⁻¹ ⊗ U) ▷ b) ; b_{(L_I,U)} ; (b₂ ◁ (U ⊗ υ))` (`braidNat_natural` at `υ`, `𝟙`). -/
theorem braidNat_runit_unit_eq :
    (braidNat (runit I) (𝟙 I)).hom =
      (tensorFun B).map₂ (unitorsAgreeIso.inv ×ₘ 𝟙 (𝟙 I)) ▷ braid I I ≫ (braidNat (lunit I) (𝟙 I)).hom ≫
        braid (I ⊗ I) I ◁ (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ unitorsAgreeIso.hom) := by
  have h := braidNat_natural (B := B) (unitorsAgreeIso (B := B)).hom (𝟙 (𝟙 I))
  rw [← h, ← Category.assoc, ← comp_whiskerRight, map₂_right_inv_hom, id_whiskerRight, Category.id_comp]

/-- `b_{(U,L_I)} = ((U ⊗ υ) ▷ b) ; b_{(U,R_I)} ; (b₂' ◁ (υ⁻¹ ⊗ U))`. -/
theorem braidNat_unit_lunit_eq :
    (braidNat (𝟙 I) (lunit I)).hom =
      (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ unitorsAgreeIso.hom) ▷ braid I I ≫ (braidNat (𝟙 I) (runit I)).hom ≫
        braid I (I ⊗ I) ◁ (tensorFun B).map₂ (unitorsAgreeIso.inv ×ₘ 𝟙 (𝟙 I)) := by
  have h := braidNat_natural (B := B) (𝟙 (𝟙 I)) (unitorsAgreeIso (B := B)).hom
  have h2 := map₂_right_inv_hom (unitorsAgreeIso (B := B)).symm
  simp only [Iso.symm_hom, Iso.symm_inv] at h2
  rw [← Category.assoc, h, Category.assoc, ← Bicategory.whiskerLeft_comp, h2, Bicategory.whiskerLeft_id, Category.comp_id]

/-- `refRU⁻¹ ; (υ⁻¹ ⊗ U) = refLU⁻¹` (T2(I), `unit_loop_T2`). -/
theorem refRU_inv_comp : refRU.inv ≫ (tensorFun B).map₂ (unitorsAgreeIso.inv ×ₘ 𝟙 (𝟙 I)) = (refLU (B := B)).inv := by
  have h := congrArg Iso.hom (unit_loop_T2 (B := B))
  simp only [Iso.trans_hom, Iso.symm_hom, tensorRightIso₁₁_hom, Iso.refl_hom] at h
  rw [← Category.comp_id (refRU.inv ≫ _), ← Iso.hom_inv_id refLU, ← Category.assoc, Category.assoc refRU.inv, h, Category.id_comp]

/-- (A) The source references: `refRUb⁻¹ ; ((υ⁻¹ ⊗ U) ▷ b) = refLUb⁻¹`. -/
theorem refRUb_inv_comp :
    (refRUb β).inv ≫ (tensorFun B).map₂ (unitorsAgreeIso.inv ×ₘ 𝟙 (𝟙 I)) ▷ braid I I = (refLUb β).inv := by
  unfold refRUb refLUb
  simp only [Iso.trans_inv, whiskerLeftIso_inv, Category.assoc]
  rw [whisker_exchange, ← Category.assoc (ρ_ _).inv, ← rightUnitor_inv_naturality]
  simp only [Category.assoc]
  rw [← Category.assoc refRU.inv, refRU_inv_comp]

/-- (B) The target references: `(b₂ ◁ (U ⊗ υ)) ; refB₂UR = refB₂UL` (the route `assocTensorLunit = a ◁ (U ⊗ υ) ; ρ⁻¹`). -/
theorem refB₂UR_comp :
    braid (I ⊗ I) I ◁ (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ unitorsAgreeIso.hom) ≫ (refB₂UR b₂a).hom = (refB₂UL b₂a).hom := by
  unfold refB₂UR refB₂UL refAUR refAUL assocTensorLunit
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, tensorLeftIso₁₁_hom]
  rw [← Category.assoc, whisker_exchange, Category.assoc]

/-- **`bHatRU β b₂a = bHatLU β b₂a`**: the class of `b_{(R_I,U)}` at the stock is the class of the spent constituent `b_{(L_I,U)}`. -/
theorem bHatRU_eq_bHatLU : bHatRU β b₂a = bHatLU β b₂a := by
  unfold bHatRU bHatLU relClass
  congr 1
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, braidNat_runit_unit_eq, Category.assoc]
  rw [← Category.assoc (refRUb β).inv, refRUb_inv_comp, refB₂UR_comp]

/-- T2(I) solved for `λ_{I,I}`: `λ_{I,I} = (υ ⊗ U) ; μ_{I,I} ; (a ◁ θ₁)` (`map₂_unitorsAgree_eq_unitorsAgreeStep₂_hom` against the definition of `θ₂`). -/
theorem leftTwoUnitor_hom_T2 :
    (leftTwoUnitor I I).hom =
      (tensorFun B).map₂ (unitorsAgreeIso.hom ×ₘ 𝟙 (𝟙 I)) ≫ (middleTwoUnitor I I).hom ≫ assoc I I I ◁ unitorsAgreeStep₁.hom := by
  have h := (map₂_unitorsAgree_eq_unitorsAgreeStep₂_hom (B := B)).symm
  simp only [unitorsAgreeStep₂, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom] at h
  unfold unitorsAgree at h
  rw [← h]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Bicategory.whiskerLeft_inv_hom, Category.comp_id]

/-- (A') The source references: `refULb⁻¹ ; ((U ⊗ υ) ▷ b) = refURb⁻¹` (the route `refUR = (U ⊗ υ⁻¹) ; refUL`). -/
theorem refULb_inv_comp :
    (refULb β).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ unitorsAgreeIso.hom) ▷ braid I I = (refURb β).inv := by
  unfold refULb refURb refUR refUL
  simp only [Iso.trans_inv, whiskerLeftIso_inv, tensorLeftIso₁₁_inv, Iso.symm_inv, Category.assoc]
  rw [whisker_exchange, ← Category.assoc (ρ_ _).inv, ← rightUnitor_inv_naturality]
  simp only [Category.assoc]

/-- (B') The target references: `(b₂' ◁ (υ⁻¹ ⊗ U)) ; refB₂'LU = refB₂'RU` — the two `a•`-routes `leftTwoUnitorAssocInv` and
`assocInvRunitTensorUnit` agree by T2(I), the interchange law and the naturality of `λ_`. -/
theorem refB₂'LU_comp :
    braid I (I ⊗ I) ◁ (tensorFun B).map₂ (unitorsAgreeIso.inv ×ₘ 𝟙 (𝟙 I)) ≫ (refB₂'LU b₂'ā).hom = (refB₂'RU b₂'ā).hom := by
  have hα : ∀ {W : I ⊗ (I ⊗ I) ⟶ I ⊗ I} (k : (assocInv I I I ≫ assoc I I I) ≫ lunit (I ⊗ I) ⟶ W),
      assocInv I I I ◁ assoc I I I ◁ unitorsAgreeStep₁.hom ≫ (α_ (assocInv I I I) (assoc I I I) (lunit (I ⊗ I))).inv ≫ k =
        (α_ (assocInv I I I) (assoc I I I) (𝟙 I ⊗ₘ lunit I)).inv ≫ (assocInv I I I ≫ assoc I I I) ◁ unitorsAgreeStep₁.hom ≫ k := by
    intro W k
    rw [comp_whiskerLeft]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  unfold refB₂'LU refB₂'RU refAInvLU refAInvRU leftTwoUnitorAssocInv assocInvRunitTensorUnit
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
  rw [← Category.assoc, whisker_exchange, Category.assoc, leftTwoUnitor_hom_T2, ← Bicategory.whiskerLeft_comp_assoc,
    ← Category.assoc ((tensorFun B).map₂ _), map₂_right_inv_hom, Category.id_comp, Bicategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [hα, whisker_exchange_assoc, leftUnitor_naturality]

/-- **`bHatUL β b₂'ā = bHatUR β b₂'ā`**: the class of `b_{(U,L_I)}` at the stock is the class of the spent constituent `b_{(U,R_I)}`. -/
theorem bHatUL_eq_bHatUR : bHatUL β b₂'ā = bHatUR β b₂'ā := by
  unfold bHatUL bHatUR relClass
  congr 1
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, braidNat_unit_lunit_eq, Category.assoc]
  rw [← Category.assoc (refULb β).inv, refULb_inv_comp, refB₂'LU_comp]

open scoped Cattrace.Bicategory.AutId in
/-- **(W) ⟺ (M) reduced, with the braiding letters replaced by the spent constituents**:
`braidUnitAgreeW B ↔ −tr_a(ŝ) − b̂_{(L_I,U)} + r̂ + tr_a(b̂_{(U,R_I)}) − m = 0`. What remains: `bHatLU β b₂a`, `bHatUR β b₂'ā` at BU's canonical
trivialisations (they are constituents of `b₂a`, `b₂'ā`), `mStock` (step (i)), and `rHatOf − trA sHatOf` through BL's `H_W_identified`. -/
theorem braidUnitAgreeW_iff_M_reduced' :
    braidUnitAgreeW B ↔ -trA (sHatOf β b₂a) - bHatLU β b₂a + rHatOf β b₂'ā + trA (bHatUR β b₂'ā) - mStock β b₂a b₂'ā = 0 := by
  rw [braidUnitAgreeW_iff_M_reduced β b₂a b₂'ā, bHatRU_eq_bHatLU, bHatUL_eq_bHatUR]

end BraidNat

end Cattrace.BraidedMonoidalBicategory
