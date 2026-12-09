import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.UnitResidualOpenings
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.UnitorsAgreeStep2Lean

/-!
# C2, the zero-evaluations at the stock (BU's PLAN.md §12.9 order)

DAG node `lem_braiding_unit_agree_weak_unit_residual` (G3, hand NL). `chiHat β` is the class of the tensorator `χ = (tensorLeft I).mapComp b R_I`
read through the stock references `refUbR β = (U ⊗ refbR β) ; refUR` and `refUbUR β = (trivUb β ▷ (U ⊗ R_I)) ; λ_ ; refUR`. Both references end in
`refUR`, so the class is that of the loop `(U ⊗ refbR β)⁻¹ ; χ ; (trivUb β ▷ _) ; λ_` at the base `U ⊗ R_I`, and that loop is the identity by the
pseudofunctor axioms of `tensorLeft I` (`map₂_whisker_right` for the naturality of the tensorator at `β : b ⟶ 𝟙`, `map₂_left_unitor` for the unit
constraint) — BU's "glue of the second kind": `chiHat_eq_refl`.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory Cattrace.Bicategory LetterStock

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

local notation "I" => unitObj B

section Chi
variable (β : braid (unitObj B) (unitObj B) ≅ 𝟙 (unitObj B ⊗ unitObj B))

/-- The loop of the tensorator `χ` against the stock references is the identity 2-cell of `U ⊗ R_I`: the pseudofunctor axioms of `I ⊗ −`. -/
theorem chi_loop_eq_refl :
    (tensorLeftIso₁₁ I (refbR β)).symm ≪≫ braidUnitUChi I ≪≫ (whiskerRightIso (Shuffle22.trivUb β) (𝟙 I ⊗ₘ runit I) ≪≫ λ_ (𝟙 I ⊗ₘ runit I)) =
      Iso.refl (𝟙 I ⊗ₘ runit I) := by
  ext
  have e2 : (Shuffle22.trivUb β).hom = (tensorLeft I).map₂ β.hom ≫ ((tensorLeft I).mapId (I ⊗ I)).hom := by
    rw [tensorLeft_mapId]; rfl
  have hw : ((tensorLeft I).mapComp (braid I I) (runit I)).hom ≫ (tensorLeft I).map₂ β.hom ▷ (tensorLeft I).map (runit I) =
      (tensorLeft I).map₂ (β.hom ▷ runit I) ≫ ((tensorLeft I).mapComp (𝟙 (I ⊗ I)) (runit I)).hom := by
    rw [Pseudofunctor.map₂_whisker_right]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hu : ((tensorLeft I).mapComp (𝟙 (I ⊗ I)) (runit I)).hom ≫ ((tensorLeft I).mapId (I ⊗ I)).hom ▷ (tensorLeft I).map (runit I) ≫
      (λ_ ((tensorLeft I).map (runit I))).hom = (tensorLeft I).map₂ (λ_ (runit I)).hom :=
    ((tensorLeft I).map₂_left_unitor (runit I)).symm
  have hb : (refbR β).inv ≫ (β.hom ▷ runit I ≫ (λ_ (runit I)).hom) = 𝟙 _ := (refbR β).inv_hom_id
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Iso.refl_hom]
  rw [e2]
  change (tensorLeft I).map₂ (refbR β).inv ≫ ((tensorLeft I).mapComp (braid I I) (runit I)).hom ≫
    (((tensorLeft I).map₂ β.hom ≫ ((tensorLeft I).mapId (I ⊗ I)).hom) ▷ (tensorLeft I).map (runit I) ≫
      (λ_ ((tensorLeft I).map (runit I))).hom) = 𝟙 _
  rw [comp_whiskerRight, Category.assoc, ← Category.assoc (((tensorLeft I).mapComp (braid I I) (runit I)).hom), hw, Category.assoc, hu,
    ← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp, hb, PrelaxFunctor.map₂_id]

/-- **`chiHat β = 0`**: the tensorator at `(b, R_I)` read through the stock has class 0 (the pseudofunctor axioms of `tensorFun`; no unit identity). -/
theorem chiHat_eq_refl : chiHat β = Iso.refl _ := by
  unfold chiHat refUbR refUbUR
  rw [← Iso.trans_assoc (whiskerRightIso (Shuffle22.trivUb β) (𝟙 I ⊗ₘ runit I)) (λ_ (𝟙 I ⊗ₘ runit I)) refUR,
    relClass_base_change uRCounit lunitIICounit uRUnit refUR]
  unfold relClass
  rw [chi_loop_eq_refl, autClass_refl]

end Chi


/-! ### Bookkeeping for the tensor isos `tensorLeftIso₁₁`, `tensorRightIso₁₁` (hom/inv forms, inverse pairs) -/

theorem tensorLeftIso₁₁_hom {Y Z : B} {s t : Y ⟶ Z} (e : s ≅ t) :
    (tensorLeftIso₁₁ I e).hom = (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ e.hom) := rfl
theorem tensorLeftIso₁₁_inv {Y Z : B} {s t : Y ⟶ Z} (e : s ≅ t) :
    (tensorLeftIso₁₁ I e).inv = (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ e.inv) := rfl
theorem tensorRightIso₁₁_hom {Y Z : B} {s t : Y ⟶ Z} (e : s ≅ t) :
    (tensorRightIso₁₁ e I).hom = (tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 I)) := rfl
theorem tensorRightIso₁₁_inv {Y Z : B} {s t : Y ⟶ Z} (e : s ≅ t) :
    (tensorRightIso₁₁ e I).inv = (tensorFun B).map₂ (e.inv ×ₘ 𝟙 (𝟙 I)) := rfl

theorem map₂_left_inv_hom {Y Z : B} {s t : Y ⟶ Z} (e : s ≅ t) :
    (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ e.inv) ≫ (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ e.hom) = 𝟙 (𝟙 I ⊗ₘ t) := by
  rw [← PrelaxFunctor.map₂_comp, prod_comp]
  simp only [Category.comp_id, Iso.inv_hom_id]
  rw [← prod_id]
  exact PrelaxFunctor.map₂_id _ _
theorem map₂_right_inv_hom {Y Z : B} {s t : Y ⟶ Z} (e : s ≅ t) :
    (tensorFun B).map₂ (e.inv ×ₘ 𝟙 (𝟙 I)) ≫ (tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 I)) = 𝟙 (t ⊗ₘ 𝟙 I) := by
  rw [← PrelaxFunctor.map₂_comp, prod_comp]
  simp only [Category.comp_id, Iso.inv_hom_id]
  rw [← prod_id]
  exact PrelaxFunctor.map₂_id _ _

theorem map₂_left_inv_hom_assoc {Y Z : B} {s t : Y ⟶ Z} (e : s ≅ t) {w : I ⊗ Y ⟶ I ⊗ Z} {k : (𝟙 I ⊗ₘ t) ⟶ w} :
    (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ e.inv) ≫ (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ e.hom) ≫ k = k := by
  rw [← Category.assoc, map₂_left_inv_hom, Category.id_comp]
theorem map₂_right_inv_hom_assoc {Y Z : B} {s t : Y ⟶ Z} (e : s ≅ t) {w : Y ⊗ I ⟶ Z ⊗ I} {k : (t ⊗ₘ 𝟙 I) ⟶ w} :
    (tensorFun B).map₂ (e.inv ×ₘ 𝟙 (𝟙 I)) ≫ (tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 I)) ≫ k = k := by
  rw [← Category.assoc, map₂_right_inv_hom, Category.id_comp]

/-! ### The unitor-naturality letters at `b`: `rHatB β = lHatB β = 0` (naturality of `R`, `L` in the 1-cell at `β`, and `runitNat_id`) -/

section Braid
variable (β : braid (unitObj B) (unitObj B) ≅ 𝟙 (unitObj B ⊗ unitObj B))

/-- The loop of `R_b` against the stock references `refbUR β`, `refRb β` is the identity: `runitNat_natural` at `β : b ⟶ 𝟙` conjugates `R_b` to
`R_{𝟙}`, whose `mapId` cancels the one inside `trivbU β` (`runitNat_id`). -/
theorem rb_loop_eq_refl : (refbUR β).symm ≪≫ runitNat (braid I I) ≪≫ refRb β = Iso.refl (runit (I ⊗ I)) := by
  ext
  have hn := runitNat_natural (B := B) β.hom
  rw [runitNat_id] at hn
  simp only [unitSwapIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_inv,
    Bicategory.whiskerLeft_id, Category.comp_id] at hn
  have ht : (Shuffle22.trivbU β).inv = ((tensorFun B).mapId (I ⊗ I, I)).inv ≫ (tensorFun B).map₂ (β.inv ×ₘ 𝟙 (𝟙 I)) := rfl
  simp only [refbUR, refRb, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_hom, Iso.refl_hom,
    Category.assoc]
  rw [ht, ← Category.assoc (runitNat (braid I I)).hom (runit (I ⊗ I) ◁ β.hom), ← hn, comp_whiskerRight]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
  simp only [Category.assoc]
  rw [map₂_right_inv_hom_assoc β, Iso.inv_hom_id, id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc, Iso.inv_hom_id]

/-- **`rHatB β = 0`.** -/
theorem rHatB_eq_refl : rHatB β = Iso.refl _ := by
  unfold rHatB relClass
  rw [rb_loop_eq_refl, autClass_refl]

/-- The mirror loop for `L_b`. -/
theorem lb_loop_eq_refl : (refUbL β).symm ≪≫ lunitNat (braid I I) ≪≫ refLb β = Iso.refl (lunit (I ⊗ I)) := by
  ext
  have hn := DualPair.lunitNat_natural (B := B) β.hom
  rw [lunitNat_id] at hn
  simp only [unitSwapIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_inv,
    Bicategory.whiskerLeft_id, Category.comp_id] at hn
  have ht : (Shuffle22.trivUb β).inv = ((tensorFun B).mapId (I, I ⊗ I)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ β.inv) := rfl
  simp only [refUbL, refLb, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_hom, Iso.refl_hom,
    Category.assoc]
  rw [ht, ← Category.assoc (lunitNat (braid I I)).hom (lunit (I ⊗ I) ◁ β.hom), ← hn, comp_whiskerRight]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
  simp only [Category.assoc]
  rw [map₂_left_inv_hom_assoc β, Iso.inv_hom_id, id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc, Iso.inv_hom_id]

/-- **`lHatB β = 0`.** -/
theorem lHatB_eq_refl : lHatB β = Iso.refl _ := by
  unfold lHatB relClass
  rw [lb_loop_eq_refl, autClass_refl]

end Braid

/-! ### The cancel-iso specifications: `thetaHat₃ = 0`, `lHatLI = 0`, `lHatRI = 0` -/

/-- `θ₁ ▷ L_I = L_{L_I}` (the specification of the right cancellation that defines `θ₁`). -/
theorem unitorsAgreeStep₁_whiskerRight_lunit :
    (unitorsAgreeStep₁ (B := B)).hom ▷ lunit I = (lunitNat (lunit I)).hom :=
  ((lunitEquiv B).app (unitObj B)).whiskerRight_rightCancel (lunitNat (lunit (unitObj B))).hom

/-- **`thetaHat₃ = 0`**: the stock reference `refRL = R_{I⊗I} ◁ υ` IS `θ₃` (`runit_whiskerLeft_unitorsAgree`), so `θ₃` is self-referenced. -/
theorem thetaHat₃_eq_refl : thetaHat₃ (B := B) = Iso.refl _ := by
  have h : refRL (B := B) = unitorsAgreeStep₃ ≪≫ Iso.refl _ := by
    apply Iso.ext
    rw [← Iso.inv_eq_inv]
    simp only [refRL, refLI, whiskerLeftIso_inv, Iso.trans_inv, Iso.refl_inv, Category.id_comp]
    exact runit_whiskerLeft_unitorsAgreeInv
  unfold thetaHat₃
  rw [h]
  exact relClass_self_src baseRRCounit (Iso.refl _) unitorsAgreeStep₃

/-- **`lHatLI = 0`**: `refULL = (θ₁ ▷ L_I) ; refLL = L_{L_I} ; refLL`, so `L_{L_I}` is self-referenced. -/
theorem lHatLI_eq_refl : lHatLI (B := B) = Iso.refl _ := by
  have h : refULL (B := B) = lunitNat (lunit I) ≪≫ refLL := by
    ext
    simp only [refULL, refUL, Iso.trans_hom, whiskerRightIso_hom]
    rw [unitorsAgreeStep₁_whiskerRight_lunit]
  unfold lHatLI
  rw [h]
  exact relClass_self_src baseLRCounit refLL (lunitNat (lunit I))

/-- **`lHatRI = 0`**: `refURL = ((U ⊗ υ⁻¹) ; θ₁) ▷ L_I ; (L_{I⊗I} ◁ υ) = L_{R_I}` by the naturality of `L` at `υ` and `θ₁ ▷ L_I = L_{L_I}`. -/
theorem lHatRI_eq_refl : lHatRI (B := B) = Iso.refl _ := by
  have hN := DualPair.lunitNat_natural (B := B) (unitorsAgreeIso (B := B)).hom
  have h : refURL (B := B) = lunitNat (runit I) ≪≫ Iso.refl _ := by
    ext
    simp only [refURL, refUR, refLL, refLI, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom, Category.comp_id,
      comp_whiskerRight, Category.assoc, unitorsAgreeStep₁_whiskerRight_lunit, tensorLeftIso₁₁_hom, Iso.symm_hom]
    rw [← hN, ← Category.assoc, ← comp_whiskerRight, map₂_left_inv_hom, id_whiskerRight, Category.id_comp]
  unfold lHatRI
  rw [h]
  exact relClass_self_src baseLRCounit (Iso.refl _) (lunitNat (runit I))

/-! ### The composite letters reduce to the single ones: `lHatBR β = lHatRI`, `rHatBL β = rHatRI` (naturality at `refbR β`, `refbL β`) -/

section Composite
variable (β : braid (unitObj B) (unitObj B) ≅ 𝟙 (unitObj B ⊗ unitObj B))

/-- **`lHatBR β = lHatRI`**: the naturality of `L` in the 1-cell at the stock 2-cell `refbR β : b ⊙ R_I ≅ R_I` conjugates `L_{b⊙R_I}` to `L_{R_I}`,
and the stock references match (`refUbRL β = ((U ⊗ refbR β) ; refUR) ▷ L_I ; refLL`, `refLbR β = L_{I⊗I} ◁ refbR β`). -/
theorem lHatBR_eq_lHatRI : lHatBR β = lHatRI := by
  unfold lHatBR lHatRI relClass
  congr 1
  ext
  have hN := DualPair.lunitNat_natural (B := B) (refbR β).hom
  simp only [refUbRL, refUbR, refLbR, refURL, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_hom,
    Iso.refl_hom, Category.comp_id, Category.assoc, tensorLeftIso₁₁_inv]
  rw [← hN, comp_whiskerRight]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
  simp only [Category.assoc]
  rw [map₂_left_inv_hom (refbR β), Category.comp_id]

/-- **`rHatBL β = rHatRI`** (the mirror, with `runitNat_natural` at `refbL β : b ⊙ L_I ≅ R_I`). -/
theorem rHatBL_eq_rHatRI : rHatBL β = rHatRI := by
  unfold rHatBL rHatRI relClass
  congr 1
  ext
  have hN := runitNat_natural (B := B) (refbL β).hom
  simp only [refbLUR, refbLU, refRbL, refRUR, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_hom,
    Iso.refl_hom, Category.comp_id, tensorRightIso₁₁_inv]
  rw [← hN, comp_whiskerRight]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
  simp only [Category.assoc]
  rw [map₂_right_inv_hom (refbL β), Category.comp_id]

end Composite

/-! ### `rHatBInv β = lHatBInv β = 0` directly (the same naturality at `braidInvTriv β : b• ≅ 𝟙`), and the (ii)-mismatch classes vanish -/

section BraidInv
variable (β : braid (unitObj B) (unitObj B) ≅ 𝟙 (unitObj B ⊗ unitObj B))

/-- The loop of `R_{b•}` against `refbInvUR β = ctxD3 β`, `refRbInv β` is the identity (`runitNat_natural` at `braidInvTriv β`). -/
theorem rbInv_loop_eq_refl : (refbInvUR β).symm ≪≫ runitNat (braidInv I I) ≪≫ refRbInv β = Iso.refl (runit (I ⊗ I)) := by
  ext
  have hn := runitNat_natural (B := B) (braidInvTriv β).hom
  rw [runitNat_id] at hn
  simp only [unitSwapIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_inv,
    Bicategory.whiskerLeft_id, Category.comp_id] at hn
  have ht : (trivbInvU β).inv = ((tensorFun B).mapId (I ⊗ I, I)).inv ≫ (tensorFun B).map₂ ((braidInvTriv β).inv ×ₘ 𝟙 (𝟙 I)) := rfl
  simp only [refbInvUR, ctxD3, refRbInv, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_hom, Iso.refl_hom,
    Category.assoc]
  rw [ht, ← Category.assoc (runitNat (braidInv I I)).hom (runit (I ⊗ I) ◁ (braidInvTriv β).hom), ← hn, comp_whiskerRight]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
  simp only [Category.assoc]
  rw [map₂_right_inv_hom_assoc (braidInvTriv β), Iso.inv_hom_id, id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc, Iso.inv_hom_id]

/-- **`rHatBInv β = 0`.** -/
theorem rHatBInv_eq_refl : rHatBInv β = Iso.refl _ := by
  unfold rHatBInv relClass
  rw [rbInv_loop_eq_refl, autClass_refl]

/-- The mirror loop for `L_{b•}`. -/
theorem lbInv_loop_eq_refl : (refUbInvL β).symm ≪≫ lunitNat (braidInv I I) ≪≫ refLbInv β = Iso.refl (lunit (I ⊗ I)) := by
  ext
  have hn := DualPair.lunitNat_natural (B := B) (braidInvTriv β).hom
  rw [lunitNat_id] at hn
  simp only [unitSwapIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_inv,
    Bicategory.whiskerLeft_id, Category.comp_id] at hn
  have ht : (trivUbInv β).inv = ((tensorFun B).mapId (I, I ⊗ I)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ (braidInvTriv β).inv) := rfl
  simp only [refUbInvL, ctxC3, refLbInv, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_hom, Iso.refl_hom,
    Category.assoc]
  rw [ht, ← Category.assoc (lunitNat (braidInv I I)).hom (lunit (I ⊗ I) ◁ (braidInvTriv β).hom), ← hn, comp_whiskerRight]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
  simp only [Category.assoc]
  rw [map₂_left_inv_hom_assoc (braidInvTriv β), Iso.inv_hom_id, id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc, Iso.inv_hom_id]

/-- **`lHatBInv β = 0`.** -/
theorem lHatBInv_eq_refl : lHatBInv β = Iso.refl _ := by
  unfold lHatBInv relClass
  rw [lbInv_loop_eq_refl, autClass_refl]

/-- Cross-check of the vmate route of `UnitResidualOpenings`: the (ii)-mismatch classes vanish, `mRBI β = 0`, `mLBI β = 0`. -/
theorem mRBI_eq_refl : mRBI β = Iso.refl _ := by
  have h := rHatBInv_eq β
  rw [rHatBInv_eq_refl, rHatB_eq_refl, Iso.refl_symm, Iso.refl_trans] at h
  exact h.symm

theorem mLBI_eq_refl : mLBI β = Iso.refl _ := by
  have h := lHatBInv_eq β
  rw [lHatBInv_eq_refl, lHatB_eq_refl, Iso.refl_symm, Iso.refl_trans] at h
  exact h.symm

end BraidInv

/-! ### `chiHat' β = 0`: the tensorator at `(b, L_I)` — the pseudofunctor axioms of `− ⊗ I` plus T2(I) (`θ₂ = υ ⊗ U`) -/

section ChiR
variable (β : braid (unitObj B) (unitObj B) ≅ 𝟙 (unitObj B ⊗ unitObj B))

/-- The pseudofunctor part: the loop of `χ'` against `refbL β ⊗ U` and `trivbU β ▷ _ ; λ_` is `υ⁻¹ ⊗ U`. -/
theorem chiR_pf :
    (tensorRightIso₁₁ (refbL β) I).symm ≪≫ braidUnitZetaChi I ≪≫
        (whiskerRightIso (Shuffle22.trivbU β) (lunit I ⊗ₘ 𝟙 I) ≪≫ λ_ (lunit I ⊗ₘ 𝟙 I)) =
      tensorRightIso₁₁ unitorsAgreeIso.symm I := by
  ext
  have e2 : (Shuffle22.trivbU β).hom = (tensorRight I).map₂ β.hom ≫ ((tensorRight I).mapId (I ⊗ I)).hom := by
    rw [tensorRight_mapId]; rfl
  have hw : ((tensorRight I).mapComp (braid I I) (lunit I)).hom ≫ (tensorRight I).map₂ β.hom ▷ (tensorRight I).map (lunit I) =
      (tensorRight I).map₂ (β.hom ▷ lunit I) ≫ ((tensorRight I).mapComp (𝟙 (I ⊗ I)) (lunit I)).hom := by
    rw [Pseudofunctor.map₂_whisker_right]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hu : ((tensorRight I).mapComp (𝟙 (I ⊗ I)) (lunit I)).hom ≫ ((tensorRight I).mapId (I ⊗ I)).hom ▷ (tensorRight I).map (lunit I) ≫
      (λ_ ((tensorRight I).map (lunit I))).hom = (tensorRight I).map₂ (λ_ (lunit I)).hom :=
    ((tensorRight I).map₂_left_unitor (lunit I)).symm
  have hb : (refbL β).inv ≫ (β.hom ▷ lunit I ≫ (λ_ (lunit I)).hom) = unitorsAgreeIso.inv := by
    rw [← Iso.inv_hom_id_assoc (refbL β) unitorsAgreeIso.inv]
    congr 1
    simp only [refbL, refLI, Iso.trans_hom, whiskerRightIso_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, tensorRightIso₁₁_inv, tensorRightIso₁₁_hom]
  rw [e2]
  change (tensorRight I).map₂ (refbL β).inv ≫ ((tensorRight I).mapComp (braid I I) (lunit I)).hom ≫
    (((tensorRight I).map₂ β.hom ≫ ((tensorRight I).mapId (I ⊗ I)).hom) ▷ (tensorRight I).map (lunit I) ≫
      (λ_ ((tensorRight I).map (lunit I))).hom) = (tensorRight I).map₂ unitorsAgreeIso.inv
  rw [comp_whiskerRight, Category.assoc, ← Category.assoc (((tensorRight I).mapComp (braid I I) (lunit I)).hom), hw, Category.assoc, hu,
    ← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp, hb]

/-- The monoidal part: `refRU⁻¹ ; (υ⁻¹ ⊗ U) ; refLU = 𝟙` — T2(I) (`map₂_unitorsAgree_eq_unitorsAgreeStep₂_hom`, BU's parent-clean `UnitorsAgreeStep2Lean`: `θ₂ = υ ⊗ U`) against the definition of `θ₂` and the
routes `assocTensorLunit = a ◁ (U ⊗ υ) ; ρ⁻¹`, `Ω_I = ρ ; a ◁ (U ⊗ υ⁻¹) ; a ◁ θ₁`. -/
theorem unit_loop_T2 : refRU.symm ≪≫ tensorRightIso₁₁ unitorsAgreeIso.symm I ≪≫ refLU = Iso.refl (runit (I ⊗ I)) := by
  ext
  have hT2 : (leftTwoUnitor I I).hom =
      (tensorFun B).map₂ (unitorsAgree ×ₘ 𝟙 (𝟙 I)) ≫ (middleTwoUnitor I I).hom ≫ assoc I I I ◁ unitorsAgreeStep₁.hom := by
    have h := (map₂_unitorsAgree_eq_unitorsAgreeStep₂_hom (B := B)).symm
    simp only [unitorsAgreeStep₂, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom] at h
    rw [← h]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Bicategory.whiskerLeft_inv_hom, Category.comp_id]
  simp only [refRU, refLU, refAUL, refAL, assocTensorLunit, omegaI, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_inv,
    Iso.refl_hom, Iso.symm_inv, Category.assoc, tensorRightIso₁₁_hom, tensorLeftIso₁₁_inv]
  rw [hT2]
  unfold unitorsAgree
  simp only [Category.assoc]
  rw [map₂_right_inv_hom_assoc unitorsAgreeIso, Iso.inv_hom_id_assoc, Bicategory.whiskerLeft_hom_inv_assoc,
    ← Bicategory.whiskerLeft_comp_assoc, map₂_left_inv_hom unitorsAgreeIso, Bicategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id]

/-- **`chiHat' β = 0`.** -/
theorem chiHat'_eq_refl : chiHat' β = Iso.refl _ := by
  unfold chiHat' refbLU refbULU relClass
  rw [← autClass_refl runitIICounit]
  congr 1
  rw [← unit_loop_T2, ← chiR_pf β]
  simp only [Iso.trans_assoc, Iso.trans_symm]

end ChiR

/-! ### The written (M) after the zero-evaluations -/

section Reduced
variable (β : braid (unitObj B) (unitObj B) ≅ 𝟙 (unitObj B ⊗ unitObj B))
  (b₂a : braid (unitObj B ⊗ unitObj B) (unitObj B) ≅ assoc (unitObj B) (unitObj B) (unitObj B))
  (b₂'ā : braid (unitObj B) (unitObj B ⊗ unitObj B) ≅ assocInv (unitObj B) (unitObj B) (unitObj B))

open scoped Cattrace.Bicategory.AutId in
/-- **(W) ⟺ (M) reduced**: after `chiHat = chiHat' = lHatBR = lHatRI = rHatBInv = lHatBInv = lHatLI = thetaHat₃ = 0` and `rHatBL = rHatRI`,
`braidUnitAgreeW B ↔ −tr_a(ŝ) − b̂_{(R_I,U)} + r̂ + tr_a(b̂_{(U,L_I)}) − m = 0`. What remains for C2: `bHatRU`, `bHatUL` (step (iii)), `mStock`
(step (i)), and `rHatOf − trA sHatOf` through (H) (step (vi)). -/
theorem braidUnitAgreeW_iff_M_reduced :
    braidUnitAgreeW B ↔ -trA (sHatOf β b₂a) - bHatRU β b₂a + rHatOf β b₂'ā + trA (bHatUL β b₂'ā) - mStock β b₂a b₂'ā = 0 := by
  rw [braidUnitAgreeW_iff_M_stock β b₂a b₂'ā]
  apply Iff.of_eq
  congr 1
  rw [lHatBR_eq_lHatRI, lHatRI_eq_refl, chiHat_eq_refl, chiHat'_eq_refl, rHatBInv_eq_refl, lHatLI_eq_refl, thetaHat₃_eq_refl,
    rHatBL_eq_rHatRI, lHatBInv_eq_refl]
  simp only [AutId.refl_eq_zero, trA_zero]
  abel

end Reduced

end Cattrace.BraidedMonoidalBicategory
