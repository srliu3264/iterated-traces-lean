import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpOverNestedBrick
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkUnitCarry
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkCarry
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Modif
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Jump
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UpperTriangle
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Unnest
import Cattrace.Bicategory.Monoidal.SlotUnitForms.FuseStages
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkCrossNat
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps

/-! # The sink passes the creation of a pair (part `SlotUnitForms.SinkUnitCarryInv`)

The generic lemmas of the sink brick `g1eRASq21Blk537_sinkJump` of the right identity (`gamma1SlotR_eq_of_bridges`, side A,
slot step 21; G3, holder a547f; pieces by a1c63 = af404 and G1's worker D): the sink `E = a• ⊙ (F ⊗ U_r) ⊙ L_r` on the pair
`(y₁, y₂)` with the strand `r` below passes the creation `R•_r ⊙ (U_r ⊗ S)` of a pair `S : I ⟶ z₁ ⊗ z₂` on `r`'s right in two
ways, which agree:

* **(U-sink•)**, the fourth unit-rest carry (`srcBottomPast_runitInv`: source/`R•`, UnitCarry; `sinkBottomPast_runit`: sink/`R`,
  SinkUnitCarry): `sj_sinkBottomPast_runitInv_eq_vmate` — the carry of a sink past `R•_r` is the vertical mate of its carry
  past `R_r` (the sink twin of `UnitLoop.lunitNat_runitInv_eq`); `sj_unitRegroup` (`υ`: `R•_{y₁⊗(y₂⊗r)}` as `U ⊗ (U ⊗ R•_r)`
  followed by the nest, two `runitInvOfTensor`); `sj_vmate_nestRho` (a1c63: the vertical mate of the sink nest's `ρ`-cocycle
  `nestRho` is `υ` read backwards; `fullMate_inv_whiskerRight_counit` level by level, with the helpers
  `sj_runitInvOfTensor_inv_counit`, `sj_map₂_id_prod_compCounit₂`, `sj_tlComp₁₂_runitInvOfTensor_inv_counit`);
  `sj_sinkBottomPast_runitInv_eq`: `sinkBottomPast F R•_r` is the regrouping of the sink on `r ⊗ I`, `υ` and the naturality
  of `R•` at the sink; `sj_sinkBottomPast_runitInv_isModif`, its modification form.
* **(a3)** `sj_srcTopBlock₃_eq` (G1's D): the block regroup `srcTopBlock₃` (JumpOverNestedBrick) is the tensorator, the two
  `κ⁻` squares of the creation's `a•`-letters at `S` (`whiskerNatLeft (𝟙 y₁) (slotKappaInv y₂ r S)`, `slotKappaInv y₁ (y₂ ⊗ r) S`)
  and `υ` read backwards; `sj_assocInvNat_mapId` (the unit constraint moved across the outer `κ⁻`).
* **(a)** `sj_sinkPassCreation`: `compNat (runitInvNaturality E) (blockInterchange E S)⁻¹` conjugated by `srcTopBlock₃` equals
  `(sinkBottomPast F (R• ⊙ (U ⊗ S)))⁻¹` followed by `sinkRegroup F r Z` — from `sinkBottomPast_comp`, (U-sink•) and
  `sinkRegroup_isModif_rest` pasted by `IsModif.squarePaste`, (a3), and one interchange (the unit regroup past the
  interchange cell). Helpers `sj_compNat_inv` (the inverse of a pasting; `compNat` is defined through `≪⊗≫`, whose coherence
  `simp` cannot unfold — use `compNat_hom` and this), `sj_bicategoricalIsoComp_hom`.

Consumer: `g1eRASq21Blk537_sinkJump` (Blk537Helpers, G4's tree): from `jumpOverTop_isModif` (JumpOverNat2) at the sink and
`g1eRASq21Blk537_jumpBlock`, by (a) and the unfolding of `sinkAcrossZ₀'`.

**Sorries.** None. Axioms `propext, Classical.choice, Quot.sound` throughout. -/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace.MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
noncomputable section

set_option maxHeartbeats 1000000 in
/-- **The carry of a sink past `R•_r` is the vertical mate of its carry past `R_r`** (along `U ⊗ (U ⊗ R_r) ⊣ U ⊗ (U ⊗ R•_r)`
and `R_r ⊣ R•_r`): `sinkBottomPast_natural_right` at the counit of `R`, `sinkBottomPast_comp`, `sinkBottomPast_id`, the
right triangle of `R`. The sink twin of `UnitLoop.lunitNat_runitInv_eq`. -/
theorem sj_sinkBottomPast_runitInv_eq_vmate {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (r : B) :
    sinkBottomPast F (runitInv r) =
      vmate (whiskerLeftEquivCounit y₁ (whiskerLeftEquivCounit y₂ (runitCounit r))) (runitUnit r)
        (sinkBottomPast F (runit r)) := by
  have hn := sinkBottomPast_natural_right F (runitCounit r).hom
  rw [sinkBottomPast_comp, sinkBottomPast_id] at hn
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, squarePaste_hom, Category.assoc] at hn
  have hT : runitInv r ◁ (runitUnit r).hom ⊗≫ (runitCounit r).hom ▷ runitInv r =
      (ρ_ (runitInv r)).hom ≫ (λ_ (runitInv r)).inv :=
    ((runitEquiv B).app r).right_triangle_hom
  apply eq_vmate_of_whiskerRight _ _ (runitCounit r) hT
  simp only [whiskerLeftEquivCounit, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    comp_whiskerRight, Category.assoc]
  have h2 := congrArg (fun z => (α_ _ _ _).hom ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ runitInv r)) ◁ (sinkBottomPast F (runit r)).inv ≫
    (α_ _ _ _).inv ≫ (tlComp₂₁ y₁ (tensorLeftComp y₂ (runitInv r) (runit r))).hom ▷
      (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) ≫ z) hn
  simp only [hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc, Iso.hom_inv_id_assoc] at h2
  rw [← h2]
  simp only [tlComp₂₁, tlWhisk, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    comp_whiskerRight, Category.assoc]
  repeat rw [BraidedMonoidalBicategory.map₂_id_prod_comp]
  simp only [comp_whiskerRight, Category.assoc]
/-- The unit regroup `υ : R•_{y₁⊗(y₂⊗r)} ≅ (U ⊗ (U ⊗ R•_r)) ⊙ a• ⊙ a•` (`runitInvOfTensor` twice). -/
noncomputable def sj_unitRegroup (y₁ y₂ r : B) :
    runitInv (y₁ ⊗ (y₂ ⊗ r)) ≅
      (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ runitInv r)) ≫ ((𝟙 y₁ ⊗ₘ assocInv y₂ r (unitObj B)) ≫ assocInv y₁ (y₂ ⊗ r) (unitObj B)) :=
  runitInvOfTensor y₁ (y₂ ⊗ r) ≪≫ whiskerRightIso (tlComp₁₂ y₁ (runitInvOfTensor y₂ r)) _ ≪≫ α_ _ _ _

/-- `ρ•_{Y,W} = runitInvOfTensor Y W` read backwards and closed by the counit of `R_{Y⊗W}` is `ρ_{Y,W}` closed by the counit of
the composite `a_{Y,W,I} ⊙ (U_Y ⊗ R_W)` (`fullMate_inv_whiskerRight_counit`, with the left triangle of the composite from
`compUnit₂_left_triangle`, the triangle of `a` and `whiskerLeftEquiv_left_triangle` of `U_Y ⊗ R_W`). -/
theorem sj_runitInvOfTensor_inv_counit (Y W : B) :
    (runitInvOfTensor Y W).inv ▷ runit (Y ⊗ W) ≫ (runitCounit (Y ⊗ W)).hom =
      ((𝟙 Y ⊗ₘ runitInv W) ≫ assocInv Y W (unitObj B)) ◁ (rightTwoUnitor Y W).hom ≫
        (compCounit₂ (assocCounit Y W (unitObj B)) (whiskerLeftEquivCounit Y (runitCounit W))).hom := by
  have h := compUnit₂_left_triangle (assocUnit Y W (unitObj B)) (assocCounit Y W (unitObj B))
    (whiskerLeftEquivUnit Y (runitUnit W)) (whiskerLeftEquivCounit Y (runitCounit W))
    ((assocEquiv B).app (Y, W, unitObj B)).adj.left_triangle_explicit
    (whiskerLeftEquiv_left_triangle Y (runitUnit W) (runitCounit W) (runit_left_triangle W))
  refine fullMate_inv_whiskerRight_counit _ _ _ ?_ (rightTwoUnitor Y W).symm
  simp only [bicategoricalComp, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, Iso.trans_hom, whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight, Category.comp_id]
  exact h

/-- `U_W ⊗ −` on the counit of a composite adjoint equivalence: the counit of the composite of the whiskered equivalences
(`compCounit₂` of the two `whiskerLeftEquivCounit`s), with the tensorators and the unit constraint. -/
theorem sj_map₂_id_prod_compCounit₂ (W : B) {a b c : B} {s₁ : a ⟶ b} {t₁ : b ⟶ a} {s₂ : b ⟶ c} {t₂ : c ⟶ b}
    (ε₁ : t₁ ≫ s₁ ≅ 𝟙 b) (ε₂ : t₂ ≫ s₂ ≅ 𝟙 c) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (compCounit₂ ε₁ ε₂).hom) =
      (tensorLeftComp W (t₂ ≫ t₁) (s₁ ≫ s₂)).inv ≫ (tensorLeftComp W t₂ t₁).inv ▷ (𝟙 W ⊗ₘ (s₁ ≫ s₂)) ≫
        ((𝟙 W ⊗ₘ t₂) ≫ (𝟙 W ⊗ₘ t₁)) ◁ (tensorLeftComp W s₁ s₂).inv ≫
        (compCounit₂ (whiskerLeftEquivCounit W ε₁) (whiskerLeftEquivCounit W ε₂)).hom ≫
        ((tensorFun B).mapId (W, c)).inv := by
  have e1 : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ ε₁.hom) =
      (tensorLeftComp W t₁ s₁).inv ≫ (whiskerLeftEquivCounit W ε₁).hom ≫ ((tensorFun B).mapId (W, b)).inv := by
    simp [whiskerLeftEquivCounit]
  have e2 : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ ε₂.hom) =
      (tensorLeftComp W t₂ s₂).inv ≫ (whiskerLeftEquivCounit W ε₂).hom ≫ ((tensorFun B).mapId (W, c)).inv := by
    simp [whiskerLeftEquivCounit]
  have e3 : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (λ_ s₂).hom) =
      (tensorLeftComp W (𝟙 b) s₂).inv ≫ ((tensorFun B).mapId (W, b)).hom ▷ (𝟙 W ⊗ₘ s₂) ≫ (λ_ (𝟙 W ⊗ₘ s₂)).hom := by
    have h := tensorLeftMerge_id_left (B := B) s₂ W
    rw [tensorLeftMerge_eq_tensorLeftComp_hom] at h
    rw [← h, Iso.inv_hom_id_assoc]
  have hc : (compCounit₂ ε₁ ε₂).hom =
      (α_ t₂ t₁ (s₁ ≫ s₂)).hom ≫ t₂ ◁ ((α_ t₁ s₁ s₂).inv ≫ ε₁.hom ▷ s₂ ≫ (λ_ s₂).hom) ≫ ε₂.hom := by
    simp [compCounit₂]
  rw [hc, BraidedMonoidalBicategory.map₂_id_prod_comp, BraidedMonoidalBicategory.map₂_id_prod_comp,
    BraidedMonoidalBicategory.map₂_id_prod_associator_hom, BraidedMonoidalBicategory.map₂_id_prod_whiskerLeft,
    BraidedMonoidalBicategory.map₂_id_prod_comp, BraidedMonoidalBicategory.map₂_id_prod_comp,
    BraidedMonoidalBicategory.map₂_id_prod_associator_inv, BraidedMonoidalBicategory.map₂_id_prod_whiskerRight, e1, e2, e3]
  simp only [compCounit₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight_assoc,
    inv_hom_whiskerRight_assoc]
  bicategory

/-- `tlComp₁₂ y₁ (ρ•_{y₂,r})` read backwards, whiskered by `U_{y₁} ⊗ R_{y₂⊗r}` and closed by the whiskered counit of `R_{y₂⊗r}`,
is `U_{y₁} ⊗ ρ_{y₂,r}` (with the tensorator) closed by the counit of the composite `(U ⊗ a_{y₂,r,I}) ⊙ (U ⊗ (U ⊗ R_r))`: the
de-mated `ρ•_{y₂,r}` (`sj_runitInvOfTensor_inv_counit`) carried through `U_{y₁} ⊗ −` (`map₂_id_prod_whiskerRight`,
`map₂_id_prod_comp`, `map₂_id_prod_whiskerLeft`, `sj_map₂_id_prod_compCounit₂`, one exchange). -/
theorem sj_tlComp₁₂_runitInvOfTensor_inv_counit (y₁ y₂ r : B) :
    (tlComp₁₂ y₁ (runitInvOfTensor y₂ r)).inv ▷ (𝟙 y₁ ⊗ₘ runit (y₂ ⊗ r)) ≫
        (whiskerLeftEquivCounit y₁ (runitCounit (y₂ ⊗ r))).hom =
      ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ runitInv r)) ≫ (𝟙 y₁ ⊗ₘ assocInv y₂ r (unitObj B))) ◁
          ((tlWhisk y₁ (rightTwoUnitor y₂ r)).hom ≫
            (tensorLeftComp y₁ (assoc y₂ r (unitObj B)) (𝟙 y₂ ⊗ₘ runit r)).inv) ≫
        (compCounit₂ (whiskerLeftEquivCounit y₁ (assocCounit y₂ r (unitObj B)))
          (whiskerLeftEquivCounit y₁ (whiskerLeftEquivCounit y₂ (runitCounit r)))).hom := by
  have hi : (tlComp₁₂ y₁ (runitInvOfTensor y₂ r)).inv =
      (tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ runitInv r) (assocInv y₂ r (unitObj B))).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ (runitInvOfTensor y₂ r).inv) := by
    simp [tlComp₁₂, tlWhisk]
  have hc : (whiskerLeftEquivCounit y₁ (runitCounit (y₂ ⊗ r))).hom =
      (tensorLeftComp y₁ (runitInv (y₂ ⊗ r)) (runit (y₂ ⊗ r))).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ (runitCounit (y₂ ⊗ r)).hom) ≫ ((tensorFun B).mapId (y₁, y₂ ⊗ r)).hom := by
    simp [whiskerLeftEquivCounit]
  have hw : (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ (runitInvOfTensor y₂ r).inv) ▷ (𝟙 y₁ ⊗ₘ runit (y₂ ⊗ r)) =
      (tensorLeftComp y₁ ((𝟙 y₂ ⊗ₘ runitInv r) ≫ assocInv y₂ r (unitObj B)) (runit (y₂ ⊗ r))).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ ((runitInvOfTensor y₂ r).inv ▷ runit (y₂ ⊗ r))) ≫
        (tensorLeftComp y₁ (runitInv (y₂ ⊗ r)) (runit (y₂ ⊗ r))).inv := by
    rw [BraidedMonoidalBicategory.map₂_id_prod_whiskerRight]
    simp
  have hm := (BraidedMonoidalBicategory.map₂_id_prod_comp y₁ ((runitInvOfTensor y₂ r).inv ▷ runit (y₂ ⊗ r))
    (runitCounit (y₂ ⊗ r)).hom).symm
  rw [hi, hc, comp_whiskerRight, Category.assoc, hw]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% hm, sj_runitInvOfTensor_inv_counit, BraidedMonoidalBicategory.map₂_id_prod_comp,
    BraidedMonoidalBicategory.map₂_id_prod_whiskerLeft, sj_map₂_id_prod_compCounit₂]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← whisker_exchange_assoc, hom_inv_whiskerRight_assoc]
  simp only [whiskerLeft_comp, tlWhisk, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc]

/-- The vertical mate of the sink nest's `ρ`-cocycle `nestRho` is the unit regroup `υ` read backwards. -/
theorem sj_vmate_nestRho (y₁ y₂ r : B) :
    vmate (whiskerLeftEquivCounit y₁ (whiskerLeftEquivCounit y₂ (runitCounit r))) (runitUnit (y₁ ⊗ (y₂ ⊗ r)))
        (nestRho y₁ y₂ r) =
      (sj_unitRegroup y₁ y₂ r).symm ≪≫ (λ_ _).symm := by
  have hT : runitInv (y₁ ⊗ (y₂ ⊗ r)) ◁ (runitUnit (y₁ ⊗ (y₂ ⊗ r))).hom ⊗≫
      (runitCounit (y₁ ⊗ (y₂ ⊗ r))).hom ▷ runitInv (y₁ ⊗ (y₂ ⊗ r)) =
      (ρ_ (runitInv (y₁ ⊗ (y₂ ⊗ r)))).hom ≫ (λ_ (runitInv (y₁ ⊗ (y₂ ⊗ r)))).inv :=
    ((runitEquiv B).app (y₁ ⊗ (y₂ ⊗ r))).right_triangle_hom
  have hN : (nestCounitInv y₁ y₂ r).inv =
      (compCounit₂ (assocCounit y₁ (y₂ ⊗ r) (unitObj B)) (whiskerLeftEquivCounit y₁ (assocCounit y₂ r (unitObj B)))).hom := by
    rw [← Iso.symm_hom, nestCounitInv_symm_eq]
  symm
  apply eq_vmate_of_whiskerRight _ _ (runitCounit (y₁ ⊗ (y₂ ⊗ r))) hT
  calc _ = 𝟙 (((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ runitInv r)) ≫ (𝟙 y₁ ⊗ₘ assocInv y₂ r (unitObj B)) ≫ assocInv y₁ (y₂ ⊗ r) (unitObj B)) ≫
            runit (y₁ ⊗ (y₂ ⊗ r))) ⊗≫
          ((tlComp₁₂ y₁ (runitInvOfTensor y₂ r)).inv ▷ assocInv y₁ (y₂ ⊗ r) (unitObj B)) ▷ runit (y₁ ⊗ (y₂ ⊗ r)) ⊗≫
          ((runitInvOfTensor y₁ (y₂ ⊗ r)).inv ▷ runit (y₁ ⊗ (y₂ ⊗ r)) ≫ (runitCounit (y₁ ⊗ (y₂ ⊗ r))).hom) ⊗≫
          𝟙 (𝟙 (y₁ ⊗ (y₂ ⊗ r)) ≫ 𝟙 (y₁ ⊗ (y₂ ⊗ r))) := by
        simp only [sj_unitRegroup, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerRightIso_inv, Category.assoc,
          comp_whiskerRight]
        bicategory
    _ = 𝟙 (((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ runitInv r)) ≫ (𝟙 y₁ ⊗ₘ assocInv y₂ r (unitObj B)) ≫ assocInv y₁ (y₂ ⊗ r) (unitObj B)) ≫
            runit (y₁ ⊗ (y₂ ⊗ r))) ⊗≫
          ((tlComp₁₂ y₁ (runitInvOfTensor y₂ r)).inv ▷ assocInv y₁ (y₂ ⊗ r) (unitObj B)) ▷ runit (y₁ ⊗ (y₂ ⊗ r)) ⊗≫
          (((𝟙 y₁ ⊗ₘ runitInv (y₂ ⊗ r)) ≫ assocInv y₁ (y₂ ⊗ r) (unitObj B)) ◁ (rightTwoUnitor y₁ (y₂ ⊗ r)).hom ≫
            (compCounit₂ (assocCounit y₁ (y₂ ⊗ r) (unitObj B)) (whiskerLeftEquivCounit y₁ (runitCounit (y₂ ⊗ r)))).hom) ⊗≫
          𝟙 (𝟙 (y₁ ⊗ (y₂ ⊗ r)) ≫ 𝟙 (y₁ ⊗ (y₂ ⊗ r))) := by
        rw [sj_runitInvOfTensor_inv_counit]
    -- the regroup `tlComp₁₂` slides past `ρ_{y₁,y₂⊗r}` and the counit of `a_{y₁,y₂⊗r,I}`
    _ = 𝟙 (((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ runitInv r)) ≫ (𝟙 y₁ ⊗ₘ assocInv y₂ r (unitObj B)) ≫ assocInv y₁ (y₂ ⊗ r) (unitObj B)) ≫
            runit (y₁ ⊗ (y₂ ⊗ r))) ⊗≫
          ((tlComp₁₂ y₁ (runitInvOfTensor y₂ r)).inv ▷ (assocInv y₁ (y₂ ⊗ r) (unitObj B) ≫ runit (y₁ ⊗ (y₂ ⊗ r))) ≫
            (𝟙 y₁ ⊗ₘ runitInv (y₂ ⊗ r)) ◁
              (assocInv y₁ (y₂ ⊗ r) (unitObj B) ◁ (rightTwoUnitor y₁ (y₂ ⊗ r)).hom ≫ (α_ _ _ _).inv ≫
                (assocCounit y₁ (y₂ ⊗ r) (unitObj B)).hom ▷ (𝟙 y₁ ⊗ₘ runit (y₂ ⊗ r)) ≫
                (λ_ (𝟙 y₁ ⊗ₘ runit (y₂ ⊗ r))).hom)) ⊗≫
          (whiskerLeftEquivCounit y₁ (runitCounit (y₂ ⊗ r))).hom ⊗≫
          𝟙 (𝟙 (y₁ ⊗ (y₂ ⊗ r)) ≫ 𝟙 (y₁ ⊗ (y₂ ⊗ r))) := by
        simp only [compCounit₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 (((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ runitInv r)) ≫ (𝟙 y₁ ⊗ₘ assocInv y₂ r (unitObj B)) ≫ assocInv y₁ (y₂ ⊗ r) (unitObj B)) ≫
            runit (y₁ ⊗ (y₂ ⊗ r))) ⊗≫
          (((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ runitInv r)) ≫ (𝟙 y₁ ⊗ₘ assocInv y₂ r (unitObj B))) ◁
              (assocInv y₁ (y₂ ⊗ r) (unitObj B) ◁ (rightTwoUnitor y₁ (y₂ ⊗ r)).hom ≫ (α_ _ _ _).inv ≫
                (assocCounit y₁ (y₂ ⊗ r) (unitObj B)).hom ▷ (𝟙 y₁ ⊗ₘ runit (y₂ ⊗ r)) ≫
                (λ_ (𝟙 y₁ ⊗ₘ runit (y₂ ⊗ r))).hom) ≫
            (tlComp₁₂ y₁ (runitInvOfTensor y₂ r)).inv ▷ (𝟙 y₁ ⊗ₘ runit (y₂ ⊗ r))) ⊗≫
          (whiskerLeftEquivCounit y₁ (runitCounit (y₂ ⊗ r))).hom ⊗≫
          𝟙 (𝟙 (y₁ ⊗ (y₂ ⊗ r)) ≫ 𝟙 (y₁ ⊗ (y₂ ⊗ r))) := by
        rw [← whisker_exchange]
    _ = 𝟙 (((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ runitInv r)) ≫ (𝟙 y₁ ⊗ₘ assocInv y₂ r (unitObj B)) ≫ assocInv y₁ (y₂ ⊗ r) (unitObj B)) ≫
            runit (y₁ ⊗ (y₂ ⊗ r))) ⊗≫
          ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ runitInv r)) ≫ (𝟙 y₁ ⊗ₘ assocInv y₂ r (unitObj B))) ◁
            (assocInv y₁ (y₂ ⊗ r) (unitObj B) ◁ (rightTwoUnitor y₁ (y₂ ⊗ r)).hom ≫ (α_ _ _ _).inv ≫
              (assocCounit y₁ (y₂ ⊗ r) (unitObj B)).hom ▷ (𝟙 y₁ ⊗ₘ runit (y₂ ⊗ r)) ≫
              (λ_ (𝟙 y₁ ⊗ₘ runit (y₂ ⊗ r))).hom) ⊗≫
          ((tlComp₁₂ y₁ (runitInvOfTensor y₂ r)).inv ▷ (𝟙 y₁ ⊗ₘ runit (y₂ ⊗ r)) ≫
            (whiskerLeftEquivCounit y₁ (runitCounit (y₂ ⊗ r))).hom) ⊗≫
          𝟙 (𝟙 (y₁ ⊗ (y₂ ⊗ r)) ≫ 𝟙 (y₁ ⊗ (y₂ ⊗ r))) := by
        bicategory
    _ = 𝟙 (((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ runitInv r)) ≫ (𝟙 y₁ ⊗ₘ assocInv y₂ r (unitObj B)) ≫ assocInv y₁ (y₂ ⊗ r) (unitObj B)) ≫
            runit (y₁ ⊗ (y₂ ⊗ r))) ⊗≫
          ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ runitInv r)) ≫ (𝟙 y₁ ⊗ₘ assocInv y₂ r (unitObj B))) ◁
            (assocInv y₁ (y₂ ⊗ r) (unitObj B) ◁ (rightTwoUnitor y₁ (y₂ ⊗ r)).hom ≫ (α_ _ _ _).inv ≫
              (assocCounit y₁ (y₂ ⊗ r) (unitObj B)).hom ▷ (𝟙 y₁ ⊗ₘ runit (y₂ ⊗ r)) ≫
              (λ_ (𝟙 y₁ ⊗ₘ runit (y₂ ⊗ r))).hom) ⊗≫
          (((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ runitInv r)) ≫ (𝟙 y₁ ⊗ₘ assocInv y₂ r (unitObj B))) ◁
              ((tlWhisk y₁ (rightTwoUnitor y₂ r)).hom ≫
                (tensorLeftComp y₁ (assoc y₂ r (unitObj B)) (𝟙 y₂ ⊗ₘ runit r)).inv) ≫
            (compCounit₂ (whiskerLeftEquivCounit y₁ (assocCounit y₂ r (unitObj B)))
              (whiskerLeftEquivCounit y₁ (whiskerLeftEquivCounit y₂ (runitCounit r)))).hom) ⊗≫
          𝟙 (𝟙 (y₁ ⊗ (y₂ ⊗ r)) ≫ 𝟙 (y₁ ⊗ (y₂ ⊗ r))) := by
        rw [sj_tlComp₁₂_runitInvOfTensor_inv_counit]
    -- `U ⊗ ρ_{y₂,r}` (with the tensorator) slides back past the counit of `a_{y₁,y₂⊗r,I}`
    _ = 𝟙 (((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ runitInv r)) ≫ (𝟙 y₁ ⊗ₘ assocInv y₂ r (unitObj B)) ≫ assocInv y₁ (y₂ ⊗ r) (unitObj B)) ≫
            runit (y₁ ⊗ (y₂ ⊗ r))) ⊗≫
          ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ runitInv r)) ≫ (𝟙 y₁ ⊗ₘ assocInv y₂ r (unitObj B))) ◁
            assocInv y₁ (y₂ ⊗ r) (unitObj B) ◁ (rightTwoUnitor y₁ (y₂ ⊗ r)).hom ⊗≫
          ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ runitInv r)) ≫ (𝟙 y₁ ⊗ₘ assocInv y₂ r (unitObj B))) ◁
            ((assocCounit y₁ (y₂ ⊗ r) (unitObj B)).hom ▷ (𝟙 y₁ ⊗ₘ runit (y₂ ⊗ r)) ≫
              𝟙 (y₁ ⊗ ((y₂ ⊗ r) ⊗ unitObj B)) ◁ ((tlWhisk y₁ (rightTwoUnitor y₂ r)).hom ≫
                (tensorLeftComp y₁ (assoc y₂ r (unitObj B)) (𝟙 y₂ ⊗ₘ runit r)).inv)) ⊗≫
          (compCounit₂ (whiskerLeftEquivCounit y₁ (assocCounit y₂ r (unitObj B)))
            (whiskerLeftEquivCounit y₁ (whiskerLeftEquivCounit y₂ (runitCounit r)))).hom ⊗≫
          𝟙 (𝟙 (y₁ ⊗ (y₂ ⊗ r)) ≫ 𝟙 (y₁ ⊗ (y₂ ⊗ r))) := by
        bicategory
    _ = 𝟙 (((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ runitInv r)) ≫ (𝟙 y₁ ⊗ₘ assocInv y₂ r (unitObj B)) ≫ assocInv y₁ (y₂ ⊗ r) (unitObj B)) ≫
            runit (y₁ ⊗ (y₂ ⊗ r))) ⊗≫
          ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ runitInv r)) ≫ (𝟙 y₁ ⊗ₘ assocInv y₂ r (unitObj B))) ◁
            assocInv y₁ (y₂ ⊗ r) (unitObj B) ◁ (rightTwoUnitor y₁ (y₂ ⊗ r)).hom ⊗≫
          ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ runitInv r)) ≫ (𝟙 y₁ ⊗ₘ assocInv y₂ r (unitObj B))) ◁
            ((assocInv y₁ (y₂ ⊗ r) (unitObj B) ≫ assoc y₁ (y₂ ⊗ r) (unitObj B)) ◁
                ((tlWhisk y₁ (rightTwoUnitor y₂ r)).hom ≫
                  (tensorLeftComp y₁ (assoc y₂ r (unitObj B)) (𝟙 y₂ ⊗ₘ runit r)).inv) ≫
              (assocCounit y₁ (y₂ ⊗ r) (unitObj B)).hom ▷
                ((𝟙 y₁ ⊗ₘ assoc y₂ r (unitObj B)) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ runit r)))) ⊗≫
          (compCounit₂ (whiskerLeftEquivCounit y₁ (assocCounit y₂ r (unitObj B)))
            (whiskerLeftEquivCounit y₁ (whiskerLeftEquivCounit y₂ (runitCounit r)))).hom ⊗≫
          𝟙 (𝟙 (y₁ ⊗ (y₂ ⊗ r)) ≫ 𝟙 (y₁ ⊗ (y₂ ⊗ r))) := by
        rw [whisker_exchange]
    _ = _ := by
        simp only [nestRho, rhoComp, tensorLeftIso₁₂_eq_tlWhisk, hN, compCounit₂, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
          Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc,
          whiskerLeft_comp, comp_whiskerRight]
        bicategory

set_option maxHeartbeats 1000000 in
/-- **(U-sink•) The carry of a sink past `R•_r`**: the regrouping of the sink on `r ⊗ I`, the unit regroup `υ` and the
naturality of `R•` at the sink (the vertical mate of `sinkBottomPast_runit`). -/
theorem sj_sinkBottomPast_runitInv_eq {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (r : B) :
    sinkBottomPast F (runitInv r) =
      whiskerLeftIso (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ runitInv r)) (sinkRegroup F r (unitObj B)) ≪≫
        compNat ((sj_unitRegroup y₁ y₂ r).symm ≪≫ (λ_ _).symm)
          (runitInvNaturality (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r)).symm ≪≫
        whiskerRightIso (λ_ (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r)) (runitInv r) := by
  have hT : (runitUnit (y₁ ⊗ (y₂ ⊗ r))).hom ▷ runit (y₁ ⊗ (y₂ ⊗ r)) ⊗≫
      runit (y₁ ⊗ (y₂ ⊗ r)) ◁ (runitCounit (y₁ ⊗ (y₂ ⊗ r))).hom =
      (λ_ (runit (y₁ ⊗ (y₂ ⊗ r)))).hom ≫ (ρ_ (runit (y₁ ⊗ (y₂ ⊗ r)))).inv :=
    ((runitEquiv B).app (y₁ ⊗ (y₂ ⊗ r))).left_triangle_hom
  rw [sj_sinkBottomPast_runitInv_eq_vmate, sinkBottomPast_runit, vmate_whiskerLeftIso_trans,
    vmate_trans_whiskerRightIso, vmate_compNat _ _ (runitUnit (y₁ ⊗ (y₂ ⊗ r))) (runitCounit (y₁ ⊗ (y₂ ⊗ r))) hT,
    ← runitInvNaturality_symm_eq_vmate, sj_vmate_nestRho]
  simp only [Iso.symm_symm_eq, Iso.trans_assoc]

end
end Cattrace.MonoidalBicategory

namespace Cattrace.BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

noncomputable section

omit [SymmetricMonoidalBicategory B] in
/-- `(η ≪⊗≫ θ).hom = η.hom ⊗≫ θ.hom`, the coherence kept folded (the unfolded instance is not type-correct at reducible
transparency, which stops `simp`; `bicategory` evaluates `⊗≫` itself). -/
theorem sj_bicategoricalIsoComp_hom {a b : B} {f g h i : a ⟶ b} [BicategoricalCoherence g h] (η : f ≅ g) (θ : h ≅ i) :
    (η ≪⊗≫ θ).hom = η.hom ⊗≫ θ.hom := rfl

/-- The naturality of the `a•` square in its middle 2-cell, at the unit constraint `U_{y₂} ⊗ U_r ≅ U_{y₂⊗r}`. -/
theorem sj_assocInvNat_mapId (y₁ y₂ r : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 y₁)) (tensorIdLeft y₂ r S)))
          (assocInv y₁ (y₂ ⊗ r) (z₁ ⊗ z₂)) ≪≫
        assocInvNat (𝟙 y₁) (𝟙 (y₂ ⊗ r)) S =
      assocInvNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ 𝟙 r) S ≪≫
        whiskerLeftIso (assocInv y₁ (y₂ ⊗ r) (unitObj B))
          ((tensorFun B).map₂Iso (Iso.prod (tlWhisk y₁ ((tensorFun B).mapId (y₂, r))) (Iso.refl S))) := by
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, tensorIdLeft, tlWhisk]
  exact assocInvNat_natural (𝟙 (𝟙 y₁)) ((tensorFun B).mapId (y₂, r)).hom (𝟙 S)

/-- (a3) **`srcTopBlock₃` is the tensorator, the two `κ⁻` squares of the creation's `a•`-letters at `S`, and the unit
regroup**, with the associators. -/
theorem sj_srcTopBlock₃_eq (y₁ y₂ r : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    srcTopBlock₃ y₁ y₂ r S =
      whiskerRightIso (tlComp₂₁ y₁ (tensorLeftComp y₂ (runitInv r) (𝟙 r ⊗ₘ S))).symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (compNat (whiskerNatLeft (𝟙 y₁) (slotKappaInv y₂ r S)) (slotKappaInv y₁ (y₂ ⊗ r) S)) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (sj_unitRegroup y₁ y₂ r).symm _ := by
  simp only [slotKappaInv]
  rw [whiskerNatLeft_whiskerLeftIso, compNat_conj_middle, ← Iso.trans_assoc (whiskerRightIso _ _) (assocInvNat _ _ _),
    sj_assocInvNat_mapId, srcTopBlock₃, tlComp₂₂_eq_whiskerNatLeft]
  ext
  dsimp only [sj_unitRegroup, compNat, tlComp₂₁, tlComp₁₂, tlWhisk, tensorIdLeft, PrelaxFunctor.map₂Iso, Functor.mapIso,
    PrelaxFunctor.mapFunctor, Iso.prod, whiskerLeftIso, whiskerRightIso, Iso.trans, Iso.symm, Iso.refl,
    bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso,
    BicategoricalCoherence.right'_iso, BicategoricalCoherence.tensorRight_iso, BicategoricalCoherence.tensorRight'_iso]
  repeat rw [map₂_id_prod_comp]
  repeat rw [map₂_mkHom_id_id]
  simp only [Category.assoc, Category.id_comp, Category.comp_id, id_whiskerRight, whiskerLeft_comp,
    comp_whiskerRight]
  rw [show (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ (tensorLeftComp y₂ (runitInv r) (𝟙 r ⊗ₘ S)).inv) = (tlWhisk y₁ (tensorLeftComp y₂ (runitInv r) (𝟙 r ⊗ₘ S))).inv from rfl,
    show (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ (runitInvOfTensor y₂ r).inv) = (tlWhisk y₁ (runitInvOfTensor y₂ r)).inv from rfl,
    show (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ ((tensorFun B).mapId (y₂, r)).hom) ×ₘ 𝟙 S) =
      ((tensorFun B).map₂Iso (Iso.prod (tlWhisk y₁ ((tensorFun B).mapId (y₂, r))) (Iso.refl S) :
          ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 r)) ×ₘ S) ≅ ((𝟙 y₁ ⊗ₘ 𝟙 (y₂ ⊗ r)) ×ₘ S))).hom from rfl,
    show (tensorFun B).map₂ (((tensorFun B).mapId (y₁, y₂ ⊗ r)).hom ×ₘ 𝟙 S) = (tensorIdLeft y₁ (y₂ ⊗ r) S).hom from rfl]
  calc _ = (tlWhisk y₁ (tensorLeftComp y₂ (runitInv r) (𝟙 r ⊗ₘ S))).inv ▷ ((𝟙 y₁ ⊗ₘ assocInv y₂ r (z₁ ⊗ z₂)) ≫ assocInv y₁ (y₂ ⊗ r) (z₁ ⊗ z₂)) ⊗≫ (tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ runitInv r) (𝟙 y₂ ⊗ₘ (𝟙 r ⊗ₘ S))).inv ▷ ((𝟙 y₁ ⊗ₘ assocInv y₂ r (z₁ ⊗ z₂)) ≫ assocInv y₁ (y₂ ⊗ r) (z₁ ⊗ z₂)) ⊗≫
        (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ runitInv r)) ◁ ((whiskerNatLeft (𝟙 y₁) (assocInvNat (𝟙 y₂) (𝟙 r) S)).hom ▷ assocInv y₁ (y₂ ⊗ r) (z₁ ⊗ z₂)) ⊗≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ runitInv r)) ◁ ((𝟙 y₁ ⊗ₘ assocInv y₂ r (unitObj B)) ◁ (assocInvNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ 𝟙 r) S).hom) ⊗≫
        (((tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ runitInv r) (assocInv y₂ r (unitObj B))).hom ▷ assocInv y₁ (y₂ ⊗ r) (unitObj B) ≫ (tlWhisk y₁ (runitInvOfTensor y₂ r)).inv ▷ assocInv y₁ (y₂ ⊗ r) (unitObj B) ≫ (runitInvOfTensor y₁ (y₂ ⊗ r)).inv) ▷ ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 r)) ⊗ₘ S) ≫ runitInv (y₁ ⊗ (y₂ ⊗ r)) ◁ (((tensorFun B).map₂Iso (Iso.prod (tlWhisk y₁ ((tensorFun B).mapId (y₂, r))) (Iso.refl S) :
          ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 r)) ×ₘ S) ≅ ((𝟙 y₁ ⊗ₘ 𝟙 (y₂ ⊗ r)) ×ₘ S))).hom ≫ (tensorIdLeft y₁ (y₂ ⊗ r) S).hom)) ⊗≫ 𝟙 (runitInv (y₁ ⊗ (y₂ ⊗ r)) ≫ (𝟙 (y₁ ⊗ (y₂ ⊗ r)) ⊗ₘ S)) := by
        bicategory
    _ = (tlWhisk y₁ (tensorLeftComp y₂ (runitInv r) (𝟙 r ⊗ₘ S))).inv ▷ ((𝟙 y₁ ⊗ₘ assocInv y₂ r (z₁ ⊗ z₂)) ≫ assocInv y₁ (y₂ ⊗ r) (z₁ ⊗ z₂)) ⊗≫ (tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ runitInv r) (𝟙 y₂ ⊗ₘ (𝟙 r ⊗ₘ S))).inv ▷ ((𝟙 y₁ ⊗ₘ assocInv y₂ r (z₁ ⊗ z₂)) ≫ assocInv y₁ (y₂ ⊗ r) (z₁ ⊗ z₂)) ⊗≫
        (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ runitInv r)) ◁ ((whiskerNatLeft (𝟙 y₁) (assocInvNat (𝟙 y₂) (𝟙 r) S)).hom ▷ assocInv y₁ (y₂ ⊗ r) (z₁ ⊗ z₂)) ⊗≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ runitInv r)) ◁ ((𝟙 y₁ ⊗ₘ assocInv y₂ r (unitObj B)) ◁ (assocInvNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ 𝟙 r) S).hom) ⊗≫
        ((((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ runitInv r)) ≫ (𝟙 y₁ ⊗ₘ assocInv y₂ r (unitObj B))) ≫ assocInv y₁ (y₂ ⊗ r) (unitObj B)) ◁ (((tensorFun B).map₂Iso (Iso.prod (tlWhisk y₁ ((tensorFun B).mapId (y₂, r))) (Iso.refl S) :
          ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 r)) ×ₘ S) ≅ ((𝟙 y₁ ⊗ₘ 𝟙 (y₂ ⊗ r)) ×ₘ S))).hom ≫ (tensorIdLeft y₁ (y₂ ⊗ r) S).hom) ≫ ((tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ runitInv r) (assocInv y₂ r (unitObj B))).hom ▷ assocInv y₁ (y₂ ⊗ r) (unitObj B) ≫ (tlWhisk y₁ (runitInvOfTensor y₂ r)).inv ▷ assocInv y₁ (y₂ ⊗ r) (unitObj B) ≫ (runitInvOfTensor y₁ (y₂ ⊗ r)).inv) ▷ (𝟙 (y₁ ⊗ (y₂ ⊗ r)) ⊗ₘ S)) ⊗≫ 𝟙 (runitInv (y₁ ⊗ (y₂ ⊗ r)) ≫ (𝟙 (y₁ ⊗ (y₂ ⊗ r)) ⊗ₘ S)) := by
        rw [← whisker_exchange]
    _ = _ := by bicategory

/-- (a1) as a modification axiom: the carry past `R•_r` against the pasting of the unit regroup and the naturality of `R•`. -/
theorem sj_sinkBottomPast_runitInv_isModif {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (r : B) :
    IsModif (sinkBottomPast F (runitInv r))
      (compNat ((sj_unitRegroup y₁ y₂ r).symm ≪≫ (λ_ _).symm)
          (runitInvNaturality (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r)).symm ≪≫
        whiskerRightIso (λ_ _) (runitInv r))
      (sinkRegroup F r (unitObj B)).hom (𝟙 _) := by
  unfold IsModif
  rw [Cattrace.MonoidalBicategory.sj_sinkBottomPast_runitInv_eq]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, id_whiskerRight, Category.comp_id]

omit [SymmetricMonoidalBicategory B] in
/-- The inverse of a pasting of two squares (`compNat` is defined through `≪⊗≫`, whose coherence `simp` cannot unfold;
`compNat_hom` and this lemma are the two rfl-free forms to use). -/
theorem sj_compNat_inv {P Q R S T U : B} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T} {y₁ : T ⟶ R}
    {t₂ : T ⟶ U} {y : U ⟶ S} (n₁ : x ≫ s₁ ≅ t₁ ≫ y₁) (n₂ : y₁ ≫ s₂ ≅ t₂ ≫ y) :
    (compNat n₁ n₂).inv =
      (α_ t₁ t₂ y).hom ≫ t₁ ◁ n₂.inv ≫ (α_ t₁ y₁ s₂).inv ≫ n₁.inv ▷ s₂ ≫ (α_ x s₁ s₂).hom := by
  rw [← cancel_epi (compNat n₁ n₂).hom, Iso.hom_inv_id, compNat_hom]
  simp

/-- (a) **The sink passes the creation `R•_r ⊙ (U_r ⊗ S)` two ways**. -/
theorem sj_sinkPassCreation {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (r : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    compNat (runitInvNaturality (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r))
          (blockInterchange (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) S).symm ≪≫
        whiskerRightIso (srcTopBlock₃ y₁ y₂ r S).symm ((assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≪≫
        α_ _ _ _ =
      (sinkBottomPast F (runitInv r ≫ (𝟙 r ⊗ₘ S))).symm ≪≫
        whiskerLeftIso (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (runitInv r ≫ (𝟙 r ⊗ₘ S)))) (sinkRegroup F r (z₁ ⊗ z₂)) := by
  have hP := IsModif.squarePaste (sj_sinkBottomPast_runitInv_isModif F r) (sinkRegroup_isModif_rest F r S)
  unfold IsModif at hP
  simp only [id_whiskerRight, Category.comp_id] at hP
  have e' := (Iso.eq_comp_inv _).mpr hP
  rw [sinkBottomPast_comp, sj_srcTopBlock₃_eq]
  generalize hK : compNat (whiskerNatLeft (𝟙 y₁) (slotKappaInv y₂ r S)) (slotKappaInv y₁ (y₂ ⊗ r) S) = K at e' ⊢
  generalize hM₂ : compNat K (blockInterchange (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) S) = M₂ at e'
  generalize hM₁ : compNat ((sj_unitRegroup y₁ y₂ r).symm ≪≫ (λ_ (runitInv (y₁ ⊗ (y₂ ⊗ r)))).symm)
    (runitInvNaturality (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r)).symm = M₁ at e'
  generalize hN₀ : compNat (runitInvNaturality (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r))
    (blockInterchange (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) S).symm = N₀
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_symm_eq, Category.assoc]
  rw [← whisker_exchange, ← Category.assoc, e']
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  simp only [squarePaste_eq_compNat_symm, Iso.symm_symm_eq, Iso.symm_hom, Iso.symm_inv, compNat_hom, sj_compNat_inv,
    Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv,
    Category.assoc]
  subst hN₀ hM₁ hM₂ hK
  simp only [compNat_hom, sj_compNat_inv, Iso.symm_hom, Iso.symm_inv, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc]
  bicategory

end

end Cattrace.BraidedMonoidalBicategory
