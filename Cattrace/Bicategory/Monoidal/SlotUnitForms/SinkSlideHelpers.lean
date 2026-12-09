import Cattrace.Bicategory.Monoidal.NecklaceSlotMoves
import Cattrace.Bicategory.Monoidal.BraidingNaturalityTensorFactor
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Jump
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex

/-!
# Helpers for the sink slides over a bundle (G4's hand-stage lemmas (B)(6), (B)(2))

DAG node `lem_sink_slide_helpers` (G2). Generic lemmas shared by the proofs of `hsGen_sinksAbsorbCross` ((B)(6)) and
`hsGen_sinkAcrossCross` ((B)(2)) of `lem_left_composite_straightening_core`:

* `braidUnitLunitIso_hom_eq`: the braiding–unit law `β_I ▷ L_I ≫ l°` is `b_{I,I} ◁ υ_I ≫ u_I`;
* `braidNat_id_tensor_hom`: `braidNat E (𝟙 (W₁ ⊗ W₂))` through the unit constraint (`tensorIdRight`, `tensorIdLeft`);
* `hexRVar₁_exchange_inv`: `hexRVar₁_isModif` solved for the inverse hexagons;
* `tlComp₁₂_slideOverTop`: `U_{W₁} ⊗ −` of the slide `slideOverTop E W₂`, with the whiskered `u_{W₂}⁻¹` and
  `braidNat E (𝟙 W₂)` explicit (the mirror of `trComp₂₃_sinkSlideUp`);
* `map₂_id_prod_leftUnitor_inv`: the left-unitor distributor of `map₂ (𝟙 (𝟙 W) ×ₘ −)` (the one missing in `Jump`);
* `blockUnitMerge_symm_eq`, `unitBlockMerge_symm_eq`: the merges of `braidNat_split` at `(ρ_ f)⁻¹, (λ_ g)⁻¹`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

noncomputable section

section Monoidal
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- the left-unitor distributor of `map₂ (𝟙 (𝟙 W) ×ₘ −)` (the mirror of `map₂_id_prod_rightUnitor_inv`). -/
theorem map₂_id_prod_leftUnitor_inv (W : B) {Y Z : B} (f : Y ⟶ Z) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (λ_ f).inv) =
      (λ_ (𝟙 W ⊗ₘ f)).inv ≫ ((tensorFun B).mapId (W, Y)).inv ▷ (𝟙 W ⊗ₘ f) ≫ (tensorLeftComp W (𝟙 Y) f).hom := by
  have h := Cattrace.Pseudofunctor.map₂_left_unitor_inv (tensorLeft W) f
  rw [tensorLeft_mapId, tensorLeft_mapComp_eq] at h
  exact h

/-- The first merge of `braidNat_split` at `(ρ_ f)⁻¹, (λ_ g)⁻¹` is `(blockUnitMerge f g)⁻¹`. -/
theorem blockUnitMerge_symm_eq {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (tensorFun B).map₂Iso ((ρ_ f).symm.prod (λ_ g).symm) ≪≫ (tensorFun B).mapComp (f ×ₘ 𝟙 Y) (𝟙 X' ×ₘ g) =
      (blockUnitMerge f g).symm := by
  ext; simp [blockUnitMerge]

/-- The last merge of `braidNat_split` at `(ρ_ f)⁻¹, (λ_ g)⁻¹` is `unitBlockMerge g f`. -/
theorem unitBlockMerge_symm_eq {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    ((tensorFun B).map₂Iso ((λ_ g).symm.prod (ρ_ f).symm) ≪≫ (tensorFun B).mapComp (𝟙 Y ×ₘ f) (g ×ₘ 𝟙 X')).symm =
      unitBlockMerge g f := by
  ext; simp [unitBlockMerge]

end Monoidal

section Braided
variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStruct B]

/-- The braiding–unit law `braidUnitLunitIso` (`β_I ▷ L_I ≫ l°`) is `b_{I,I} ◁ υ_I ≫ u_I` (`unitorsAgreeIso`, `braidUnitU`):
from the right cancellation defining `β_I` (`whiskerRight_rightCancel`) and the left triangle identity of `R_I`, by one
whisker exchange. -/
theorem braidUnitLunitIso_hom_eq :
    (braidUnitLunitIso (B := B)).hom =
      braid (unitObj B) (unitObj B) ◁ (unitorsAgreeIso (B := B)).hom ≫ braidUnitU (unitObj B) := by
  have h : braidUnitBeta (B := B) ▷ runit (unitObj B) = braidUnitThetaIso.hom :=
    Bicategory.whiskerRight_rightCancel (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) (unitObj B))
      (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) (unitObj B)) ((runitEquiv B).app (unitObj B)).left_triangle_hom
      braidUnitThetaIso.hom
  have hu : braidUnitU (unitObj B) =
      braidUnitBeta ▷ runit (unitObj B) ≫ (λ_ (runit (unitObj B))).hom ≫ (unitorsAgreeIso (B := B)).inv := by
    rw [h]; simp [braidUnitThetaIso]
  simp only [braidUnitLunitIso, Iso.trans_hom, whiskerRightIso_hom]
  rw [hu, ← Category.assoc, whisker_exchange, Category.assoc, leftUnitor_naturality_assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- (Bn) `braidNat E (𝟙 (W₁ ⊗ W₂))` through the unit constraint: `braidNat E (𝟙 W₁ ⊗ₘ 𝟙 W₂)` conjugated by
`tensorIdRight`, `tensorIdLeft`. -/
theorem braidNat_id_tensor_hom (Y₁ Y₂ W₁ W₂ : B) (E : Y₁ ⊗ Y₂ ⟶ unitObj B) :
    (braidNat E (𝟙 (W₁ ⊗ W₂))).hom =
      (tensorIdRight E W₁ W₂).inv ▷ braid (unitObj B) (W₁ ⊗ W₂) ≫ (braidNat E (𝟙 W₁ ⊗ₘ 𝟙 W₂)).hom ≫ braid (Y₁ ⊗ Y₂) (W₁ ⊗ W₂) ◁ (tensorIdLeft W₁ W₂ E).hom := by
  have h := braidNat_natural (𝟙 E) ((tensorFun B).mapId (W₁, W₂)).hom
  have e1 : (tensorIdRight E W₁ W₂).hom = (tensorFun B).map₂ (𝟙 E ×ₘ ((tensorFun B).mapId (W₁, W₂)).hom) := by
    simp [tensorIdRight]
  have e2 : (tensorIdLeft W₁ W₂ E).hom = (tensorFun B).map₂ (((tensorFun B).mapId (W₁, W₂)).hom ×ₘ 𝟙 E) := by
    simp [tensorIdLeft]
  rw [← cancel_epi ((tensorIdRight E W₁ W₂).hom ▷ braid (unitObj B) (W₁ ⊗ W₂)), hom_inv_whiskerRight_assoc, e1, e2, h]
  rfl

/-- (Hx) `hexRVar₁_isModif` at `(E, 𝟙 W₁, 𝟙 W₂)`, solved for the inverse hexagons. -/
theorem hexRVar₁_exchange_inv (Y₁ Y₂ W₁ W₂ : B) (E : Y₁ ⊗ Y₂ ⟶ unitObj B) :
    (E ⊗ₘ (𝟙 W₁ ⊗ₘ 𝟙 W₂)) ◁ (hexRVar₁ (unitObj B) W₁ W₂).inv ≫ (braidNat E (𝟙 W₁ ⊗ₘ 𝟙 W₂)).hom =
      (compNat (assocInvNat E (𝟙 W₁) (𝟙 W₂)) (compNat (whiskerNatRight (braidNat E (𝟙 W₁)) (𝟙 W₂)) (compNat (assocNat (𝟙 W₁) E (𝟙 W₂)) (compNat (whiskerNatLeft (𝟙 W₁) (braidNat E (𝟙 W₂))) (assocInvNat (𝟙 W₁) (𝟙 W₂) E))))).hom ≫ (hexRVar₁ (Y₁ ⊗ Y₂) W₁ W₂).inv ▷ ((𝟙 W₁ ⊗ₘ 𝟙 W₂) ⊗ₘ E) := by
  have h := hexRVar₁_isModif E (𝟙 W₁) (𝟙 W₂)
  unfold IsModif at h
  rw [← cancel_epi ((E ⊗ₘ (𝟙 W₁ ⊗ₘ 𝟙 W₂)) ◁ (hexRVar₁ (unitObj B) W₁ W₂).hom), ← cancel_mono ((hexRVar₁ (Y₁ ⊗ Y₂) W₁ W₂).hom ▷ ((𝟙 W₁ ⊗ₘ 𝟙 W₂) ⊗ₘ E))]
  simp only [Category.assoc, whiskerLeft_hom_inv_assoc, inv_hom_whiskerRight_assoc, inv_hom_whiskerRight,
    Category.comp_id, h]

end Braided

section Symmetric
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- (Tl) `U_{W₁} ⊗ −` of the slide `slideOverTop E W₂` (`tlComp₁₂`): split the three letters (`tensorLeftComp₃`), the
whiskered `u_{W₂}⁻¹` (`tlComp₂₁`) and the whiskered `braidNat E (𝟙 W₂)` (`whiskerNatLeft`), merge back. -/
theorem tlComp₁₂_slideOverTop (Y₁ Y₂ W₁ W₂ : B) (E : Y₁ ⊗ Y₂ ⟶ unitObj B) :
    tlComp₁₂ W₁ (slideOverTop E W₂) =
      (tensorLeftComp₃ W₁ (assocInv Y₁ Y₂ W₂) (E ⊗ₘ 𝟙 W₂) (lunit W₂)).symm ≪⊗≫
        whiskerLeftIso (𝟙 W₁ ⊗ₘ assocInv Y₁ Y₂ W₂)
          (whiskerLeftIso (𝟙 W₁ ⊗ₘ (E ⊗ₘ 𝟙 W₂)) (tlComp₂₁ W₁ (braidUnitUIso W₂)).symm) ≪⊗≫
        whiskerLeftIso (𝟙 W₁ ⊗ₘ assocInv Y₁ Y₂ W₂)
          (whiskerRightIso (whiskerNatLeft (𝟙 W₁) (braidNat E (𝟙 W₂))) (𝟙 W₁ ⊗ₘ runit W₂)) ≪⊗≫
        whiskerLeftIso (𝟙 W₁ ⊗ₘ assocInv Y₁ Y₂ W₂)
          (whiskerLeftIso (𝟙 W₁ ⊗ₘ braid (Y₁ ⊗ Y₂) W₂) (tensorLeftComp W₁ (𝟙 W₂ ⊗ₘ E) (runit W₂))) ≪⊗≫
        whiskerRightIso (tensorLeftComp W₁ (assocInv Y₁ Y₂ W₂) (braid (Y₁ ⊗ Y₂) W₂))
          (𝟙 W₁ ⊗ₘ ((𝟙 W₂ ⊗ₘ E) ≫ runit W₂)) ≪⊗≫
        Iso.refl _ := by
  ext
  simp only [tlComp₁₂, tlComp₂₁, slideOverTop, sinkSlideUp, tlWhisk, tensorLeftComp₃, whiskerNatLeft_id_hom,
    bicategoricalComp, bicategoricalIsoComp,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight,
    whiskerLeft_id]
  repeat rw [map₂_id_prod_comp]
  repeat rw [map₂_id_prod_whiskerLeft]
  repeat rw [map₂_id_prod_associator_inv]
  rw [map₂_id_prod_whiskerRight, map₂_id_prod_associator_hom]
  simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
    whiskerLeft_hom_inv_assoc, whiskerLeft_inv_hom_assoc, hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc,
    Iso.hom_inv_id, Iso.inv_hom_id, whiskerLeft_hom_inv, whiskerLeft_inv_hom, hom_inv_whiskerRight,
    inv_hom_whiskerRight, Category.comp_id, Category.id_comp]

end Symmetric

end
end BraidedMonoidalBicategory
end Cattrace
