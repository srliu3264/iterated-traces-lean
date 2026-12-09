import Cattrace.Paper.CompareThreeShadowsPentagonRightWords
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningCells
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.Generic2

/-!
# The sink region of the right opening bridge (`lem_right_composite_opening_sink_region`)

Two sinks `F E : y₁ ⊗ y₂ ⟶ I` (`C*_7` and `C*_2` of the right opening bridge, both `d.coevDual` there) and a source `Z₂ : I ⟶ W`
(`C_1 = d.coev`), on the word `a•_{y₁,y₂,y₁⊗y₂} ⊙ (F ⊗ U) ⊙ L ⊙ E ⊙ Z₂` (the opened annihilation `CA` of `T'`, then the outer sink and
`C_1`). `κ°`'s last cells and the assembly — (k18°) the naturality of `L` at `E` (`lunitNat E⁻¹`), (k19°) `blockUnitMerge F E`, (k20°)
`υ_I = unitorsAgreeIso : L_I ≅ R_I`, `u' = slotAssemblyR E F Z₂` (`unitBlockMerge E F⁻¹`, the naturality of `R` at `F`) — equal the
generator's `sinkTopEmptyPast F E ⁻¹ ; topSinkUnnest y₁ y₂ E` (`pentRPreStep2` and the un-nesting of `pre'`). Both end at
`a• ⊙ (U ⊗ E) ⊙ R ⊙ F ⊙ Z₂`. The content: `k19° ; u'₁ = (blockInterchange F E)⁻¹` by definition; inside `sinkTopEmptyPast⁻¹ ;
topSinkUnnest` the pairs `rightTwoUnitorAssocInv`/`tensorLeftComp` and `assocInvNat (U, U, E)`/`tensorIdLeft` cancel (the second
pair across `lunitIsoRunitUnit` and `runitNat F`, which act on a disjoint factor: the interchange law); what remains is
`lunitNat E⁻¹ ; blockInterchange⁻¹ ; (L_I ≅ R_I) ; runitNat F` on both sides, with the generator's `L_I ≅ R_I` being
`lunitIsoRunitUnit` and `κ°`'s `unitorsAgreeIso`: equal by G4's `hsAf_lunitIsoRunitUnit_eq`
(`…StraighteningCore.Closed.HandRead.Support.Generic2`, node `def_left_composite_hand_stage`; the node
`lem_unitors_agree_eq_lunit_iso_runit_unit` is merged into it).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

variable {y₁ y₂ W : B} (F E : y₁ ⊗ y₂ ⟶ unitObj B) (Z₂ : unitObj B ⟶ W)

/-- The word before: `a• ⊙ (F ⊗ U) ⊙ L ⊙ E ⊙ Z₂`. -/
abbrev sinkSrc : y₁ ⊗ (y₂ ⊗ (y₁ ⊗ y₂)) ⟶ W :=
  (assocInv y₁ y₂ (y₁ ⊗ y₂) ≫ (F ⊗ₘ 𝟙 (y₁ ⊗ y₂)) ≫ lunit (y₁ ⊗ y₂)) ≫ E ≫ Z₂

/-- The word after: `a• ⊙ (U ⊗ E) ⊙ R ⊙ F ⊙ Z₂`. -/
abbrev sinkTgt : y₁ ⊗ (y₂ ⊗ (y₁ ⊗ y₂)) ⟶ W :=
  (assocInv y₁ y₂ (y₁ ⊗ y₂) ≫ (𝟙 (y₁ ⊗ y₂) ⊗ₘ E) ≫ runit (y₁ ⊗ y₂)) ≫ F ≫ Z₂

/-- `κ°`'s route: (k18°) `lunitNat E⁻¹`, (k19°) `blockUnitMerge F E`, (k20°) `υ_I`, then `u' = slotAssemblyR E F Z₂`. -/
noncomputable def sinkL : sinkSrc F E Z₂ ⟶ sinkTgt F E Z₂ :=
  𝟙 (sinkSrc F E Z₂) ⊗≫ (assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ ((F ⊗ₘ 𝟙 (y₁ ⊗ y₂)) ◁ ((lunitNat E).inv ▷ Z₂))) ⊗≫
    (assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ ((blockUnitMerge F E).hom ▷ (lunit (unitObj B) ≫ Z₂))) ⊗≫
    (assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ ((F ⊗ₘ E) ◁ (unitorsAgreeIso.hom ▷ Z₂))) ⊗≫
    (assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ (slotAssemblyR E F Z₂).hom) ⊗≫ 𝟙 (sinkTgt F E Z₂)

/-- The generator's route: `sinkTopEmptyPast F E ⁻¹` then `topSinkUnnest y₁ y₂ E`. -/
noncomputable def sinkR : sinkSrc F E Z₂ ⟶ sinkTgt F E Z₂ :=
  𝟙 (sinkSrc F E Z₂) ⊗≫ ((sinkTopEmptyPast F E).inv ▷ Z₂) ⊗≫ ((topSinkUnnest y₁ y₂ E).hom ▷ (F ≫ Z₂)) ⊗≫
    𝟙 (sinkTgt F E Z₂)

section Pairs

variable {C : Type u} [Bicategory.{w, v} C]

/-- An iso whiskered twice on the right and its inverse whiskered once on the right (on the composite) cancel. -/
theorem wr_pair {a b c d : C} {f g : a ⟶ b} (η : f ≅ g) (u : b ⟶ c) (v : c ⟶ d) :
    (η.hom ▷ u) ▷ v ⊗≫ η.inv ▷ (u ≫ v) = 𝟙 ((f ≫ u) ≫ v) ⊗≫ 𝟙 (f ≫ (u ≫ v)) := by
  rw [← cancel_mono (whiskerRightIso η (u ≫ v)).hom]
  simp only [bicategoricalComp, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp, Category.comp_id,
    Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id]
  bicategory

/-- An iso whiskered left then right twice and its inverse whiskered left then right once cancel. -/
theorem wl_wr_pair {p a b c d : C} (x : p ⟶ a) {f g : a ⟶ b} (η : f ≅ g) (u : b ⟶ c) (v : c ⟶ d) :
    (x ◁ (η.hom ▷ u)) ▷ v ⊗≫ (x ◁ η.inv) ▷ (u ≫ v) = 𝟙 ((x ≫ (f ≫ u)) ≫ v) ⊗≫ 𝟙 ((x ≫ f) ≫ (u ≫ v)) := by
  rw [← cancel_mono (whiskerRightIso (whiskerLeftIso x η) (u ≫ v)).hom]
  simp only [bicategoricalComp, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp, Category.comp_id,
    Category.assoc, ← comp_whiskerRight, ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id]
  bicategory

/-- The two cells of `c3` undone by the two cells of `topSinkUnnest` (after the interchange), with the associators between. -/
theorem inv3 {p a b c d : C} (x : p ⟶ a) {s t : a ⟶ b} (α : s ≅ t) {y : p ⟶ b} (β : y ≅ x ≫ s) (u : b ⟶ c) (v : c ⟶ d) :
    ((x ◁ α.inv) ≫ β.inv) ▷ (u ≫ v) ≫ (α_ y u v).inv ≫ (β.hom ▷ u) ▷ v ≫ (α_ x s u).hom ▷ v ≫ (x ◁ (α.hom ▷ u)) ▷ v =
      (α_ (x ≫ t) u v).inv ≫ (α_ x t u).hom ▷ v := by
  rw [← cancel_epi (whiskerRightIso (whiskerLeftIso x α.symm ≪≫ β.symm) (u ≫ v)).inv]
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, ← comp_whiskerRight_assoc,
    ← comp_whiskerRight, Iso.hom_inv_id, Iso.hom_inv_id_assoc, ← Bicategory.whiskerLeft_comp, ← whiskerLeft_comp_assoc,
    Bicategory.whiskerLeft_id, id_whiskerRight, Category.id_comp]
  bicategory

end Pairs

/-- **The sink region**: the two routes agree. Proof (DAG node `lem_right_composite_opening_sink_region`): unfold both; `k19° ; u'₁`
is `(blockInterchange F E).inv` by definition (`blockInterchange = unitBlockMerge ≪≫ blockUnitMerge.symm`); in `sinkR` the pair
`(rightTwoUnitorAssocInv y₁ y₂).hom ▷ F ; tensorLeftComp ▷ F` of `sinkTopEmptyPast⁻¹` cancels `topSinkUnnest`'s
`tensorLeftComp⁻¹ ; rightTwoUnitorAssocInv⁻¹` (`Iso.hom_inv_id` after `comp_whiskerRight`), and the pair `tensorIdLeft⁻¹ ;
assocInvNat⁻¹` (on `(U ⊗ (U ⊗ E)) ⊙ a•`) cancels `topSinkUnnest`'s `assocInvNat ; tensorIdLeft` after passing `lunitIsoRunitUnit`
and `runitNat F` (on `(F ⊗ U) ⊙ L_I`) by the interchange law (`whisker_exchange`); the two sides are then
`lunitNat E⁻¹ ; blockInterchange⁻¹ ; (L_I ≅ R_I) ; runitNat F` with `unitorsAgreeIso` on the left and `lunitIsoRunitUnit` on the
right, equal by `TwoDualizableData.hsAf_lunitIsoRunitUnit_eq`; the associators of `B` by `bicategory`. -/
theorem sink_eq : sinkL F E Z₂ = sinkR F E Z₂ := by
  have hR1 : sinkR F E Z₂ = 𝟙 (sinkSrc F E Z₂) ⊗≫ (assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ ((F ⊗ₘ 𝟙 (y₁ ⊗ y₂)) ◁ ((lunitNat E).inv ▷ Z₂))) ⊗≫ (assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ ((blockInterchange F E).inv ▷ (lunit (unitObj B) ≫ Z₂))) ⊗≫ (((assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ (tensorIdLeft y₁ y₂ E).inv) ≫ (assocInvNat (𝟙 y₁) (𝟙 y₂) E).inv) ▷ ((F ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B) ≫ Z₂)) ⊗≫ ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) ◁ (assocInv y₁ y₂ (unitObj B) ◁ ((F ⊗ₘ 𝟙 (unitObj B)) ◁ ((lunitIsoRunitUnit : lunit (unitObj B) ≅ runit (unitObj B)).hom ▷ Z₂)))) ⊗≫ ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) ◁ (assocInv y₁ y₂ (unitObj B) ◁ ((runitNat F).hom ▷ Z₂))) ⊗≫ (((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) ◁ ((rightTwoUnitorAssocInv y₁ y₂).hom ▷ F)) ▷ Z₂) ⊗≫ ((((tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ E) (runit y₂)).hom ▷ F) ▷ Z₂) ⊗≫ ((tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ E) (runit y₂)).inv ▷ (F ≫ Z₂))) ⊗≫ (((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) ◁ (rightTwoUnitorAssocInv y₁ y₂).inv) ▷ (F ≫ Z₂)) ⊗≫ (((assocInvNat (𝟙 y₁) (𝟙 y₂) E).hom ▷ runit (y₁ ⊗ y₂)) ▷ (F ≫ Z₂)) ⊗≫ ((assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ ((tensorIdLeft y₁ y₂ E).hom ▷ runit (y₁ ⊗ y₂))) ▷ (F ≫ Z₂)) ⊗≫ 𝟙 (sinkTgt F E Z₂) := by
    simp only [sinkR, sinkTopEmptyPast, topSinkUnnest, bicategoricalComp, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv,
      Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
      whiskerRightIso_inv, Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
    bicategory
  have e1 : 𝟙 (sinkSrc F E Z₂) ⊗≫ (assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ ((F ⊗ₘ 𝟙 (y₁ ⊗ y₂)) ◁ ((lunitNat E).inv ▷ Z₂))) ⊗≫ (assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ ((blockInterchange F E).inv ▷ (lunit (unitObj B) ≫ Z₂))) ⊗≫ (((assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ (tensorIdLeft y₁ y₂ E).inv) ≫ (assocInvNat (𝟙 y₁) (𝟙 y₂) E).inv) ▷ ((F ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B) ≫ Z₂)) ⊗≫ ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) ◁ (assocInv y₁ y₂ (unitObj B) ◁ ((F ⊗ₘ 𝟙 (unitObj B)) ◁ ((lunitIsoRunitUnit : lunit (unitObj B) ≅ runit (unitObj B)).hom ▷ Z₂)))) ⊗≫ ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) ◁ (assocInv y₁ y₂ (unitObj B) ◁ ((runitNat F).hom ▷ Z₂))) ⊗≫ (((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) ◁ ((rightTwoUnitorAssocInv y₁ y₂).hom ▷ F)) ▷ Z₂) ⊗≫ ((((tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ E) (runit y₂)).hom ▷ F) ▷ Z₂) ⊗≫ ((tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ E) (runit y₂)).inv ▷ (F ≫ Z₂))) ⊗≫ (((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) ◁ (rightTwoUnitorAssocInv y₁ y₂).inv) ▷ (F ≫ Z₂)) ⊗≫ (((assocInvNat (𝟙 y₁) (𝟙 y₂) E).hom ▷ runit (y₁ ⊗ y₂)) ▷ (F ≫ Z₂)) ⊗≫ ((assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ ((tensorIdLeft y₁ y₂ E).hom ▷ runit (y₁ ⊗ y₂))) ▷ (F ≫ Z₂)) ⊗≫ 𝟙 (sinkTgt F E Z₂) = 𝟙 (sinkSrc F E Z₂) ⊗≫ (assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ ((F ⊗ₘ 𝟙 (y₁ ⊗ y₂)) ◁ ((lunitNat E).inv ▷ Z₂))) ⊗≫ (assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ ((blockInterchange F E).inv ▷ (lunit (unitObj B) ≫ Z₂))) ⊗≫ (((assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ (tensorIdLeft y₁ y₂ E).inv) ≫ (assocInvNat (𝟙 y₁) (𝟙 y₂) E).inv) ▷ ((F ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B) ≫ Z₂)) ⊗≫ ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) ◁ (assocInv y₁ y₂ (unitObj B) ◁ ((F ⊗ₘ 𝟙 (unitObj B)) ◁ ((lunitIsoRunitUnit : lunit (unitObj B) ≅ runit (unitObj B)).hom ▷ Z₂)))) ⊗≫ ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) ◁ (assocInv y₁ y₂ (unitObj B) ◁ ((runitNat F).hom ▷ Z₂))) ⊗≫ ((((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) ◁ ((rightTwoUnitorAssocInv y₁ y₂).hom ▷ F)) ▷ Z₂) ⊗≫ (((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) ◁ (rightTwoUnitorAssocInv y₁ y₂).inv) ▷ (F ≫ Z₂))) ⊗≫ (((assocInvNat (𝟙 y₁) (𝟙 y₂) E).hom ▷ runit (y₁ ⊗ y₂)) ▷ (F ≫ Z₂)) ⊗≫ ((assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ ((tensorIdLeft y₁ y₂ E).hom ▷ runit (y₁ ⊗ y₂))) ▷ (F ≫ Z₂)) ⊗≫ 𝟙 (sinkTgt F E Z₂) := by
    rw [wr_pair]
    simp only [bicategoricalComp, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp, Category.comp_id,
    Category.assoc]
    bicategory
  have e2 : 𝟙 (sinkSrc F E Z₂) ⊗≫ (assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ ((F ⊗ₘ 𝟙 (y₁ ⊗ y₂)) ◁ ((lunitNat E).inv ▷ Z₂))) ⊗≫ (assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ ((blockInterchange F E).inv ▷ (lunit (unitObj B) ≫ Z₂))) ⊗≫ (((assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ (tensorIdLeft y₁ y₂ E).inv) ≫ (assocInvNat (𝟙 y₁) (𝟙 y₂) E).inv) ▷ ((F ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B) ≫ Z₂)) ⊗≫ ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) ◁ (assocInv y₁ y₂ (unitObj B) ◁ ((F ⊗ₘ 𝟙 (unitObj B)) ◁ ((lunitIsoRunitUnit : lunit (unitObj B) ≅ runit (unitObj B)).hom ▷ Z₂)))) ⊗≫ ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) ◁ (assocInv y₁ y₂ (unitObj B) ◁ ((runitNat F).hom ▷ Z₂))) ⊗≫ ((((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) ◁ ((rightTwoUnitorAssocInv y₁ y₂).hom ▷ F)) ▷ Z₂) ⊗≫ (((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) ◁ (rightTwoUnitorAssocInv y₁ y₂).inv) ▷ (F ≫ Z₂))) ⊗≫ (((assocInvNat (𝟙 y₁) (𝟙 y₂) E).hom ▷ runit (y₁ ⊗ y₂)) ▷ (F ≫ Z₂)) ⊗≫ ((assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ ((tensorIdLeft y₁ y₂ E).hom ▷ runit (y₁ ⊗ y₂))) ▷ (F ≫ Z₂)) ⊗≫ 𝟙 (sinkTgt F E Z₂) = 𝟙 (sinkSrc F E Z₂) ⊗≫ (assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ ((F ⊗ₘ 𝟙 (y₁ ⊗ y₂)) ◁ ((lunitNat E).inv ▷ Z₂))) ⊗≫ (assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ ((blockInterchange F E).inv ▷ (lunit (unitObj B) ≫ Z₂))) ⊗≫ ((((assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ (tensorIdLeft y₁ y₂ E).inv) ≫ (assocInvNat (𝟙 y₁) (𝟙 y₂) E).inv) ▷ ((F ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B) ≫ Z₂)) ≫ (((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) ≫ assocInv y₁ y₂ (unitObj B)) ◁ (((F ⊗ₘ 𝟙 (unitObj B)) ◁ ((lunitIsoRunitUnit : lunit (unitObj B) ≅ runit (unitObj B)).hom ▷ Z₂)) ⊗≫ ((runitNat F).hom ▷ Z₂) ⊗≫ 𝟙 (runit (y₁ ⊗ y₂) ≫ (F ≫ Z₂))))) ⊗≫ (((assocInvNat (𝟙 y₁) (𝟙 y₂) E).hom ▷ runit (y₁ ⊗ y₂)) ▷ (F ≫ Z₂)) ⊗≫ ((assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ ((tensorIdLeft y₁ y₂ E).hom ▷ runit (y₁ ⊗ y₂))) ▷ (F ≫ Z₂)) ⊗≫ 𝟙 (sinkTgt F E Z₂) := by
    rw [wl_wr_pair]
    simp only [bicategoricalComp, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp, Category.comp_id,
    Category.assoc]
    bicategory
  have e3 : 𝟙 (sinkSrc F E Z₂) ⊗≫ (assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ ((F ⊗ₘ 𝟙 (y₁ ⊗ y₂)) ◁ ((lunitNat E).inv ▷ Z₂))) ⊗≫ (assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ ((blockInterchange F E).inv ▷ (lunit (unitObj B) ≫ Z₂))) ⊗≫ ((((assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ (tensorIdLeft y₁ y₂ E).inv) ≫ (assocInvNat (𝟙 y₁) (𝟙 y₂) E).inv) ▷ ((F ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B) ≫ Z₂)) ≫ (((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) ≫ assocInv y₁ y₂ (unitObj B)) ◁ (((F ⊗ₘ 𝟙 (unitObj B)) ◁ ((lunitIsoRunitUnit : lunit (unitObj B) ≅ runit (unitObj B)).hom ▷ Z₂)) ⊗≫ ((runitNat F).hom ▷ Z₂) ⊗≫ 𝟙 (runit (y₁ ⊗ y₂) ≫ (F ≫ Z₂))))) ⊗≫ (((assocInvNat (𝟙 y₁) (𝟙 y₂) E).hom ▷ runit (y₁ ⊗ y₂)) ▷ (F ≫ Z₂)) ⊗≫ ((assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ ((tensorIdLeft y₁ y₂ E).hom ▷ runit (y₁ ⊗ y₂))) ▷ (F ≫ Z₂)) ⊗≫ 𝟙 (sinkTgt F E Z₂) = 𝟙 (sinkSrc F E Z₂) ⊗≫ (assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ ((F ⊗ₘ 𝟙 (y₁ ⊗ y₂)) ◁ ((lunitNat E).inv ▷ Z₂))) ⊗≫ (assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ ((blockInterchange F E).inv ▷ (lunit (unitObj B) ≫ Z₂))) ⊗≫ ((assocInv y₁ y₂ (y₁ ⊗ y₂) ≫ (𝟙 (y₁ ⊗ y₂) ⊗ₘ E)) ◁ (((F ⊗ₘ 𝟙 (unitObj B)) ◁ ((lunitIsoRunitUnit : lunit (unitObj B) ≅ runit (unitObj B)).hom ▷ Z₂)) ⊗≫ ((runitNat F).hom ▷ Z₂) ⊗≫ 𝟙 (runit (y₁ ⊗ y₂) ≫ (F ≫ Z₂)))) ⊗≫ ((((assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ (tensorIdLeft y₁ y₂ E).inv) ≫ (assocInvNat (𝟙 y₁) (𝟙 y₂) E).inv) ▷ (runit (y₁ ⊗ y₂) ≫ (F ≫ Z₂))) ≫ (α_ ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) ≫ assocInv y₁ y₂ (unitObj B)) (runit (y₁ ⊗ y₂)) (F ≫ Z₂)).inv ≫ (((assocInvNat (𝟙 y₁) (𝟙 y₂) E).hom ▷ runit (y₁ ⊗ y₂)) ▷ (F ≫ Z₂)) ≫ (α_ (assocInv y₁ y₂ (y₁ ⊗ y₂)) ((𝟙 y₁ ⊗ₘ 𝟙 y₂) ⊗ₘ E) (runit (y₁ ⊗ y₂))).hom ▷ (F ≫ Z₂) ≫ ((assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ ((tensorIdLeft y₁ y₂ E).hom ▷ runit (y₁ ⊗ y₂))) ▷ (F ≫ Z₂))) ⊗≫ 𝟙 (sinkTgt F E Z₂) := by
    rw [← whisker_exchange]
    simp only [bicategoricalComp, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp, Category.comp_id,
    Category.assoc]
    bicategory
  have e4 : 𝟙 (sinkSrc F E Z₂) ⊗≫ (assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ ((F ⊗ₘ 𝟙 (y₁ ⊗ y₂)) ◁ ((lunitNat E).inv ▷ Z₂))) ⊗≫ (assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ ((blockInterchange F E).inv ▷ (lunit (unitObj B) ≫ Z₂))) ⊗≫ ((assocInv y₁ y₂ (y₁ ⊗ y₂) ≫ (𝟙 (y₁ ⊗ y₂) ⊗ₘ E)) ◁ (((F ⊗ₘ 𝟙 (unitObj B)) ◁ ((lunitIsoRunitUnit : lunit (unitObj B) ≅ runit (unitObj B)).hom ▷ Z₂)) ⊗≫ ((runitNat F).hom ▷ Z₂) ⊗≫ 𝟙 (runit (y₁ ⊗ y₂) ≫ (F ≫ Z₂)))) ⊗≫ ((((assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ (tensorIdLeft y₁ y₂ E).inv) ≫ (assocInvNat (𝟙 y₁) (𝟙 y₂) E).inv) ▷ (runit (y₁ ⊗ y₂) ≫ (F ≫ Z₂))) ≫ (α_ ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) ≫ assocInv y₁ y₂ (unitObj B)) (runit (y₁ ⊗ y₂)) (F ≫ Z₂)).inv ≫ (((assocInvNat (𝟙 y₁) (𝟙 y₂) E).hom ▷ runit (y₁ ⊗ y₂)) ▷ (F ≫ Z₂)) ≫ (α_ (assocInv y₁ y₂ (y₁ ⊗ y₂)) ((𝟙 y₁ ⊗ₘ 𝟙 y₂) ⊗ₘ E) (runit (y₁ ⊗ y₂))).hom ▷ (F ≫ Z₂) ≫ ((assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ ((tensorIdLeft y₁ y₂ E).hom ▷ runit (y₁ ⊗ y₂))) ▷ (F ≫ Z₂))) ⊗≫ 𝟙 (sinkTgt F E Z₂) = 𝟙 (sinkSrc F E Z₂) ⊗≫ (assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ ((F ⊗ₘ 𝟙 (y₁ ⊗ y₂)) ◁ ((lunitNat E).inv ▷ Z₂))) ⊗≫ (assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ ((blockInterchange F E).inv ▷ (lunit (unitObj B) ≫ Z₂))) ⊗≫ (assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ ((𝟙 (y₁ ⊗ y₂) ⊗ₘ E) ◁ ((F ⊗ₘ 𝟙 (unitObj B)) ◁ ((lunitIsoRunitUnit : lunit (unitObj B) ≅ runit (unitObj B)).hom ▷ Z₂)))) ⊗≫ (assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ ((𝟙 (y₁ ⊗ y₂) ⊗ₘ E) ◁ ((runitNat F).hom ▷ Z₂))) ⊗≫ 𝟙 (sinkTgt F E Z₂) := by
    rw [inv3]
    simp only [bicategoricalComp, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp, Category.comp_id,
    Category.assoc]
    bicategory
  have hL1 : sinkL F E Z₂ = 𝟙 (sinkSrc F E Z₂) ⊗≫ (assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ ((F ⊗ₘ 𝟙 (y₁ ⊗ y₂)) ◁ ((lunitNat E).inv ▷ Z₂))) ⊗≫ (assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ ((blockUnitMerge F E).hom ▷ (lunit (unitObj B) ≫ Z₂))) ⊗≫ (assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ (((F ⊗ₘ E) ◁ (unitorsAgreeIso.hom ▷ Z₂)) ≫ ((unitBlockMerge F E).inv ▷ (runit (unitObj B) ≫ Z₂)))) ⊗≫ (assocInv y₁ y₂ (y₁ ⊗ y₂) ◁ ((𝟙 (y₁ ⊗ y₂) ⊗ₘ E) ◁ ((runitNat F).hom ▷ Z₂))) ⊗≫ 𝟙 (sinkTgt F E Z₂) := by
    simp only [sinkL, slotAssemblyR, bicategoricalComp, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv,
      Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
      whiskerRightIso_inv, Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
    bicategory
  rw [hR1, e1, e2, e3, e4, hL1, whisker_exchange, ← TwoDualizableData.hsAf_lunitIsoRunitUnit_eq]
  simp only [bicategoricalComp, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp, Category.comp_id,
    Category.assoc, blockInterchange, Iso.trans_inv, Iso.symm_inv]
  bicategory

end TwoDualizableData

end Cattrace
