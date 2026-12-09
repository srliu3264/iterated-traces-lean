import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.GenericLemmas.Defs

/-!
# Part H: the cube lemma (6) `hsGen_sinksAbsorbCross` (body by group 2)

Statement text as in `GENERIC_LEMMAS.lean` (frozen); the body as spliced by `gen_generic.py` (BODIES, OPTS).
-/

universe u v w

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option linter.unusedVariables false

noncomputable section

set_option maxHeartbeats 1000000 in
/-- **Two sinks absorbing the crossing of their pairs = hexagon split + the slides backwards** (rung `hsL_B4`, row B4 `s4`): the hand's
`(braidNat E F).symm` with `braidUnitLunitIso` equals, through the dictionaries, the engine's `HR` split of `⟦(Y₁ Y₂) ▷ (W₁ W₂)⟧`
(`hexRVar₁ (Y₁ ⊗ Y₂) W₁ W₂`, `rebr`) and the two slides of `E` backwards (`(slideOverTop E W₂).symm` under `W₁`, `(slideOverT E W₁ W₂).symm`);
`F` needs no move (the engine has no unit strand). -/
theorem hsGen_sinksAbsorbCross (Y₁ Y₂ W₁ W₂ : B) (E : Y₁ ⊗ Y₂ ⟶ unitObj B) (F : W₁ ⊗ W₂ ⟶ unitObj B) :
    (hsGenUnslideHand Y₁ Y₂ W₁ W₂ E F).hom ≫ (hsGenUnslideDict1 Y₁ Y₂ W₁ W₂ E F).hom =
      (hsGenUnslideDict0 Y₁ Y₂ W₁ W₂ E F).hom ≫ (hsGenUnslideStep1 Y₁ Y₂ W₁ W₂ E F ≪≫ hsGenUnslideStep2 Y₁ Y₂ W₁ W₂ E F ≪≫ hsGenUnslideStep3 Y₁ Y₂ W₁ W₂ E F).hom := by
  -- Stage R: the hand side with the dictionary after is the dictionary before's first two factors followed by the
  -- inverse slide of `E` over the bundle `W₁ ⊗ W₂` (braidNat_split at (ρ_ E)⁻¹, (λ_ F)⁻¹; the merges; β_I ▷ L_I as
  -- (b_{I,I} ◁ υ) ; u_I (braidUnitLunitIso_hom_eq); u_I slid along F (braidUnitU_naturality); two exchanges)
  have hR : (hsGenUnslideHand Y₁ Y₂ W₁ W₂ E F).hom ≫ (hsGenUnslideDict1 Y₁ Y₂ W₁ W₂ E F).hom =
      𝟙 _ ⊗≫ (assocInv Y₁ Y₂ (W₁ ⊗ W₂) ≫ braid (Y₁ ⊗ Y₂) (W₁ ⊗ W₂)) ◁ ((unitBlockMerge F E).inv ▷ lunit (unitObj B)) ⊗≫
        (assocInv Y₁ Y₂ (W₁ ⊗ W₂) ≫ braid (Y₁ ⊗ Y₂) (W₁ ⊗ W₂) ≫ (𝟙 (W₁ ⊗ W₂) ⊗ₘ E)) ◁ ((F ⊗ₘ 𝟙 (unitObj B)) ◁ (unitorsAgreeIso (B := B)).hom ≫ (runitNat F).hom) ⊗≫
        assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((sinkSlideUp E (W₁ ⊗ W₂)).inv ▷ F) ⊗≫ 𝟙 _ := by
    rw [hsGenUnslideHand, hsGenUnslideDict1, braidNat_split (ρ_ E).symm (λ_ F).symm, blockUnitMerge_symm_eq, unitBlockMerge_symm_eq]
    simp only [sinkSlideUp, squarePaste, bicategoricalComp, bicategoricalIsoComp,
      BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
      BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
      Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv,
      whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.comp_id,
      Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight]
    rw [braidUnitLunitIso_hom_eq]
    simp only [whiskerLeft_comp, Category.assoc]
    trans 𝟙 _ ⊗≫ (assocInv Y₁ Y₂ (W₁ ⊗ W₂) ≫ braid (Y₁ ⊗ Y₂) (W₁ ⊗ W₂)) ◁ ((unitBlockMerge F E).inv ▷ lunit (unitObj B)) ⊗≫
        assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((braidNat E (𝟙 (W₁ ⊗ W₂))).inv ▷ ((F ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B))) ⊗≫
        assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((E ⊗ₘ 𝟙 (W₁ ⊗ W₂)) ◁ ((braidNat (𝟙 (unitObj B)) F).inv ▷ lunit (unitObj B))) ⊗≫
        assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (((blockUnitMerge E F).hom ▷ (braid (unitObj B) (unitObj B) ≫ lunit (unitObj B)) ≫ (E ⊗ₘ F) ◁ (braid (unitObj B) (unitObj B) ◁ (unitorsAgreeIso (B := B)).hom ≫ braidUnitU (unitObj B))) ≫ (blockUnitMerge E F).inv ▷ lunit (unitObj B)) ⊗≫
        assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((E ⊗ₘ 𝟙 (W₁ ⊗ W₂)) ◁ (lunitNat F).hom) ⊗≫ 𝟙 _
    · bicategory
    rw [← whisker_exchange (blockUnitMerge E F).hom (braid (unitObj B) (unitObj B) ◁ (unitorsAgreeIso (B := B)).hom ≫ braidUnitU (unitObj B))]
    simp only [Category.assoc, hom_inv_whiskerRight, Category.comp_id]
    trans 𝟙 _ ⊗≫ (assocInv Y₁ Y₂ (W₁ ⊗ W₂) ≫ braid (Y₁ ⊗ Y₂) (W₁ ⊗ W₂)) ◁ ((unitBlockMerge F E).inv ▷ lunit (unitObj B)) ⊗≫
        assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((braidNat E (𝟙 (W₁ ⊗ W₂))).inv ▷ ((F ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B))) ⊗≫
        assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((E ⊗ₘ 𝟙 (W₁ ⊗ W₂)) ◁ ((braidNat (𝟙 (unitObj B)) F).inv ▷ lunit (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ F) ≫ braid (unitObj B) (unitObj B)) ◁ (unitorsAgreeIso (B := B)).hom)) ⊗≫
        assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((E ⊗ₘ 𝟙 (W₁ ⊗ W₂)) ◁ ((𝟙 (unitObj B) ⊗ₘ F) ◁ braidUnitU (unitObj B) ≫ (lunitNat F).hom)) ⊗≫ 𝟙 _
    · bicategory
    rw [braidUnitU_naturality F, ← whisker_exchange (braidNat (𝟙 (unitObj B)) F).inv (unitorsAgreeIso (B := B)).hom]
    simp only [compNat_hom]
    trans 𝟙 _ ⊗≫ (assocInv Y₁ Y₂ (W₁ ⊗ W₂) ≫ braid (Y₁ ⊗ Y₂) (W₁ ⊗ W₂)) ◁ ((unitBlockMerge F E).inv ▷ lunit (unitObj B)) ⊗≫
        assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((braidNat E (𝟙 (W₁ ⊗ W₂))).inv ▷ ((F ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B))) ⊗≫
        assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((E ⊗ₘ 𝟙 (W₁ ⊗ W₂)) ◁ ((braid (unitObj B) (W₁ ⊗ W₂) ≫ (F ⊗ₘ 𝟙 (unitObj B))) ◁ (unitorsAgreeIso (B := B)).hom)) ⊗≫
        assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((E ⊗ₘ 𝟙 (W₁ ⊗ W₂)) ◁ ((braidNat (𝟙 (unitObj B)) F).inv ▷ runit (unitObj B) ≫ (braidNat (𝟙 (unitObj B)) F).hom ▷ runit (unitObj B))) ⊗≫
        assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((E ⊗ₘ 𝟙 (W₁ ⊗ W₂)) ◁ (braid (unitObj B) (W₁ ⊗ W₂) ◁ (runitNat F).hom)) ⊗≫
        assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((E ⊗ₘ 𝟙 (W₁ ⊗ W₂)) ◁ (braidUnitU (W₁ ⊗ W₂) ▷ F)) ⊗≫ 𝟙 _
    · bicategory
    rw [inv_hom_whiskerRight, whiskerLeft_id, whiskerLeft_id]
    trans 𝟙 _ ⊗≫ (assocInv Y₁ Y₂ (W₁ ⊗ W₂) ≫ braid (Y₁ ⊗ Y₂) (W₁ ⊗ W₂)) ◁ ((unitBlockMerge F E).inv ▷ lunit (unitObj B)) ⊗≫
        assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((braidNat E (𝟙 (W₁ ⊗ W₂))).inv ▷ ((F ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B)) ≫ ((E ⊗ₘ 𝟙 (W₁ ⊗ W₂)) ≫ braid (unitObj B) (W₁ ⊗ W₂)) ◁ ((F ⊗ₘ 𝟙 (unitObj B)) ◁ (unitorsAgreeIso (B := B)).hom ≫ (runitNat F).hom)) ⊗≫
        assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((E ⊗ₘ 𝟙 (W₁ ⊗ W₂)) ◁ (braidUnitU (W₁ ⊗ W₂) ▷ F)) ⊗≫ 𝟙 _
    · bicategory
    rw [← whisker_exchange (braidNat E (𝟙 (W₁ ⊗ W₂))).inv ((F ⊗ₘ 𝟙 (unitObj B)) ◁ (unitorsAgreeIso (B := B)).hom ≫ (runitNat F).hom)]
    bicategory
  -- the two bookkeeping cells of G4's words are the explicit cells of the core (rebr_eq_cell)
  have hA1 : hsGenUnslideAux1 Y₁ Y₂ W₁ W₂ E F = unslideIsoA Y₁ Y₂ W₁ W₂ := by
    unfold hsGenUnslideAux1
    exact (rebr_eq_cell (unslideCellA Y₁ Y₂ W₁ W₂) _).trans (unslideCellA_eval Y₁ Y₂ W₁ W₂)
  have hA2 : hsGenUnslideAux2 Y₁ Y₂ W₁ W₂ E F = unslideIsoB Y₁ Y₂ W₁ W₂ := by
    unfold hsGenUnslideAux2
    exact (rebr_eq_cell (unslideCellB Y₁ Y₂ W₁ W₂) _).trans (unslideCellB_eval Y₁ Y₂ W₁ W₂)
  rw [hR]
  -- the inverse slide whiskered by `F` on the outside, so that the core applies to `a• ◁ (sinkSlideUp E W)⁻¹`
  trans 𝟙 _ ⊗≫ (assocInv Y₁ Y₂ (W₁ ⊗ W₂) ≫ braid (Y₁ ⊗ Y₂) (W₁ ⊗ W₂)) ◁ ((unitBlockMerge F E).inv ▷ lunit (unitObj B)) ⊗≫
      (assocInv Y₁ Y₂ (W₁ ⊗ W₂) ≫ braid (Y₁ ⊗ Y₂) (W₁ ⊗ W₂) ≫ (𝟙 (W₁ ⊗ W₂) ⊗ₘ E)) ◁ ((F ⊗ₘ 𝟙 (unitObj B)) ◁ (unitorsAgreeIso (B := B)).hom ≫ (runitNat F).hom) ⊗≫
      (assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (sinkSlideUp E (W₁ ⊗ W₂)).inv) ▷ F ⊗≫ 𝟙 _
  · bicategory
  rw [← whiskerLeftIso_inv, sinkSlideCore]
  -- everything to atoms: the dictionaries, the three steps (with the cells identified), the core's right side
  simp only [hsGenUnslideDict0, hsGenUnslideStep1, hsGenUnslideStep2, hsGenUnslideStep3, hA1, hA2, unslideIsoA,
    unslideIsoB, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom,
    Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc,
    Category.comp_id, Category.id_comp, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id]
  bicategory

end

end TwoDualizableData

end Cattrace
