import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.GenericLemmas.Defs

/-!
# Part H: the cube lemma (1) `hsGen_swapBoxSink` (body by group 2)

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

/-- **Swap under `− ⊗ U` = the engine's `blockInterchange` at the composite sink event** (rung `hsL_A3`, rows A1-A3 with the dictionary
pieces of `connHead`; the mirrors `hsL_C8`, `hsL_C11`, `hsL_C18` read it backwards): the hand's box moves through the dictionaries equal the
engine's `swap` (`hsGenSwapStep1 = blockInterchange f (assocInv Y₁ Y₂ T ≫ (E ⊗ₘ 𝟙 T) ≫ lunit T)`, splice kind 2→2 at depth 0). -/
theorem hsGen_swapBoxSink (X Y₁ Y₂ T : B) (f : X ⟶ X) (E : Y₁ ⊗ Y₂ ⟶ unitObj B) :
    (hsGenSwapHand X Y₁ Y₂ T f E).hom ≫ (whiskerLeftIso (f ⊗ₘ 𝟙 (Y₁ ⊗ (Y₂ ⊗ T))) (hsGenSwapSinkDict X Y₁ Y₂ T E)).hom =
      (whiskerRightIso (hsGenSwapSinkDict X Y₁ Y₂ T E) (f ⊗ₘ 𝟙 T)).hom ≫ (hsGenSwapStep1 X Y₁ Y₂ T f E).hom := by
  -- Throughout, the squares are read as transports of the box `f` along the sink (`x ≫ s ≅ s ≫ y` with `x`, `y`
  -- the two whiskerings of `f`), and the dictionary cells as modifications between them (`IsModif`).
  -- (K) the hand's `a•_{(U_X, E, U_T)}` is a modification between the transports along the two sink forms
  -- (`assocInvNat_mid_isModif` read through `IsModif.hex_of_compNat`, the unit constraints by `tensorIdRight_isModif_mid`).
  have hK : IsModif
      (compNat (blockInterchange f (E ⊗ₘ 𝟙 T)).symm
        (whiskerRightIso (tensorIdRight f (unitObj B) T).symm (assocInv X (unitObj B) T) ≪≫
          assocInvNat f (𝟙 (unitObj B)) (𝟙 T)))
      (compNat ((assocInvNat f (𝟙 (Y₁ ⊗ Y₂)) (𝟙 T)).symm ≪≫
          whiskerRightIso (tensorIdRight f (Y₁ ⊗ Y₂) T) (assocInv X (Y₁ ⊗ Y₂) T)).symm
        (tensorRightComp (𝟙 X ⊗ₘ E) (f ⊗ₘ 𝟙 (unitObj B)) T ≪≫
          (tensorFun B).map₂Iso (Iso.prod (blockInterchange f E) (Iso.refl (𝟙 T))) ≪≫
          (tensorRightComp (f ⊗ₘ 𝟙 (Y₁ ⊗ Y₂)) (𝟙 X ⊗ₘ E) T).symm).symm)
      (assocInvNat (𝟙 X) E (𝟙 T)).hom (assocInvNat (𝟙 X) E (𝟙 T)).hom := by
    have hQ : (tensorRightComp (𝟙 X ⊗ₘ E) (f ⊗ₘ 𝟙 (unitObj B)) T ≪≫
          (tensorFun B).map₂Iso (Iso.prod (blockInterchange f E) (Iso.refl (𝟙 T))) ≪≫
          (tensorRightComp (f ⊗ₘ 𝟙 (Y₁ ⊗ Y₂)) (𝟙 X ⊗ₘ E) T).symm) =
        whiskerNatRight (blockInterchange f E) (𝟙 T) :=
      trComp₂₂_eq_whiskerNatRight (blockInterchange f E) T
    rw [hQ]
    have hex := congrArg Iso.hom (IsModif.hex_of_compNat (assocInvNat f (𝟙 (unitObj B)) (𝟙 T))
      (assocInvNat f (𝟙 (Y₁ ⊗ Y₂)) (𝟙 T)) (assocInvNat_mid_isModif f E T))
    have hP := congrArg Iso.hom (IsModif.conj_eq (tensorIdRight_isModif_mid f E T))
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, squarePaste_hom,
      Category.assoc] at hex hP
    rw [hP] at hex
    simp only [comp_whiskerRight, Category.assoc] at hex
    refine IsModif.symm (θ := (assocInvNat (𝟙 X) E (𝟙 T)).symm) (θ' := (assocInvNat (𝟙 X) E (𝟙 T)).symm) ?_
    unfold IsModif
    rw [eq_comm, ← Iso.eq_inv_comp, ← Category.assoc, ← Iso.comp_inv_eq]
    simp only [compNat, Iso.trans_inv, Iso.symm_inv, Iso.symm_hom, Iso.trans_hom, whiskerRightIso_inv,
      whiskerLeftIso_inv, whiskerRightIso_hom, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    rw [← cancel_mono ((tensorIdRight f (Y₁ ⊗ Y₂) T).inv ▷ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 T)) ≫ assocInv X (unitObj B) T))]
    simp only [Category.assoc]
    rw [whisker_exchange (tensorIdRight f (Y₁ ⊗ Y₂) T).inv (assocInvNat (𝟙 X) E (𝟙 T)).inv,
      associator_naturality_left_assoc, hom_inv_whiskerRight_assoc, ← hex]
    bicategory
  -- (μ) the dictionary's `μ`-cell (`varTgtFirst (assocCounit X I T) (middleTwoUnitor X T)`) is a modification between
  -- the transport along `a• ⊙ (R_X ⊗ U_T)` and the interchange with `U_X ⊗ L_T` (`middleTwoUnitor_isModif`, the counit of `a`,
  -- `lunitNat_id`; the unit constraint `tensorIdRight` by `IsModif.preWhisker`).
  have hL2 : IsModif
      (compNat (whiskerRightIso (tensorIdRight f (unitObj B) T).symm (assocInv X (unitObj B) T) ≪≫
          assocInvNat f (𝟙 (unitObj B)) (𝟙 T))
        (tensorRightComp (runit X) f T ≪≫ (tensorFun B).map₂Iso (Iso.prod (runitNat f).symm (Iso.refl (𝟙 T))) ≪≫
          (tensorRightComp (f ⊗ₘ 𝟙 (unitObj B)) (runit X) T).symm).symm)
      (blockInterchange f (lunit T)).symm
      (whiskerLeftIso (assocInv X (unitObj B) T) (middleTwoUnitor X T) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (assocCounit X (unitObj B) T) (𝟙 X ⊗ₘ lunit T) ≪≫ λ_ _).hom
      (whiskerLeftIso (assocInv X (unitObj B) T) (middleTwoUnitor X T) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (assocCounit X (unitObj B) T) (𝟙 X ⊗ₘ lunit T) ≪≫ λ_ _).hom := by
    have h := middleTwoUnitor_isModif f (𝟙 T)
    unfold middleTwoUnitorSrcNat middleTwoUnitorTgtNat at h
    have h2 := IsModif.preWhisker (IsModif.varTgtFirst (assocCounit_isModif f (𝟙 (unitObj B)) (𝟙 T)) h)
      (tensorIdRight f (unitObj B) T).symm
    refine IsModif.congr_sq h2 ?_ ?_
    · rw [compNat_whiskerRight]
      congr 1
      rw [← trComp₂₂_eq_whiskerNatRight]
      ext
      simp [trComp₂₂, trWhisk]
    · rw [lunitNat_id, whiskerNatLeft_unitSwapIso', Iso.refl_symm, map₂Iso_prod_refl, whiskerLeftIso_refl',
        Iso.trans_refl]
      have e : (tensorFun B).map₂Iso (Iso.prod (Iso.refl f) ((tensorFun B).mapId (unitObj B, T))) =
          tensorIdRight f (unitObj B) T := rfl
      rw [e]
      ext
      simp
  -- the engine's interchange at a composite event is the pasting of the interchanges (`blockInterchange_comp_right`)
  have hsplit : ∀ {Y Y' Y'' : B} (g₁ : Y ⟶ Y') (g₂ : Y' ⟶ Y''),
      IsModif (compNat (blockInterchange f g₁).symm (blockInterchange f g₂).symm)
        (blockInterchange f (g₁ ≫ g₂)).symm (tensorLeftComp X g₁ g₂).hom (tensorLeftComp X g₁ g₂).hom := by
    intro Y Y' Y'' g₁ g₂
    refine IsModif.congr_sq (IsModif.of_conj (tensorLeftComp X g₁ g₂) (tensorLeftComp X g₁ g₂)
      (blockInterchange f (g₁ ≫ g₂)).symm) ?_ rfl
    rw [blockInterchange_comp_right, compNat_symm_symm]
    ext
    simp
  -- the three dictionary pieces as modifications
  have hD1 := IsModif.whiskerLeft (blockInterchange f (assocInv Y₁ Y₂ T)).symm
    (IsModif.whiskerRight (IsModif.symm (θ := assocInvNat (𝟙 X) E (𝟙 T)) (θ' := assocInvNat (𝟙 X) E (𝟙 T)) hK)
      (tensorRightComp (runit X) f T ≪≫ (tensorFun B).map₂Iso (Iso.prod (runitNat f).symm (Iso.refl (𝟙 T))) ≪≫
        (tensorRightComp (f ⊗ₘ 𝟙 (unitObj B)) (runit X) T).symm).symm)
  have hD2 := IsModif.whiskerLeft
    (compNat (blockInterchange f (assocInv Y₁ Y₂ T)).symm (blockInterchange f (E ⊗ₘ 𝟙 T)).symm) hL2
  have hD3 := IsModif.trans
    (A := whiskerLeftIso (𝟙 X ⊗ₘ assocInv Y₁ Y₂ T) (tensorLeftComp X (E ⊗ₘ 𝟙 T) (lunit T)))
    (A' := whiskerLeftIso (𝟙 X ⊗ₘ assocInv Y₁ Y₂ T) (tensorLeftComp X (E ⊗ₘ 𝟙 T) (lunit T)))
    (B := tensorLeftComp X (assocInv Y₁ Y₂ T) ((E ⊗ₘ 𝟙 T) ≫ lunit T))
    (B' := tensorLeftComp X (assocInv Y₁ Y₂ T) ((E ⊗ₘ 𝟙 T) ≫ lunit T))
    (IsModif.whiskerLeft (blockInterchange f (assocInv Y₁ Y₂ T)).symm (hsplit (E ⊗ₘ 𝟙 T) (lunit T)))
    (hsplit (assocInv Y₁ Y₂ T) ((E ⊗ₘ 𝟙 T) ≫ lunit T))
  -- the whole dictionary is a modification from the hand's square to the engine's (`≪⊗≫` junctions by coherence)
  have main : IsModif (hsGenSwapHand X Y₁ Y₂ T f E).symm (hsGenSwapStep1 X Y₁ Y₂ T f E).symm
      (hsGenSwapSinkDict X Y₁ Y₂ T E).hom (hsGenSwapSinkDict X Y₁ Y₂ T E).hom := by
    unfold hsGenSwapSinkDict hsGenSwapStep1
    refine IsModif.bicategoricalIsoComp (IsModif.id _) ?_
      (IsModif.bicategoricalIsoComp hD1 ?_ (IsModif.bicategoricalIsoComp hD2 ?_
        (IsModif.bicategoricalIsoComp hD3 ?_ (IsModif.id _))))
    all_goals
      unfold IsModif
      simp only [hsGenSwapHand, compNat, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
        BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
        BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
        Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
        whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight,
        id_whiskerRight, whiskerLeft_id]
    all_goals bicategory
  have h := main.eq
  simp only [Iso.symm_hom] at h
  rw [whiskerLeftIso_hom, whiskerRightIso_hom, ← Iso.eq_inv_comp, ← Category.assoc, ← Iso.comp_inv_eq]
  exact h


end

end TwoDualizableData

end Cattrace
