import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose.G1UpperB

-- TRIAL-7 PATCH (maintainer, 2026-11-14): under G2's Defs/re-bind set (coord/changes/three_block_canonical_defs.md) the
-- cast-kit proofs of this module elaborate through the re-homed cells and exceed the default heartbeats (whnf timeout at
-- 200000, l. 32). Proof budget only; declaration-level `set_option … in` lines keep their values; no statement changes.
set_option maxHeartbeats 4000000

/-!
# Transport (B): `σ^{top}_1 ; ω^{bot}_3 = ω^{top}_1 ; T^{top}_1` (G1, lem_shadow_three_block_swaps_compose_lower)

The top swap of the passenger form, conjugated by the openings `ω`, is the intrinsic top swap `T^{top}_1`
(`stbs_swapTopIntrinsic`) of the necklace (node steps S1-S7 for the top swap). The proof erases both sides to their normal
forms (every structure cell a cast except the interchangers and the pseudonaturality cells of the braiding; the openings
`innerOpen`, `closeOpen` stay opaque), assembles them with the generic cores (`stbs_lhsB_core`, `stbs_rhsB_core`, `stbs_glue`),
and closes the upper chain by identity (i_B) (`stbs_upperB_core` with the phases of `G1UpperB`) and the lower chain by identity
(ii_B) (`stbs_lowerB_core` with the join and split of `G1LowerB`). This module adds the cast facts the erasure needs (S7: the
unit swap cells and the swap block of the top swap are casts, by the kit closure).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

section Casts

/-- S7: the swap block `swapTopBlock` is a cast (kit closure). -/
theorem stbs_isCast_swapTopBlock (X X' Y Y' Z Z' : B) : IsCastIso (swapTopBlock X X' Y Y' Z Z') := by
  unfold swapTopBlock; kit_closure

/-- S7: the unit prefix cell `unitSwapTopPre` is a cast. -/
theorem stbs_isCast_unitSwapTopPre : IsCastIso (unitSwapTopPre B) := by unfold unitSwapTopPre; kit_closure

/-- S7: the unit suffix cell `unitSwapTopSuf` is a cast. -/
theorem stbs_isCast_unitSwapTopSuf : IsCastIso (unitSwapTopSuf B) := by unfold unitSwapTopSuf; kit_closure

end Casts

variable {R S P : B} (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

set_option maxHeartbeats 4000000 in
/-- **Transport (B).** `σ^{top}_1 ; ω^{bot}_3 = ω^{top}_1 ; T^{top}_1` for the top swap of the necklace at
`(dR, dS, dP; M, N, Q)`. -/
theorem stbs_transportB :
    (sigmaTop dR dS dP M N Q).hom ≫ (omegaBot dP dR dS Q M N).hom =
      (omegaTop dR dS dP M N Q).hom ≫ (stbs_swapTopIntrinsic dR dS dP M N Q).hom := by
  simp only [sigmaTop, sigmaLower, omegaTop, omegaBot, omegaTopOpen, omegaTopOpenRest, omegaTopClose, omegaBotOpen,
    omegaBotOpenRest, omegaBotClose, omegaTopTail, omegaBotTail, evalTail, s4, s1, s2, stbs_swapTopIntrinsic,
    PrelaxFunctor.mapFunctor_map,
    bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    eqToIso.hom, eqToIso.inv, Functor.mapIso_hom,
    Iso.prod_hom, Category.id_comp, Category.comp_id,
    Category.assoc, Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight,
    Bicategory.id_whiskerRight, Bicategory.Strict.associator_eqToIso,
    (isCast_strandShiftSecond _ _ _ _ _ _).eq_eqToHom, (isCast_strandShiftFirst _ _ _ _ _ _).eq_eqToHom,
    (isCast_tensorIdCompLeft_assocInv _ _).inv.eq_eqToHom,
    (isCast_tensorIdCompLeft_assoc _ _).inv.eq_eqToHom,
    (isCast_tensorIdCompLeft_assocInv_tensorId _ _).inv.eq_eqToHom,
    (isCast_compTensorLeftId _ _ _).eq_eqToHom, (isCast_compTensorLeftId _ _ _).inv.eq_eqToHom,
    (isCast_tensorIdCompRight _ _ _).eq_eqToHom, (isCast_tensorIdCompRight _ _ _).inv.eq_eqToHom,
    (isCast_compTensorRightId_lunit _ _).inv.eq_eqToHom,
    (isCast_tensorLeftComp₃ _ _ _ _).eq_eqToHom, (isCast_tensorRightComp₃ _ _ _ _).eq_eqToHom,
    (isCast_lunitUnitMerge (B := B)).eq_eqToHom, (isCast_assocNat _ _ _).eq_eqToHom,
    (isCast_cyclicShiftBraid _ _ _ _).eq_eqToHom, (isCast_braidUnitLunitInvIso (B := B)).inv.eq_eqToHom,
    (isCast_braidUnitLunitIso (B := B)).eq_eqToHom,
    (isCast_tensorIdCompLeft_lunitInv _ _).inv.eq_eqToHom,
    (isCast_tensorLeftComp _ _ _).inv.eq_eqToHom,
    (isCast_tensorRightComp _ _ _).inv.eq_eqToHom,
    (isCast_blockUnitMerge _ _).eq_eqToHom, (isCast_blockUnitMerge _ _).inv.eq_eqToHom,
    (isCast_blockInterchange_assocInv_fst _ _ _ _).inv.eq_eqToHom,
    (isCast_blockInterchange_assocInv_snd _ _ _ _).eq_eqToHom,
    (isCast_omegaBotRebracketFront _ _ _ _ _ _).eq_eqToHom, (isCast_omegaBotRebracketBack _ _ _ _ _ _).eq_eqToHom,
    (stbs_isCast_unitSwapTopPre (B := B)).eq_eqToHom, (stbs_isCast_unitSwapTopSuf (B := B)).eq_eqToHom,
    (stbs_isCast_swapTopBlock _ _ _ _ _ _).eq_eqToHom,
    stbs_tgtNat_inv_eq,
    eqToHom_trans, eqToHom_refl, whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans_assoc]
  refine ((stbs_lhsB_core _ _ _ _ _ _ _ _ ?hbl ?hGM ?hVC ?hrest).trans (stbs_glue _ _ ?j ?j' ?hU ?hL)).trans
    (stbs_rhsB_core _ _ _ _ _ _ _ _ _
      ((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫ cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual)
      ?hUp ?hLow ?h').symm
  case hbl => exact stbs_bl
  case hGM => exact tensorHom_eq_comp _ _
  case hVC => exact (isCast_tensorIdCompRight dP.coev (lunitInv (unitObj B)) _).choose.symm
  case hrest =>
    rw [comp_tensorHom_id ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)), comp_tensorHom_id (assocInv (P ⊗ dS.dual) S dR.dual)]
  case hUp => exact stbs_trB_hUp dR dS dP M N Q
  case hLow => exact stbs_trB_hLow dR dS dP
  case h' => exact stbs_trB_h' dR dS dP M N Q
  case j =>
    have h := stbs_lowB_junction dR dS dP M N Q
    simp only [stbs_lowB_XT, stbs_lowB_XA, Category.assoc] at h ⊢
    exact h
  case j' =>
    have h := (stbs_lowB_junction dR dS dP M N Q).symm
    simp only [stbs_lowB_XT, stbs_lowB_XA, Category.assoc] at h ⊢
    exact h
  case hL =>
    refine stbs_lowerB_core _ _ _ _ _ _ _ (stbs_lowB_join dR dS dP M N Q)
      (braidNat_natural_inv (closeOpen dP dS).hom (𝟙 dR.ev)) (stbs_lowB_split dR dS dP) stbs_bl
      (stbs_lowB_ctx dR dS dP M N Q) (stbs_lowB_X3' dR dS dP M N Q) ?hli
    case hli => rfl
  case hU =>
    exact stbs_upperB_core _ _ _ _ _ _ _ _ _ _ _ _ _ _ (stbs_upB_phase1 dR dS dP M N Q)
      (braidNat_natural_inv (dR.innerOpen dS M N).hom (𝟙 dP.coev)) (stbs_upB_phase3 dR dS dP M N Q) braid_unit_unit
      (BraidedMonoidalBicategoryHexStruct.braid_natural_id_fst (X := P ⊗ dR.dual) (Q ⊗ₘ 𝟙 dP.dual)).symm
      (isCast_cyclicShiftBraid R dR.dual P dP.dual).choose

end Cattrace.ShadowDatum
