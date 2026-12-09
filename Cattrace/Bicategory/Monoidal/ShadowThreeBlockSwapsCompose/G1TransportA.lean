import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose.G1UpperA

-- TRIAL-7 PATCH (maintainer, 2026-11-14): under G2's Defs/re-bind set (coord/changes/three_block_canonical_defs.md) the
-- cast-kit proofs of this module elaborate through the re-homed cells and exceed the default heartbeats (its sibling
-- G1TransportB failed at whnf, 200000). Proof budget only; declaration-level `set_option … in` lines keep their values.
set_option maxHeartbeats 4000000

/-!
# Transport (A): `σ^{bot}_j ; ω^{top}_{j+1} = ω^{bot}_j ; T^{bot}_j` (G1, lem_shadow_three_block_swaps_compose_lower)

The swap `σ^{bot}_j` of the passenger form, conjugated by the openings `ω`, is the intrinsic swap `T^{bot}_j`
(`stbs_swapBotIntrinsic`) of the necklace (node steps S1-S7 for the bottom swaps; nothing depends on `j`, so one theorem
in `dR dS dP M N Q` serves both). The proof erases both sides to their normal forms (every structure cell a cast except
the interchangers and the pseudonaturality cells of the braiding; the openings `innerOpen`, `closeOpen` stay opaque),
assembles them with the generic cores (`stbs_lhsA_core`, `stbs_rhsA_core`, `stbs_glue`), and closes the upper chain by
identity (i) (`stbs_upperA_core` with the phases of `G1UpperA`) and the lower chain by identity (ii) (`stbs_lowerA_core`
with the join and split of `G1LowerA`). This module adds the cast facts the erasure needs (S7: the unit swap cells, the
swap block and the first-strand form of `cyclicShiftThree` are casts, by the kit closure) and the 1-cell facts at the
junctions of the two chains.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

section Casts

/-- S7: the swap block `swapBotBlock` is a cast (kit closure). -/
theorem stbs_isCast_swapBotBlock (X X' Y Y' Z Z' : B) : IsCastIso (swapBotBlock X X' Y Y' Z Z') := by
  unfold swapBotBlock; kit_closure

/-- S7: the unit prefix cell `unitSwapBotPre` is a cast. -/
theorem stbs_isCast_unitSwapBotPre : IsCastIso (unitSwapBotPre B) := by unfold unitSwapBotPre; kit_closure

/-- S7: the unit suffix cell `unitSwapBotSuf` is a cast. -/
theorem stbs_isCast_unitSwapBotSuf : IsCastIso (unitSwapBotSuf B) := by unfold unitSwapBotSuf; kit_closure

/-- The first-strand form of the three-fold cyclic shift is a cast. -/
theorem stbs_isCast_cyclicShiftThreeFirstIso (X X' Y Y' Z Z' : B) :
    IsCastIso (cyclicShiftThreeFirstIso X X' Y Y' Z Z') := by
  unfold cyclicShiftThreeFirstIso; kit_closure

end Casts

variable {R S P : B} (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

section Facts

/-- The distribution of `c_R ⊗ innerOpen` into letters (`tensorHom_eq_comp`, Gray's `id_tensorHom_comp`, the cast
interchange of `c_R` with `L•`). -/
theorem stbs_trA_h5 : (dR.coev ⊗ₘ (lunitInv (unitObj B) ≫ (dP.coev ⊗ₘ dS.coev) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ≫
      assocInv (R ⊗ dP.dual) P dS.dual ≫ (dP.blockClose R ⊗ₘ 𝟙 dS.dual))) =
    (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dR.coev ⊗ₘ (dP.coev ⊗ₘ dS.coev)) ≫
      (𝟙 (R ⊗ dR.dual) ⊗ₘ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual))) ≫
      (𝟙 (R ⊗ dR.dual) ⊗ₘ assocInv (R ⊗ dP.dual) P dS.dual) ≫ (𝟙 (R ⊗ dR.dual) ⊗ₘ (dP.blockClose R ⊗ₘ 𝟙 dS.dual)) := by
  have hc : (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dR.coev ⊗ₘ 𝟙 (unitObj B ⊗ unitObj B)) =
      (dR.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (R ⊗ dR.dual) ⊗ₘ lunitInv (unitObj B)) :=
    (isCast_blockInterchange_lunitInv_snd dR.coev (unitObj B)).choose
  rw [tensorHom_eq_comp dR.coev (lunitInv (unitObj B) ≫ _), tensorHom_eq_comp dR.coev (dP.coev ⊗ₘ dS.coev)]
  simp only [id_tensorHom_comp, Category.assoc, reassoc_of% hc]

/-- The junction: the opened braid route and the direct route agree (Θ at the compound block, the strand shift,
QS.2, T5), in the right-associated spelling. -/
theorem stbs_upA_junction :
    lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dR.coev ⊗ₘ (dP.coev ⊗ₘ dS.coev)) ≫
        ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual))) ≫ braid (S ⊗ dR.dual) ((R ⊗ dP.dual) ⊗ (P ⊗ dS.dual)) ≫
        assoc (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫
        (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ≫
        (((𝟙 dR.dual ⊗ₘ dP.blockClose R) ≫ dR.ev) ⊗ₘ dS.ev) ≫ lunit (unitObj B) =
      lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dR.coev ⊗ₘ (dP.coev ⊗ₘ dS.coev)) ≫
        ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual))) ≫ (𝟙 (S ⊗ dR.dual) ⊗ₘ assocInv (R ⊗ dP.dual) P dS.dual) ≫
        (𝟙 (S ⊗ dR.dual) ⊗ₘ (dP.blockClose R ⊗ₘ 𝟙 dS.dual)) ≫ cyclicShift S dS.dual R dR.dual ≫
        braid (dS.dual ⊗ S) (dR.dual ⊗ R) ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) := by
  have hctx := stbs_lowA_ctx dR dS dP
  have hss := (isCast_strandShiftSecond S dS.dual R dR.dual ((R ⊗ dP.dual) ⊗ P) (dP.blockClose R)).choose
  have hbu : (𝟙 (dS.dual ⊗ S) ⊗ₘ (𝟙 dR.dual ⊗ₘ dP.blockClose R)) ≫ braid (dS.dual ⊗ S) (dR.dual ⊗ R) =
      braid (dS.dual ⊗ S) (dR.dual ⊗ ((R ⊗ dP.dual) ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ dP.blockClose R) ⊗ₘ 𝟙 (dS.dual ⊗ S)) :=
    BraidedMonoidalBicategoryHexStruct.braid_natural_id_fst (X := dS.dual ⊗ S) (𝟙 dR.dual ⊗ₘ dP.blockClose R)
  have htr := stbs_upA_tr dR dS dP
  generalize cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual = Pb at hctx ⊢
  generalize cyclicShift S dS.dual ((R ⊗ dP.dual) ⊗ P) dR.dual = Pr at hctx hss ⊢
  generalize cyclicShift S dS.dual R dR.dual = P' at hss ⊢
  rw [reassoc_of% hctx, reassoc_of% hss, reassoc_of% hbu, reassoc_of% htr]

/-- The right side's prefix of the upper chain: unit letters and the 3-fold tensor pulled across the associators. -/
theorem stbs_trA_hUp : (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ≫
      (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) =
    (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ braid (unitObj B) (unitObj B ⊗ unitObj B) ≫ ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ≫
      assoc (P ⊗ dP.dual) (S ⊗ dS.dual) (R ⊗ dR.dual) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫
      assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) := by
  have h := tensorHom_assoc_comp_assoc (Q ⊗ₘ 𝟙 dP.dual) (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)
  have h2 := assoc_comp_assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual)
  rw [← reassoc_of% h, reassoc_of% h2]
  simp only [lunitInv_eqToHom, eqToHom_tensorHom_id, id_tensorHom_eqToHom, braid_unit_fst, eqToHom_trans_assoc]

/-- The right side's suffix of the lower chain: `cyclicShiftThree` through its first-strand form, the evaluation tail and the
unit interchanger. -/
theorem stbs_trA_hLow : cyclicShiftThree R dR.dual P dP.dual S dS.dual ≫ (dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫
      lunit (unitObj B) =
    (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫
      cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ≫
      ((assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P ≫
        (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) ⊗ₘ dS.ev) ≫ lunit (unitObj B) := by
  have hc' := (stbs_isCast_cyclicShiftThreeFirstIso R dR.dual P dP.dual S dS.dual).choose
  have he : ((dR.ev ⊗ₘ dP.ev) ⊗ₘ dS.ev) ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B) =
      assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ (dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫
        lunit (unitObj B) := (isCast_evalTail dR dS dP).choose
  have hL : (𝟙 (unitObj B ⊗ unitObj B) ⊗ₘ dS.ev) ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) =
      (lunit (unitObj B) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ (𝟙 (unitObj B) ⊗ₘ dS.ev) := (isCast_blockInterchange_lunit_fst (unitObj B) dS.ev).choose
  simp only [cyclicShiftThreeFirst] at hc'
  rw [← hc']
  generalize cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual = Pb
  simp only [tensorHom_eq_comp (assocInv dR.dual (R ⊗ dP.dual) P ≫ _) dS.ev, comp_tensorHom_id, Category.assoc]
  rw [← he, tensorHom_eq_comp (dR.ev ⊗ₘ dP.ev) dS.ev]
  simp only [Category.assoc, reassoc_of% hL]

end Facts

set_option maxHeartbeats 4000000 in
/-- **Transport (A).** `σ^{bot}_j ; ω^{top}_{j+1} = ω^{bot}_j ; T^{bot}_j` for the bottom swap of the necklace at
`(dR, dS, dP; M, N, Q)`; the instance at `(dS, dP, dR; N, Q, M)` is the case `j = 2`. -/
theorem stbs_transportA :
    (sigmaBot dR dS dP M N Q).hom ≫ (omegaTop dS dP dR N Q M).hom =
      (omegaBot dR dS dP M N Q).hom ≫ (stbs_swapBotIntrinsic dR dS dP M N Q).hom := by
  simp only [sigmaBot, sigmaLower, omegaTop, omegaBot, omegaTopOpen, omegaTopOpenRest, omegaTopClose, omegaBotOpen,
    omegaBotOpenRest, omegaBotClose, omegaTopTail, omegaBotTail, evalTail, s4, s1, s2, stbs_swapBotIntrinsic,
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
    (stbs_isCast_unitSwapBotPre (B := B)).eq_eqToHom, (stbs_isCast_unitSwapBotSuf (B := B)).eq_eqToHom,
    (stbs_isCast_swapBotBlock _ _ _ _ _ _).eq_eqToHom,
    stbs_botNat_inv_eq,
    eqToHom_trans, eqToHom_refl, whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans_assoc]
  refine ((stbs_lhsA_core _ _ _ _ _ _ _ _ _ ?hbl ?h4 ?h5 ?h6).trans (stbs_glue _ _ ?j ?j' ?hU ?hL)).trans
    (stbs_rhsA_core _ _ _ _ _ _ _ _
      (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)))
      ?hUp ?hLow ?h').symm
  case hL =>
    exact stbs_lowerA_core _ _ _ _ _ _ _ (stbs_lowA_join dR dS dP (stbs_lowA_k₁ dR dS dP))
      (braidNat_natural_inv (𝟙 dS.ev) (closeOpen dR dP).hom) (stbs_lowA_split dR dS dP) stbs_bl (stbs_lowA_ctx dR dS dP) rfl stbs_li
  case hbl => exact stbs_bl
  case hU =>
    exact stbs_upperA_core _ _ _ _ _ _ _ _ _ _ _ _ _ _ (stbs_upA_phase1 dR dS dP M N Q)
      (braidNat_natural_inv (𝟙 dR.coev) (innerOpen dS dP N Q).hom) (stbs_upA_phase3 dR dS dP M N Q)
      (tensorHom_eq_comp _ _) braid_unit_unit (BraidedMonoidalBicategoryHexStruct.braid_natural_id_snd (M ⊗ₘ 𝟙 dR.dual)).symm
      (by rw [← Category.assoc, (isCast_compTensorLeftId dR.coev dS.coev _).choose]) (isCast_cyclicShiftBraid _ _ _ _).choose
  case h4 => rw [← Category.assoc, (isCast_compTensorLeftId dR.coev dS.coev _).choose]
  case h5 => exact stbs_trA_h5 dR dS dP N Q
  case h6 => exact (isCast_blockInterchange_assocInv_snd (M ⊗ₘ 𝟙 dR.dual) (R ⊗ dP.dual) P dS.dual).choose
  case h' => exact (tensorHom_assoc_comp_assoc _ _ _).symm
  case hUp => exact stbs_trA_hUp dR dS dP M N Q
  case hLow => exact stbs_trA_hLow dR dS dP
  case j =>
    have h := stbs_upA_junction dR dS dP M N Q
    generalize cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual = Pb at h ⊢
    generalize cyclicShift S dS.dual R dR.dual = P' at h ⊢
    simp only [Category.assoc] at h ⊢
    exact h
  case j' =>
    have h := (stbs_upA_junction dR dS dP M N Q).symm
    generalize cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual = Pb at h ⊢
    generalize cyclicShift S dS.dual R dR.dual = P' at h ⊢
    simp only [Category.assoc] at h ⊢
    exact h

end Cattrace.ShadowDatum
