import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsComposeUpper.G1LowerTopMirror
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsComposeUpper.G1CoreMirror
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsComposeUpper.G1UpperTopMirror
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose.G1CoreA
import Cattrace.Paper.ShadowThreeBlockOpeningUpper.Dictionary.ThreeBlock
import Cattrace.Paper.ThreeBlockCyclicShiftCompatMirrorCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

-- TRIAL-6 PATCH (maintainer, 2026-11-13): under the in-place generalization set (coord/changes/weak_generalization.md)
-- the cast-kit proofs of this family elaborate through the weak-class projections and exceed the default heartbeats
-- (whnf / tactic-execution timeouts at 200000 in G1Compose, G1ComposeMirror, G1TransportTopMirror, G1TransportBotMirror).
-- Proof budget only; declaration-level `set_option … in` lines keep their own values; no statement changes.
set_option maxHeartbeats 4000000

/-!
# The upper transport of `Σ°^{top}`: `Σ°^{top}_1 = T°^{top}_1` (G1, lem_shadow_three_block_swaps_compose_upper, (A)/(B))

`σ°^{top}_1 ; ω°^{bot}_3 = ω°^{top}_1 ; T°^{top}_1` (`stbsm_transportTop`), hence `Σ°^{top}_1 = (ω°^{top}_1)⁻¹ ; σ°^{top}_1 ;
ω°^{bot}_3 = T°^{top}_1`. The mirror of the lower hand's transport (A) `Σ^{bot}_j = T^{bot}_j`: under the quasistrict ruling
the Σ's of the mirrored openings sit where the lower side's other opening has them, so the erased left side is sorted by
the lower's `stbs_lhsA_core` as it is, the erased right side by `stbsm_rhsA_core` (`G1CoreMirror`), and `stbs_glue` splits the
junction into the two local identities: the lower one is `G1LowerTopMirror`, the upper one `stbsm_upperT` (the C/box level,
the mirror of the lower's `G1UpperA`). The seven 1-cell facts of the sorting and the two junction equations are proved here.
-/
universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum
open MonoidalBicategory BraidedMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid
variable {R S P : B} (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-! ### The seven 1-cell facts of the sorting (`stbs_lhsA_core`'s `hbl`, `h₄'`, `h₅'`, `h₆'`; `stbsm_rhsA_core`'s `hUp`,
`hLow`, `h'`) -/

private theorem stbsm_T_h4 :
    (dP.coev ⊗ₘ dR.coev) ≫ (𝟙 (dP.dual ⊗ P) ⊗ₘ (𝟙 dR.dual ⊗ₘ (M ≫ dS.T ≫ N))) ≫ ((𝟙 dP.dual ⊗ₘ Q) ⊗ₘ 𝟙 (dR.dual ⊗ P)) =
      (dP.coev ⊗ₘ (dR.coev ≫ (𝟙 dR.dual ⊗ₘ (M ≫ dS.T ≫ N)))) ≫ ((𝟙 dP.dual ⊗ₘ Q) ⊗ₘ 𝟙 (dR.dual ⊗ P)) := by
  rw [← Category.assoc, tensorHom_comp_id_tensorHom]

private theorem stbsm_T_h5 :
    (tensorFun B).map (dP.coev, runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫
        assoc dR.dual S (dS.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P)) =
      (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dR.coev ⊗ₘ dS.coev)) ≫
        (𝟙 (dP.dual ⊗ P) ⊗ₘ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))) ≫ (𝟙 (dP.dual ⊗ P) ⊗ₘ assoc dR.dual S (dS.dual ⊗ P)) ≫
        (𝟙 (dP.dual ⊗ P) ⊗ₘ (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P)) := by
  show dP.coev ⊗ₘ (runitInv (unitObj B) ≫ _) = _
  rw [tensorHom_eq_comp dP.coev, tensorHom_eq_comp dP.coev (dR.coev ⊗ₘ dS.coev)]
  simp only [id_tensorHom_comp, Category.assoc]
  rw [runitInv_eqToHom, reassoc_of% (isCast_interchanger_eqToHom_snd dP.coev (tensorObj_unit (unitObj B)).symm).choose]

private theorem stbsm_T_h6 :
    (𝟙 (dP.dual ⊗ P) ⊗ₘ assoc dR.dual S (dS.dual ⊗ P)) ≫ ((𝟙 dP.dual ⊗ₘ Q) ⊗ₘ 𝟙 (dR.dual ⊗ (S ⊗ (dS.dual ⊗ P)))) =
      ((𝟙 dP.dual ⊗ₘ Q) ⊗ₘ 𝟙 ((dR.dual ⊗ S) ⊗ (dS.dual ⊗ P))) ≫ (𝟙 (dP.dual ⊗ R) ⊗ₘ assoc dR.dual S (dS.dual ⊗ P)) := by
  rw [assoc_eqToHom]
  exact ((isCast_interchanger_eqToHom_snd (𝟙 dP.dual ⊗ₘ Q) (tensorObj_assoc dR.dual S (dS.dual ⊗ P))).choose).symm

private theorem stbsm_T_hUp :
    (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫
        (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) =
      (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
        ((assoc (unitObj B) (unitObj B) (unitObj B) ≫
            (braid (unitObj B) (unitObj B ⊗ unitObj B) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)) ≫
              assoc (dR.dual ⊗ R) (dS.dual ⊗ S) (dP.dual ⊗ P)) ≫ assocInv (dR.dual ⊗ R) (dS.dual ⊗ S) (dP.dual ⊗ P)) ≫
        (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) := by
  simp only [Bicategory.Strict.assoc, assoc_eqToHom, assocInv_eqToHom, braid_unit_fst, eqToHom_tensorHom_id, eqToHom_trans,
    eqToHom_refl, Category.id_comp, Category.comp_id, eqToHom_trans_assoc]

private theorem stbsm_T_hLow :
    cyclicShiftThreeMirror R dR.dual P dP.dual S dS.dual ≫ ((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫
        (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B) =
      (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ cyclicShiftMirror R dR.dual (S ⊗ (dS.dual ⊗ P)) dP.dual ≫
        (tensorFun B).map (assoc S (dS.dual ⊗ P) dP.dual ≫ (𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ≫
          assocInv S dS.dual (P ⊗ dP.dual) ≫ (dS.ev ⊗ₘ dP.ev) ≫ runit (unitObj B), dR.ev) ≫ runit (unitObj B) := by
  show _ = _ ≫ _ ≫ ((_ ≫ _ ≫ _ ≫ (dS.ev ⊗ₘ dP.ev) ≫ runit (unitObj B)) ⊗ₘ dR.ev) ≫ runit (unitObj B)
  simp only [cyclicShiftThreeMirror, Category.assoc]
  congr 2
  rw [tensorHom_eq_comp (_ ≫ _) dR.ev, tensorHom_eq_comp (dS.ev ⊗ₘ dP.ev) dR.ev]
  simp only [comp_tensorHom_id, Category.assoc]
  rw [runit_eqToHom (unitObj B),
    ← reassoc_of% (isCast_interchanger_eqToHom_fst (tensorObj_unit (unitObj B)) dR.ev).choose]

private theorem stbsm_T_h' :
    ((assoc (unitObj B) (unitObj B) (unitObj B) ≫
          ((dP.coev ⊗ₘ (dR.coev ⊗ₘ dS.coev)) ≫ braid (dP.dual ⊗ P) ((dR.dual ⊗ R) ⊗ (dS.dual ⊗ S))) ≫
            assoc (dR.dual ⊗ R) (dS.dual ⊗ S) (dP.dual ⊗ P)) ≫ assocInv (dR.dual ⊗ R) (dS.dual ⊗ S) (dP.dual ⊗ P)) ≫
        (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) =
      ((dP.coev ⊗ₘ dR.coev) ⊗ₘ dS.coev) ≫
        ((assoc (dP.dual ⊗ P) (dR.dual ⊗ R) (dS.dual ⊗ S) ≫
            (braid (dP.dual ⊗ P) ((dR.dual ⊗ R) ⊗ (dS.dual ⊗ S)) ≫
              (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ≫
              assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R)) ≫ assocInv (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R)) := by
  simp only [Category.assoc, assoc_comp_assocInv, Category.comp_id]
  rw [reassoc_of% (tensorHom_assoc_comp_assoc dP.coev dR.coev dS.coev)]

/-! ### The junction equations: the two sides' words after the C-level and the box level agree (`stbs_glue`'s `j`, `j'`) -/

/-- The junction: Θ^{mir} at the compound block (`stbsm_lowT_ctx`), the strand shift of `f°` and the one-sided naturality of
the braiding at `f° ⊗ U`. -/
theorem stbsm_lowT_j :
    (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dP.coev ⊗ₘ dR.coev) ⊗ₘ dS.coev)) ≫
        ((assoc (dP.dual ⊗ P) (dR.dual ⊗ R) (dS.dual ⊗ S) ≫
              ((((𝟙 dP.dual ⊗ₘ Q) ⊗ₘ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))) ≫
                  braid (dP.dual ⊗ R) ((dR.dual ⊗ S) ⊗ (dS.dual ⊗ P))) ≫
                assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R))) ≫
            assocInv (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R)) ≫
          ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ cyclicShiftMirror R dR.dual (S ⊗ (dS.dual ⊗ P)) dP.dual) ≫
            (((blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) ≫ dP.ev) ⊗ₘ dR.ev) ≫ runit (unitObj B) =
      (runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dR.coev ⊗ₘ dS.coev))) ≫
        ((𝟙 dP.dual ⊗ₘ Q) ⊗ₘ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))) ≫
          ((𝟙 (dP.dual ⊗ R) ⊗ₘ assoc dR.dual S (dS.dual ⊗ P)) ≫
              (𝟙 (dP.dual ⊗ R) ⊗ₘ (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P)) ≫ cyclicShiftMirror P dP.dual R dR.dual) ≫
            (braid (R ⊗ dR.dual) (P ⊗ dP.dual) ≫ (dP.ev ⊗ₘ dR.ev)) ≫ runit (unitObj B) := by
  have hctx := stbsm_lowT_ctx dR dS dP M N Q
  have hss := (isCast_strandShiftFirstMirror P dP.dual R dR.dual (S ⊗ (dS.dual ⊗ P)) (blockCloseMirror dS P)).choose
  have hb := BraidedMonoidalBicategoryHexStruct.braid_natural_id_fst (X := R ⊗ dR.dual) (blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual)
  have ht := tensorHom_id_comp_tensorHom (blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) dP.ev dR.ev
  generalize cyclicShiftMirror R dR.dual (S ⊗ (dS.dual ⊗ P)) dP.dual = Pb at hctx ⊢
  generalize cyclicShiftMirror (S ⊗ (dS.dual ⊗ P)) dP.dual R dR.dual = Pr at hctx hss ⊢
  generalize cyclicShiftMirror P dP.dual R dR.dual = P' at hss ⊢
  simp only [Category.assoc, ShadowSide.pair] at hctx hss hb ht ⊢
  rw [reassoc_of% hctx, reassoc_of% hss, reassoc_of% hb, reassoc_of% ht]

/-- The junction, read from the right side. -/
theorem stbsm_lowT_j' :
    (runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dR.coev ⊗ₘ dS.coev)) ≫
          ((𝟙 dP.dual ⊗ₘ Q) ⊗ₘ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))) ≫
            (𝟙 (dP.dual ⊗ R) ⊗ₘ assoc dR.dual S (dS.dual ⊗ P)) ≫
              (𝟙 (dP.dual ⊗ R) ⊗ₘ (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P)) ≫ cyclicShiftMirror P dP.dual R dR.dual) ≫
        (braid (R ⊗ dR.dual) (P ⊗ dP.dual) ≫ (dP.ev ⊗ₘ dR.ev)) ≫ runit (unitObj B) =
      (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dP.coev ⊗ₘ dR.coev) ⊗ₘ dS.coev) ≫
            ((assoc (dP.dual ⊗ P) (dR.dual ⊗ R) (dS.dual ⊗ S) ≫
                  ((((𝟙 dP.dual ⊗ₘ Q) ⊗ₘ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))) ≫
                      braid (dP.dual ⊗ R) ((dR.dual ⊗ S) ⊗ (dS.dual ⊗ P))) ≫
                    assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R))) ≫
                assocInv (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R)) ≫
              (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ cyclicShiftMirror R dR.dual (S ⊗ (dS.dual ⊗ P)) dP.dual) ≫
        (((blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) ≫ dP.ev) ⊗ₘ dR.ev) ≫ runit (unitObj B) := by
  have h := stbsm_lowT_j dR dS dP M N Q
  generalize cyclicShiftMirror R dR.dual (S ⊗ (dS.dual ⊗ P)) dP.dual = Pb at h ⊢
  generalize cyclicShiftMirror P dP.dual R dR.dual = P' at h ⊢
  simp only [Category.assoc] at h ⊢
  exact h.symm


/-! ### The cast cells of the intrinsic top swap

Public once, as the lower hand's `stbs_isCast_swapBotBlock`, `stbs_isCast_unitSwapBotPre`, `stbs_isCast_unitSwapBotSuf` in
`G1TransportA`; `G1ComposeMirror` proves them privately for `stbsm_intrinsic_compose` and is to import these when next
touched. -/

/-- `swapTopBlockMirror` is a cast (`kit_closure`). -/
theorem stbsm_isCast_swapTopBlockMirror (X X' Y Y' Z Z' : B) : IsCastIso (swapTopBlockMirror X X' Y Y' Z Z') := by
  unfold swapTopBlockMirror; kit_closure
/-- `unitSwapTopPreMirror` is a cast (`kit_closure`). -/
theorem stbsm_isCast_unitSwapTopPreMirror : IsCastIso (unitSwapTopPreMirror B) := by
  unfold unitSwapTopPreMirror; kit_closure
/-- `unitSwapTopSufMirror` is a cast (`kit_closure`). -/
theorem stbsm_isCast_unitSwapTopSufMirror : IsCastIso (unitSwapTopSufMirror B) := by
  unfold unitSwapTopSufMirror; kit_closure

/-! ### The assembly -/

set_option maxHeartbeats 1000000 in
/-- **Transport (B°).** `σ°^{top}_1 ; ω°^{bot}_3 = ω°^{top}_1 ; T°^{top}_1` (node steps S1°-S6° for the top swap): both sides
erased (the casts to `eqToHom`; `innerOpenMirror`, `closeOpenMirror` kept whole), the left sorted by `stbs_lhsA_core`, the
right by `stbsm_rhsA_core`, the junction split by `stbs_glue` into the upper identity (`stbsm_upperT`) and the lower one
(`stbsm_lowerT_core` on `G1LowerTopMirror`'s cells). -/
theorem stbsm_transportTop :
    (sigmaTopMirror dR dS dP M N Q).hom ≫ (omegaBotMirror dP dR dS Q M N).hom =
      (omegaTopMirror dR dS dP M N Q).hom ≫ (stbsm_swapTopIntrinsic dR dS dP M N Q).hom := by
  simp only [sigmaTopMirror, sigmaMirror, s1Mirror, s2Mirror, s4Mirror,
      omegaTopMirror, omegaTopOpenMirror, omegaTopOpenRestMirror, omegaTopCloseMirror, omegaTopTailMirror,
      omegaBotMirror, omegaBotOpenMirror, omegaBotOpenRestMirror, omegaBotCloseMirror, omegaBotTailMirror,
      stbsm_swapTopIntrinsic, 
      bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.whiskerRight_iso, 
      BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
      Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, 
      eqToIso.hom, eqToIso.inv, Functor.mapIso_hom, 
      PrelaxFunctor.mapFunctor_map, Iso.prod_hom, Category.id_comp, Category.comp_id,
      Category.assoc, Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight, 
      Bicategory.id_whiskerRight, Bicategory.Strict.associator_eqToIso, 
      (isCast_braidUnitRunitInvIso (B := B)).inv.eq_eqToHom,
      (isCast_braidUnitRunitIso (B := B)).eq_eqToHom, 
      (isCast_cyclicShiftMirrorBraid _ _ _ _).eq_eqToHom, 
      (isCast_blockUnitMerge _ _).eq_eqToHom, (isCast_blockUnitMerge _ _).inv.eq_eqToHom,
      (isCast_tensorIdCompRight _ _ _).eq_eqToHom, (isCast_tensorIdCompRight _ _ _).inv.eq_eqToHom,
      (isCast_compTensorLeftId _ _ _).eq_eqToHom, (isCast_compTensorLeftId _ _ _).inv.eq_eqToHom,
      (isCast_tensorRightComp _ _ _).inv.eq_eqToHom,
      (isCast_tensorLeftComp _ _ _).inv.eq_eqToHom,
      (isCast_tensorRightComp₃ _ _ _ _).eq_eqToHom, 
      (isCast_tensorLeftComp₃ _ _ _ _).eq_eqToHom, 
      (isCast_omegaTopOpenRest_assocSigma _ _ _ _).inv.eq_eqToHom,
      (isCast_omegaBotOpenRest_assocSigma _ _ _ _).eq_eqToHom, 
      (isCast_omegaBotOpen_tensorIdCompLeft _ _ _ _ _).inv.eq_eqToHom,
      (isCast_omegaTopTail_compTensorRightId _ _ _).inv.eq_eqToHom,
      (isCast_omegaBotTail_tensorIdCompLeft₁ _ _ _).inv.eq_eqToHom,
      (isCast_omegaBotTail_tensorIdCompLeft₂ _ _ _).inv.eq_eqToHom,
      (isCast_omegaBotTail_tensorIdCompLeft₃ _ _ _).inv.eq_eqToHom,
      (isCast_strandShiftSecondMirror _ _ _ _ _ _).eq_eqToHom, 
      (isCast_strandShiftFirstMirror _ _ _ _ _ _).eq_eqToHom, 
      (isCast_evalTailMirror _ _ _).eq_eqToHom, 
      (isCast_omegaBotRebracketFrontMirror _ _ _ _ _ _).eq_eqToHom, (isCast_omegaBotRebracketBackMirror _ _ _ _ _ _).eq_eqToHom,
      (stbsm_isCast_swapTopBlockMirror _ _ _ _ _ _).eq_eqToHom, (stbsm_isCast_unitSwapTopPreMirror (B := B)).eq_eqToHom,
      (stbsm_isCast_unitSwapTopSufMirror (B := B)).eq_eqToHom,
      stbsm_tgtNat_inv_eq, 
      eqToHom_trans, eqToHom_refl, whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans_assoc]
  refine ((stbs_lhsA_core _ _ _ _ _ _ _ _ _ stbsm_br (stbsm_T_h4 dR dS dP M N Q) (stbsm_T_h5 dR dS dP M N)
      (stbsm_T_h6 dR dS dP Q)).trans ?mid).trans
    (stbsm_rhsA_core _ _ _ _ _ _ _ _ (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) (stbsm_T_hUp dR dS dP M N Q)
      (stbsm_T_hLow dR dS dP) (stbsm_T_h' dR dS dP M N Q)).symm
  refine stbs_glue _ _ (stbsm_lowT_j dR dS dP M N Q) (stbsm_lowT_j' dR dS dP M N Q) ?hU ?hL
  case hL =>
    exact stbsm_lowerT_core _ _ _ _ _ _ _ (stbsm_lowT_join dR dS dP (stbsm_lowT_k₁ dR dS dP))
      (braidNat_natural_inv (𝟙 dR.ev) (closeOpenMirror dP dS).hom) (stbsm_lowT_hD dR dS dP) stbsm_br
      (stbsm_lowT_ctx dR dS dP M N Q) (stbsm_lowT_cST dR dS dP M N Q)
  case hU =>
    exact stbsm_upperT_core (C := B) _ _ _ _ _ _ _ _ _ _ _ _
      (braidNat dP.coev (dR.coev ≫ (𝟙 dR.dual ⊗ₘ (M ≫ dS.T ≫ N)))).inv
      (braidNat dP.coev (runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫
        assoc dR.dual S (dS.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P))).inv
      (stbsm_upT_phase1 dR dS dP M N Q) (braidNat_natural_inv (𝟙 dP.coev) (innerOpenMirror dR dS M N).hom)
      (stbsm_upT_phase3 dR dS dP M N Q) (tensorHom_eq_comp _ _) braid_unit_unit
      (braid_natural_id_snd (Y := dR.dual ⊗ P) (𝟙 dP.dual ⊗ₘ Q)).symm (stbsm_T_h4 dR dS dP M N Q)
      (isCast_cyclicShiftMirrorBraid R dR.dual P dP.dual).choose

end Cattrace.ShadowDatum
