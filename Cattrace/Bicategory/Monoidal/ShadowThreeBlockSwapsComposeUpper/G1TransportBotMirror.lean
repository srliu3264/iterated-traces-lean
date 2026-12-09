import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsComposeUpper.G1LowerTopMirror
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsComposeUpper.G1CoreBMirror
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsComposeUpper.G1UpperTopMirror
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose.G1UpperA
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose.G1LowerB
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose.G1UpperBCore
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose.G1UpperB
import Cattrace.Paper.ShadowThreeBlockOpeningUpper.Dictionary.ThreeBlock
import Cattrace.Paper.ThreeBlockCyclicShiftCompatMirrorCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

-- TRIAL-6 PATCH (maintainer, 2026-11-13): under the in-place generalization set (coord/changes/weak_generalization.md)
-- the cast-kit proofs of this family elaborate through the weak-class projections and exceed the default heartbeats
-- (whnf / tactic-execution timeouts at 200000 in G1Compose, G1ComposeMirror, G1TransportTopMirror, G1TransportBotMirror).
-- Proof budget only; declaration-level `set_option … in` lines keep their own values; no statement changes.
set_option maxHeartbeats 4000000

/-!
# The lower transport of `Σ°^{bot}`: `Σ°^{bot}_1 = T°^{bot}_1` (G1, lem_shadow_three_block_swaps_compose_upper, (A)/(B))

`σ°^{bot}_1 ; ω°^{top}_2 = ω°^{bot}_1 ; T°^{bot}_1` (`stbsm_transportBot`), hence `Σ°^{bot}_1 = (ω°^{bot}_1)⁻¹ ; σ°^{bot}_1 ;
ω°^{top}_2 = T°^{bot}_1`. The mirror of the lower hand's transport (B) `Σ^{top}_j = T^{top}_j`: the erased left side is
sorted by the lower's `stbs_lhsB_core` as it is, the erased right side by `stbsm_rhsB_core` (`G1CoreBMirror`, the level
cells under their own unit prefix), and `stbs_glue` splits the junction into the two local identities, the mirrors of the
lower's (i_B) and (ii_B). The seven 1-cell facts of the sorting and the two junction equations are proved here.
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

/-! ### The cast cells of the intrinsic bottom swap and of the first-block form of the three-block shift

Public once, as the lower hand's `stbs_isCast_swapBotBlock`, `stbs_isCast_unitSwapBotPre`, `stbs_isCast_unitSwapBotSuf`,
`stbs_isCast_cyclicShiftThreeFirstIso` in `G1TransportA`; `G1ComposeMirror` and `G1LowerTopMirror` prove them privately and
are to import these when next touched. -/

/-- `swapBotBlockMirror` is a cast (`kit_closure`). -/
theorem stbsm_isCast_swapBotBlockMirror (X X' Y Y' Z Z' : B) : IsCastIso (swapBotBlockMirror X X' Y Y' Z Z') := by
  unfold swapBotBlockMirror; kit_closure
/-- `unitSwapBotPreMirror` is a cast (`kit_closure`). -/
theorem stbsm_isCast_unitSwapBotPreMirror : IsCastIso (unitSwapBotPreMirror B) := by
  unfold unitSwapBotPreMirror; kit_closure
/-- `unitSwapBotSufMirror` is a cast (`kit_closure`). -/
theorem stbsm_isCast_unitSwapBotSufMirror : IsCastIso (unitSwapBotSufMirror B) := by
  unfold unitSwapBotSufMirror; kit_closure
/-- G2's `cyclicShiftThreeMirrorFirstIso` (the three-block mirror shift against its first-block form) is a cast
(`kit_closure`). -/
theorem stbsm_isCast_cyclicShiftThreeMirrorFirstIso (X X' Y Y' Z Z' : B) :
    IsCastIso (cyclicShiftThreeMirrorFirstIso X X' Y Y' Z Z') := by
  unfold cyclicShiftThreeMirrorFirstIso; kit_closure

/-! ### The seven 1-cell facts of the sorting (`stbs_lhsB_core`'s `hbl`, `hGM`, `hVC`, `hrest`; `stbsm_rhsB_core`'s `hUp`,
`hLow`, `h'`) -/

private theorem stbsm_B_hGM :
    (𝟙 dS.dual ⊗ₘ (N ≫ dP.T ≫ Q)) ⊗ₘ (𝟙 dR.dual ⊗ₘ M) =
      ((𝟙 dS.dual ⊗ₘ (N ≫ dP.T ≫ Q)) ⊗ₘ 𝟙 (dR.dual ⊗ R)) ≫ (𝟙 (dS.dual ⊗ R) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) :=
  tensorHom_eq_comp _ _

private theorem stbsm_B_hVC :
    (tensorFun B).map (runitInv (unitObj B) ≫ (dS.coev ⊗ₘ dP.coev) ≫ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫
        assoc dS.dual P (dP.dual ⊗ R) ≫ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R), dR.coev) =
      (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
        (((dS.coev ⊗ₘ dP.coev) ≫ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ assoc dS.dual P (dP.dual ⊗ R) ≫
          (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ⊗ₘ dR.coev) :=
  (tensorHom_id_comp_tensorHom _ _ _).symm

private theorem stbsm_B_hrest :
    (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ assoc dS.dual P (dP.dual ⊗ R) ≫ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ⊗ₘ
        𝟙 (dR.dual ⊗ R) =
      (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ⊗ₘ 𝟙 (dR.dual ⊗ R)) ≫ (assoc dS.dual P (dP.dual ⊗ R) ⊗ₘ 𝟙 (dR.dual ⊗ R)) ≫
        ((𝟙 dS.dual ⊗ₘ blockCloseMirror dP R) ⊗ₘ 𝟙 (dR.dual ⊗ R)) := by
  rw [comp_tensorHom_id, comp_tensorHom_id]

private theorem stbsm_B_hUp :
    (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev)) ≫
        ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫
        cyclicShiftMirror (P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual =
      (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
        (braid (unitObj B ⊗ unitObj B) (unitObj B) ≫ (dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev))) ≫
        assocInv (dR.dual ⊗ R) (dS.dual ⊗ S) (dP.dual ⊗ P) ≫ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫
        assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫
        cyclicShiftMirror (P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual := by
  generalize cyclicShiftMirror (P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual = Pr
  simp only [Category.assoc]
  rw [reassoc_of% (tensorHom_assoc_comp_assoc (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ N) (𝟙 dP.dual ⊗ₘ Q))]
  simp only [runitInv_eqToHom, assoc_eqToHom, assocInv_eqToHom, eqToHom_tensorHom_id, id_tensorHom_eqToHom, braid_unit_snd,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

private theorem stbsm_B_h' :
    (((dS.coev ⊗ₘ dP.coev) ⊗ₘ dR.coev) ≫ braid ((dS.dual ⊗ S) ⊗ (dP.dual ⊗ P)) (dR.dual ⊗ R)) ≫
        assocInv (dR.dual ⊗ R) (dS.dual ⊗ S) (dP.dual ⊗ P) ≫ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) =
      ((dS.coev ⊗ₘ dP.coev) ⊗ₘ dR.coev) ≫
        (braid ((dS.dual ⊗ S) ⊗ (dP.dual ⊗ P)) (dR.dual ⊗ R) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)))) ≫
        assocInv (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) := by
  simp only [Category.assoc, tensorHom_assoc_comp_assocInv]

/-- The E-level junction: the three-block mirror shift with the three evaluations and the unit cells equals the
`ω°^{bot}` route (the first-block form of the shift, G2's `cyclicShiftThreeMirrorFirstIso`, a cast) followed by the
tensor `ev_S ⊗ (φ° ⊙ (ev_P ⊗ ev_R) ⊙ ρ)` of `closeOpenMirror`'s target. -/
private theorem stbsm_B_hLow :
    cyclicShiftThreeMirror R dR.dual P dP.dual S dS.dual ≫ ((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫
        (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B) =
      (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫
          cyclicShiftMirror (P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual) ≫
        (tensorFun B).map (dS.ev, assoc P (dP.dual ⊗ R) dR.dual ≫ (𝟙 P ⊗ₘ assoc dP.dual R dR.dual) ≫
          assocInv P dP.dual (R ⊗ dR.dual) ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≫ runit (unitObj B) := by
  show _ = _ ≫ (dS.ev ⊗ₘ (_ ≫ _ ≫ _ ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ≫ runit (unitObj B)
  have hF := (stbsm_isCast_cyclicShiftThreeMirrorFirstIso R dR.dual P dP.dual S dS.dual).choose
  rw [show cyclicShiftThreeMirror R dR.dual P dP.dual S dS.dual =
      assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫
        cyclicShiftMirror (P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual ≫
        (𝟙 (S ⊗ dS.dual) ⊗ₘ (assoc P (dP.dual ⊗ R) dR.dual ≫ (𝟙 P ⊗ₘ assoc dP.dual R dR.dual) ≫
          assocInv P dP.dual (R ⊗ dR.dual))) ≫ assocInv (S ⊗ dS.dual) (P ⊗ dP.dual) (R ⊗ dR.dual) from hF.symm]
  generalize cyclicShiftMirror (P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual = Pr
  simp only [Category.assoc]
  congr 3
  rw [tensorHom_eq_comp dS.ev (_ ≫ _), ← reassoc_of% (tensorHom_assoc_comp_assocInv dS.ev dP.ev dR.ev),
    tensorHom_eq_comp dS.ev (dP.ev ⊗ₘ dR.ev)]
  have hc := (isCast_interchanger_eqToHom_snd dS.ev (show (P ⊗ (dP.dual ⊗ R)) ⊗ dR.dual = (P ⊗ dP.dual) ⊗ (R ⊗ dR.dual) by
    simp only [tensorObj_assoc])).choose
  simp only [id_tensorHom_eqToHom] at hc
  simp only [id_tensorHom_comp, Category.assoc, assoc_eqToHom, assocInv_eqToHom, runit_eqToHom, id_tensorHom_eqToHom,
    eqToHom_tensorHom_id, eqToHom_trans_assoc, eqToHom_trans]
  rw [reassoc_of% hc]

/-! ### The two junction facts of `stbs_glue` -/

/-- The end words of the two upper chains agree: `σ°^{bot}`'s (s4°) route (the braid of the compound after the boxes, the
rebracketing, `ω°^{top}_2`'s shift at the opened strand `P ⊗ (P' ⊗ R)`) equals `ω°^{bot}_1`'s route (the closed block under
`P^{mir}_{S,R}` followed by the braid): braid naturality at the associator and at the closed block, the strand shift of
`P^{mir}` in its second strand (`isCast_strandShiftSecondMirror`) and Θ^{mir} (`isCast_cyclicShiftMirrorBraid`). -/
private theorem stbsm_B_j :
    (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dS.coev ⊗ₘ dP.coev) ⊗ₘ dR.coev)) ≫
        (((((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) ≫
            braid ((dS.dual ⊗ P) ⊗ (dP.dual ⊗ R)) (dR.dual ⊗ S)) ≫
          assocInv (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R)) ≫
        (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫
          cyclicShiftMirror (P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual) ≫
        ((𝟙 (S ⊗ dS.dual) ⊗ₘ (blockCloseMirror dP R ⊗ₘ 𝟙 dR.dual)) ≫ (dS.ev ⊗ₘ dR.ev)) ≫ runit (unitObj B) =
      (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dS.coev ⊗ₘ dP.coev) ⊗ₘ dR.coev) ≫
          (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ⊗ₘ 𝟙 (dR.dual ⊗ R)) ≫
          (assoc dS.dual P (dP.dual ⊗ R) ⊗ₘ 𝟙 (dR.dual ⊗ R))) ≫
        ((𝟙 (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) ≫
          ((𝟙 dS.dual ⊗ₘ blockCloseMirror dP R) ⊗ₘ 𝟙 (dR.dual ⊗ S))) ≫
        cyclicShiftMirror S dS.dual R dR.dual ≫ (braid (R ⊗ dR.dual) (S ⊗ dS.dual) ≫ (dS.ev ⊗ₘ dR.ev)) ≫
        runit (unitObj B) := by
  have hΘ := (isCast_cyclicShiftMirrorBraid (P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual).choose
  have hss := (isCast_strandShiftSecondMirror S dS.dual R dR.dual (P ⊗ (dP.dual ⊗ R)) (blockCloseMirror dP R)).choose
  have hc := (Cattrace.isCast_blockInterchange_assoc_fst dS.dual P (dP.dual ⊗ R) (𝟙 dR.dual ⊗ₘ M)).choose
  have hb₁ := braid_natural_id_snd (Y := dR.dual ⊗ S) (assoc dS.dual P (dP.dual ⊗ R))
  have hb₂ := braid_natural_id_snd (Y := S ⊗ dS.dual) (blockCloseMirror dP R ⊗ₘ 𝟙 dR.dual)
  have hx := tensorHom_eq_comp ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) (𝟙 dR.dual ⊗ₘ M)
  generalize cyclicShiftMirror (P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual = PX at hΘ ⊢
  generalize cyclicShiftMirror S dS.dual R dR.dual = PR at hss ⊢
  generalize cyclicShiftMirror S dS.dual (P ⊗ (dP.dual ⊗ R)) dR.dual = PZ at hΘ hss ⊢
  simp only [Category.assoc]
  rw [reassoc_of% (assocInv_comp_assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R)), ← reassoc_of% hb₁, reassoc_of% hΘ, ← reassoc_of% hc, ← reassoc_of% hx,
    reassoc_of% hss, reassoc_of% hb₂]

/-- `stbsm_B_j` read from the lower chains' start words. -/
private theorem stbsm_B_j' :
    (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dS.coev ⊗ₘ dP.coev) ⊗ₘ dR.coev) ≫
          (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ⊗ₘ 𝟙 (dR.dual ⊗ R)) ≫
          (assoc dS.dual P (dP.dual ⊗ R) ⊗ₘ 𝟙 (dR.dual ⊗ R)) ≫
          (𝟙 (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) ≫
          ((𝟙 dS.dual ⊗ₘ blockCloseMirror dP R) ⊗ₘ 𝟙 (dR.dual ⊗ S)) ≫ cyclicShiftMirror S dS.dual R dR.dual) ≫
        (braid (R ⊗ dR.dual) (S ⊗ dS.dual) ≫ (dS.ev ⊗ₘ dR.ev)) ≫ runit (unitObj B) =
      (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dS.coev ⊗ₘ dP.coev) ⊗ₘ dR.coev) ≫
          ((((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) ≫
            braid ((dS.dual ⊗ P) ⊗ (dP.dual ⊗ R)) (dR.dual ⊗ S)) ≫
          assocInv (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫
          (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ cyclicShiftMirror (P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual) ≫
        ((𝟙 (S ⊗ dS.dual) ⊗ₘ (blockCloseMirror dP R ⊗ₘ 𝟙 dR.dual)) ≫ (dS.ev ⊗ₘ dR.ev)) ≫ runit (unitObj B) := by
  have h := stbsm_B_j dR dS dP M N Q
  generalize cyclicShiftMirror (P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual = PX at h ⊢
  generalize cyclicShiftMirror S dS.dual R dR.dual = PR at h ⊢
  simp only [Category.assoc] at h ⊢
  exact h.symm

/-! ### The lower identity (ii_B°): the mirror of the lower hand's `G1LowerB` -/

/-- The W-side context of (ii_B°) below `runitInv`: `ω°^{top}_2`'s route to the shift at the opened strand. -/
abbrev stbsm_lowB_XW : unitObj B ⊗ unitObj B ⟶ ((P ⊗ (dP.dual ⊗ R)) ⊗ dR.dual) ⊗ (S ⊗ dS.dual) :=
  (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dS.coev ⊗ₘ dP.coev) ⊗ₘ dR.coev) ≫
    (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) ≫
    (assoc dS.dual P (dP.dual ⊗ R) ⊗ₘ 𝟙 (dR.dual ⊗ S)) ≫ cyclicShiftMirror S dS.dual (P ⊗ (dP.dual ⊗ R)) dR.dual

/-- The A-side context of (ii_B°) below `runitInv`: the swap's route to `P^{mir}_{S,R}` with the closed block. -/
abbrev stbsm_lowB_XA : unitObj B ⊗ unitObj B ⟶ (R ⊗ dR.dual) ⊗ (S ⊗ dS.dual) :=
  (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dS.coev ⊗ₘ dP.coev) ⊗ₘ dR.coev) ≫
    (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ⊗ₘ 𝟙 (dR.dual ⊗ R)) ≫ (assoc dS.dual P (dP.dual ⊗ R) ⊗ₘ 𝟙 (dR.dual ⊗ R)) ≫
    (𝟙 (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) ≫ ((𝟙 dS.dual ⊗ₘ blockCloseMirror dP R) ⊗ₘ 𝟙 (dR.dual ⊗ S)) ≫
    cyclicShiftMirror S dS.dual R dR.dual

/-- The T-side context of (ii_B°) below `runitInv`: `ω°^{bot}_1`'s route to the shift with the opened strand first. -/
abbrev stbsm_lowB_XT : unitObj B ⊗ unitObj B ⟶ (S ⊗ dS.dual) ⊗ ((P ⊗ (dP.dual ⊗ R)) ⊗ dR.dual) :=
  (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dS.coev ⊗ₘ dP.coev) ⊗ₘ dR.coev) ≫
    (((((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) ≫
        braid ((dS.dual ⊗ P) ⊗ (dP.dual ⊗ R)) (dR.dual ⊗ S)) ≫
      assocInv (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫
      (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ cyclicShiftMirror (P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual)

/-- The context of the intrinsic swap's E-level cell in (ii_B°) below `runitInv`. -/
abbrev stbsm_lowB_X3 : unitObj B ⊗ unitObj B ⟶ ((P ⊗ dP.dual) ⊗ (R ⊗ dR.dual)) ⊗ (S ⊗ dS.dual) :=
  (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dS.coev ⊗ₘ dP.coev) ⊗ₘ dR.coev) ≫
    (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) ≫ cyclicShiftThreeMirror S dS.dual R dR.dual P dP.dual

/-- `ω°^{top}_2`'s shift at the opened strand closes to `P^{mir}_{S,R}` under the second-strand shift of `f°_P`. Mirror of
`stbs_lowB_XWA`. -/
theorem stbsm_lowB_XWA :
    stbsm_lowB_XW dR dS dP M N Q ≫ ((blockCloseMirror dP R ⊗ₘ 𝟙 dR.dual) ⊗ₘ 𝟙 (S ⊗ dS.dual)) = stbsm_lowB_XA dR dS dP M N Q := by
  have hss := (isCast_strandShiftSecondMirror S dS.dual R dR.dual (P ⊗ (dP.dual ⊗ R)) (blockCloseMirror dP R)).choose
  have hc := (Cattrace.isCast_blockInterchange_assoc_fst dS.dual P (dP.dual ⊗ R) (𝟙 dR.dual ⊗ₘ M)).choose
  simp only [stbsm_lowB_XW, stbsm_lowB_XA]
  generalize cyclicShiftMirror S dS.dual R dR.dual = PR at hss ⊢
  generalize cyclicShiftMirror S dS.dual (P ⊗ (dP.dual ⊗ R)) dR.dual = PZ at hss ⊢
  simp only [Category.assoc, ← hss, 
    tensorHom_eq_comp ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) (𝟙 dR.dual ⊗ₘ M), reassoc_of% hc]

/-- The A-side context with its E-level braid is the W-side context, its braid and the closing letter (QS.2). Mirror of
`stbs_lowB_ctxA`. -/
theorem stbsm_lowB_ctxA :
    stbsm_lowB_XW dR dS dP M N Q ≫ braid ((P ⊗ (dP.dual ⊗ R)) ⊗ dR.dual) (S ⊗ dS.dual) ≫
        (𝟙 (S ⊗ dS.dual) ⊗ₘ (blockCloseMirror dP R ⊗ₘ 𝟙 dR.dual)) =
      stbsm_lowB_XA dR dS dP M N Q ≫ braid (R ⊗ dR.dual) (S ⊗ dS.dual) := by
  rw [← braid_natural_id_snd (blockCloseMirror dP R ⊗ₘ 𝟙 dR.dual), ← Category.assoc, stbsm_lowB_XWA]

/-- **The join (ii_B°).** `ω°^{bot}_1`'s `tensorIdCompLeft` at `(E°_S, f°_P ⊗ U, E°_R)` followed by the pseudonaturality
cell of the braiding at the compound letter `(f°_P ⊗ U) ⊙ E°_R` and `E°_S` is the swap's (s4°) at `(E°_R, E°_S)`, between
casts (GM2 on the right splits the compound cell, the interchanger of `E°_S` with `f°_P ⊗ U` cancels against
`tensorIdCompLeft`'s). Mirror of `stbs_lowB_join`. -/
theorem stbsm_lowB_join :
    CastConj ((stbsm_lowB_XW dR dS dP M N Q ≫ braid ((P ⊗ (dP.dual ⊗ R)) ⊗ dR.dual) (S ⊗ dS.dual)) ◁
        ((tensorIdCompLeft dS.ev (blockCloseMirror dP R ⊗ₘ 𝟙 dR.dual) dR.ev).hom ▷ runit (unitObj B)) ≫
      eqToHom (by simp only [Category.assoc]) ≫
      stbsm_lowB_XW dR dS dP M N Q ◁
        ((braidNat ((blockCloseMirror dP R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev) dS.ev).inv ▷ runit (unitObj B)))
      (stbsm_lowB_XA dR dS dP M N Q ◁ ((braidNat dR.ev dS.ev).inv ▷ runit (unitObj B))) := by
  have hA := stbsm_lowB_ctxA dR dS dP M N Q
  have hWA := stbsm_lowB_XWA dR dS dP M N Q
  have htr : ((blockCloseMirror dP R ⊗ₘ 𝟙 dR.dual) ⊗ₘ 𝟙 (S ⊗ dS.dual)) ≫ (dR.ev ⊗ₘ dS.ev) =
      ((blockCloseMirror dP R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev) ⊗ₘ dS.ev :=
    (isCast_tensorIdCompRight dS.ev (blockCloseMirror dP R ⊗ₘ 𝟙 dR.dual) dR.ev).choose
  rw [tensorIdCompLeft_hom_eq, stbs_braidNat_inv_eq, stbs_braidNat_inv_eq, stbs_blockInterchange_comp_right_inv]
  simp only [(isCast_tensorLeftComp _ _ _).eq_eqToHom, (isCast_tensorLeftComp _ _ _).inv.eq_eqToHom,
    Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_eqToHom,
    eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, stbs_nest,
    whisker_assoc, stbs_wr_assoc, stbs_wl_ctx_assoc, ShadowSide.pair]
  simp only [stbs_cancel]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Category.assoc] at hA ⊢; rw [reassoc_of% hA]
  · rw [← htr]; simp only [Category.assoc] at hWA ⊢; rw [reassoc_of% hWA]
  · simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    refine stbs_one _ ?_ rfl _ _ _ _
    simp only [Category.assoc] at hA ⊢; exact hA.symm

/-- **The split (ii_B°).** The pseudonaturality cell of the braiding at the closed 5-letter word of `closeOpenMirror dR dP`
and `E°_S` is the cell at `(E°_P ⊗ E°_R, E°_S)` whiskered by `φ° ⊗ U` and `a• ⊙ (ρ ⊗ U)`, between casts: GM2 on the right
four times, the interchangers at the cast letters are casts. Mirror of `stbs_lowB_split`. -/
theorem stbsm_lowB_split :
    CastConj (((assoc P (dP.dual ⊗ R) dR.dual ≫ (𝟙 P ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv P dP.dual (R ⊗ dR.dual)) ⊗ₘ
          𝟙 (S ⊗ dS.dual)) ◁
        ((braidNat (dP.ev ⊗ₘ dR.ev) dS.ev).inv ▷
          (assocInv (unitObj B) (unitObj B) (unitObj B) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)))))
      (braidNat (assoc P (dP.dual ⊗ R) dR.dual ≫ (𝟙 P ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv P dP.dual (R ⊗ dR.dual) ≫
        (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) dS.ev).inv := by
  have hb := braid_natural_id_snd (Y := S ⊗ dS.dual)
    (assoc P (dP.dual ⊗ R) dR.dual ≫ (𝟙 P ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv P dP.dual (R ⊗ dR.dual))
  have e₁ := (Cattrace.isCast_blockInterchange_assoc_snd dS.ev P (dP.dual ⊗ R) dR.dual).choose
  have e₂ := (stbsm_isCast_blockInterchange_idTensorAssoc_snd dS.ev P dP.dual R dR.dual).choose
  have e₃ := (isCast_blockInterchange_assocInv_snd dS.ev P dP.dual (R ⊗ dR.dual)).choose
  have hR := (isCast_blockInterchange_runit_snd dS.ev (unitObj B)).choose
  rw [stbs_braidNat_inv_eq, stbs_braidNat_inv_eq, stbs_blockInterchange_comp_right_inv,
    stbs_blockInterchange_comp_right_inv, stbs_blockInterchange_comp_right_inv,
    stbs_blockInterchange_comp_right_inv]
  simp only [(Cattrace.isCast_blockInterchange_assoc_snd _ _ _ _).inv.eq_eqToHom,
    (isCast_blockInterchange_assocInv_snd _ _ _ _).inv.eq_eqToHom,
    (stbsm_isCast_blockInterchange_idTensorAssoc_snd _ _ _ _ _).inv.eq_eqToHom,
    (isCast_blockInterchange_runit_snd _ _).inv.eq_eqToHom,
    (isCast_tensorLeftComp _ _ _).eq_eqToHom, (isCast_tensorLeftComp _ _ _).inv.eq_eqToHom,
    Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_eqToHom,
    eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, stbs_nest,
    whisker_assoc, ShadowSide.pair]
  refine ⟨?_, ?_, ?_⟩
  · simp only [ShadowSide.pair] at e₁ e₂ e₃
    rw [tensorHom_eq_comp dS.ev (assoc P (dP.dual ⊗ R) dR.dual ≫ _), tensorHom_eq_comp dS.ev (dP.ev ⊗ₘ dR.ev)]
    simp only [Category.assoc, reassoc_of% hb, id_tensorHom_comp]
    simp only [reassoc_of% e₁, reassoc_of% e₂, reassoc_of% e₃, ShadowSide.pair]
    simp only [assocInv_eqToHom, runit_eqToHom, eqToHom_tensorHom_id, id_tensorHom_eqToHom, eqToHom_trans]
  · have hRu := (isCast_blockInterchange_runit_fst (unitObj B) dS.ev).choose
    have hbI : braid (unitObj B ⊗ unitObj B) (unitObj B) ≫ assocInv (unitObj B) (unitObj B) (unitObj B) ≫
        (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) = runit (unitObj B) ⊗ₘ 𝟙 (unitObj B) := by
      simp only [braid_unit_snd, assocInv_eqToHom, runit_eqToHom, eqToHom_tensorHom_id, eqToHom_trans]
    rw [tensorHom_eq_comp (assoc P (dP.dual ⊗ R) dR.dual ≫ _) dS.ev]
    simp only [comp_tensorHom_id, tensorHom_eq_comp (dP.ev ⊗ₘ dR.ev) dS.ev, Category.assoc, braid_unit_unit, Category.comp_id,
      hbI, hRu, ShadowSide.pair]
  · simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    refine stbs_one _ ?_ ?_ _ _ _ _
    · rw [hb]; simp only [id_tensorHom_comp]
    · simp only [assocInv_eqToHom, runit_eqToHom, eqToHom_tensorHom_id, id_tensorHom_eqToHom, eqToHom_trans]

/-- The T-side context is the W-side context followed by the E-level braid (Θ^{mir} at `(P ⊗ (P' ⊗ R), R'; S, S')`,
QS.2). Mirror of `stbs_lowB_ctx`. -/
theorem stbsm_lowB_ctx :
    stbsm_lowB_XT dR dS dP M N Q =
      stbsm_lowB_XW dR dS dP M N Q ≫ braid ((P ⊗ (dP.dual ⊗ R)) ⊗ dR.dual) (S ⊗ dS.dual) := by
  have hΘ := (isCast_cyclicShiftMirrorBraid (P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual).choose
  have hb₁ := braid_natural_id_snd (Y := dR.dual ⊗ S) (assoc dS.dual P (dP.dual ⊗ R))
  simp only [stbsm_lowB_XT, stbsm_lowB_XW]
  generalize cyclicShiftMirror (P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual = PX at hΘ ⊢
  generalize cyclicShiftMirror S dS.dual (P ⊗ (dP.dual ⊗ R)) dR.dual = PZ at hΘ ⊢
  simp only [Category.assoc, reassoc_of% (assocInv_comp_assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R)),
    ← reassoc_of% hb₁, hΘ]

/-- The intrinsic swap's E-level context is the W-side context followed by `φ° ⊗ U` (the three-block mirror shift is the
second-strand form by definition). Mirror of `stbs_lowB_X3'`. -/
theorem stbsm_lowB_X3' :
    stbsm_lowB_X3 dR dS dP M N Q = stbsm_lowB_XW dR dS dP M N Q ≫
      ((assoc P (dP.dual ⊗ R) dR.dual ≫ (𝟙 P ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv P dP.dual (R ⊗ dR.dual)) ⊗ₘ
        𝟙 (S ⊗ dS.dual)) := by
  simp only [stbsm_lowB_X3, stbsm_lowB_XW, cyclicShiftThreeMirror, Category.assoc]

/-! ### The upper identity (i_B°): the mirror of the lower hand's `G1UpperB` -/

/-- The suffix of `ω°^{top}_2`'s `compTensorRightId` in (B1°), with the braid pulled to the front (Θ^{mir}, QS.2). Mirror of
`stbs_upB_sufX`. -/
theorem stbsm_upB_sufX :
    (𝟙 (dS.dual ⊗ R) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) ≫ cyclicShiftMirror S dS.dual R dR.dual ≫
        (braid (R ⊗ dR.dual) (S ⊗ dS.dual) ≫ (dS.ev ⊗ₘ dR.ev)) ≫ runit (unitObj B) =
      braid (dS.dual ⊗ R) (dR.dual ⊗ R) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫
        (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) := by
  have hΘ := (isCast_cyclicShiftMirrorBraid R dR.dual S dS.dual).choose
  have h₁ := braid_natural_id_fst (X := dS.dual ⊗ R) (𝟙 dR.dual ⊗ₘ M)
  generalize cyclicShiftMirror S dS.dual R dR.dual = PS at hΘ ⊢
  generalize cyclicShiftMirror R dR.dual S dS.dual = PR at hΘ ⊢
  simp only [Category.assoc]
  rw [← reassoc_of% hΘ, reassoc_of% h₁]

/-- `stbsm_upB_sufX` behind the letters `a ⊙ (U ⊗ f°_P)` (the second letter of the compound cell). Mirror of
`stbs_upB_sufX'`. -/
theorem stbsm_upB_sufX' :
    ((assoc dS.dual P (dP.dual ⊗ R) ≫ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ⊗ₘ 𝟙 (dR.dual ⊗ R)) ≫
        (𝟙 (dS.dual ⊗ R) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) ≫ cyclicShiftMirror S dS.dual R dR.dual ≫
          (braid (R ⊗ dR.dual) (S ⊗ dS.dual) ≫ (dS.ev ⊗ₘ dR.ev)) ≫ runit (unitObj B) =
      ((assoc dS.dual P (dP.dual ⊗ R) ≫ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ⊗ₘ 𝟙 (dR.dual ⊗ R)) ≫
        braid (dS.dual ⊗ R) (dR.dual ⊗ R) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫
          (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) := by
  rw [stbsm_upB_sufX]

/-! ### The transport -/

/-- **(A°)** `σ°^{bot}_1 ; ω°^{top}_2 = ω°^{bot}_1 ; T°^{bot}_1`: both sides erased to their normal forms, the left sorted by
`stbs_lhsB_core`, the right by `stbsm_rhsB_core`, the junction split by `stbs_glue` into the upper identity (the mirror of
the lower's (i_B)) and the lower one (the mirror of (ii_B)). -/
theorem stbsm_transportBot :
    (sigmaBotMirror dR dS dP M N Q).hom ≫ (omegaTopMirror dS dP dR N Q M).hom =
      (omegaBotMirror dR dS dP M N Q).hom ≫ (stbsm_swapBotIntrinsic dR dS dP M N Q).hom := by
  simp only [sigmaBotMirror, sigmaMirror, s1Mirror, s2Mirror, s4Mirror,
    omegaTopMirror, omegaTopOpenMirror, omegaTopOpenRestMirror, omegaTopCloseMirror, omegaTopTailMirror,
    omegaBotMirror, omegaBotOpenMirror, omegaBotOpenRestMirror, omegaBotCloseMirror, omegaBotTailMirror,
    stbsm_swapBotIntrinsic,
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
    (stbsm_isCast_swapBotBlockMirror _ _ _ _ _ _).eq_eqToHom, (stbsm_isCast_unitSwapBotPreMirror (B := B)).eq_eqToHom,
    (stbsm_isCast_unitSwapBotSufMirror (B := B)).eq_eqToHom,
    stbsm_botNat_inv_eq,
    eqToHom_trans, eqToHom_refl, whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans_assoc]
  refine ((stbs_lhsB_core _ _ _ _ _ _ _ _ stbsm_br (stbsm_B_hGM dR dS dP M N Q) (stbsm_B_hVC dR dS dP N Q)
      (stbsm_B_hrest dR dS dP N Q)).trans ?mid).trans
    (stbsm_rhsB_core _ _ _ _ _ _ _ _ _
      (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫
        cyclicShiftMirror (P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual)
      (stbsm_B_hUp dR dS dP M N Q) (stbsm_B_hLow dR dS dP) (stbsm_B_h' dR dS dP M N Q)).symm
  refine stbs_glue _ _ (stbsm_B_j dR dS dP M N Q) (stbsm_B_j' dR dS dP M N Q) ?hU ?hL
  case hU =>
    refine stbs_upperB_core (C := B) (braidNat dS.coev dR.coev).inv
      (braidNat (𝟙 dS.dual ⊗ₘ (N ≫ dP.T ≫ Q)) (𝟙 dR.dual ⊗ₘ M)).inv
      (compTensorRightId dR.coev dS.coev (𝟙 dS.dual ⊗ₘ (N ≫ dP.T ≫ Q))).hom
      ((tensorFun B).map₂ ((innerOpenMirror dS dP N Q).hom ×ₘ 𝟙 dR.coev))
      (compTensorRightId dR.coev (dS.coev ⊗ₘ dP.coev) (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫
        assoc dS.dual P (dP.dual ⊗ R) ≫ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))).inv
      (blockInterchange (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R) (𝟙 dR.dual ⊗ₘ M)).inv
      (unitBlockMerge (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ (N ≫ dP.T ≫ Q))).inv
      ((tensorFun B).map₂ (𝟙 dR.coev ×ₘ (innerOpenMirror dS dP N Q).hom))
      (blockInterchange (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)).hom
      (unitBlockMerge (𝟙 dR.dual ⊗ₘ M) ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))).hom
      (braidNat (dS.coev ⊗ₘ dP.coev) dR.coev).inv
      (braidNat ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) (𝟙 dR.dual ⊗ₘ M)).inv
      (braidNat (dS.coev ≫ (𝟙 dS.dual ⊗ₘ (N ≫ dP.T ≫ Q))) dR.coev).inv
      (braidNat (runitInv (unitObj B) ≫ (dS.coev ⊗ₘ dP.coev) ≫ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫
        assoc dS.dual P (dP.dual ⊗ R) ≫ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) dR.coev).inv
      ?hA1 (braidNat_natural_inv (innerOpenMirror dS dP N Q).hom (𝟙 dR.coev)) ?hA3 braid_unit_unit
      (braid_natural_id_fst (X := dS.dual ⊗ R) (𝟙 dR.dual ⊗ₘ M)).symm (isCast_cyclicShiftMirrorBraid R dR.dual S dS.dual).choose
    case hA1 =>
      intro c₁ c₂ e₀ c₃ e₁
      rw [stbs_braidNat_inv_eq dS.coev dR.coev, stbs_braidNat_inv_eq (𝟙 dS.dual ⊗ₘ (N ≫ dP.T ≫ Q)), compTensorRightId_hom_eq,
        unitBlockMerge_inv_eq_sigma, stbs_braidNat_inv_eq (dS.coev ≫ _) dR.coev, stbs_blockInterchange_comp_right_inv]
      simp only [(isCast_tensorLeftComp _ _ _).eq_eqToHom, (isCast_tensorLeftComp _ _ _).inv.eq_eqToHom,
        Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_eqToHom,
        eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, stbs_nest,
        whisker_assoc, stbs_wr_assoc, stbs_wl_ctx_assoc, stbs_wr_ctx_assoc, ShadowSide.pair]
      simp only [stbs_wr_congr (blockInterchange (𝟙 dS.dual ⊗ₘ (N ≫ dP.T ≫ Q)) dR.coev).hom (stbsm_upB_sufX dR dS M),
        whiskerLeft_comp, whiskerLeft_eqToHom, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
      simp only [stbs_slide_ctx (𝟙 dS.dual ⊗ₘ (N ≫ dP.T ≫ Q)) dR.coev, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
      refine stbs_upB1_core _ (𝟙 _) _ _ ?hL₁ ?hL₂ ?hs₁ ?hs₁' ?hw _ _
      case hL₁ => simp only [Category.assoc, Category.comp_id, tensorHom_comp_braid_split dS.coev dR.coev]
      case hL₂ => simp only [Category.comp_id, braid_unit_unit, tensorHom_eq_comp dR.coev dS.coev]
      case hs₁ =>
        rw [tensorHom_eq_comp (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ (N ≫ dP.T ≫ Q))]
        simp only [cyclicShiftMirror, Category.assoc, Category.id_comp]
      case hs₁' => simp only [cyclicShiftMirror, Category.assoc, Category.id_comp]
      case hw => simp only [Category.assoc, braid_natural_id_snd (Y := unitObj B) dS.coev]
    case hA3 =>
      intro e₀ c₅ f₀ g₃ g₄ g₅ jj
      rw [stbs_braidNat_inv_eq' _ dR.coev, compTensorRightId_inv_eq_sigma, unitBlockMerge_hom_eq,
        stbs_braidNat_inv_eq' (dS.coev ⊗ₘ dP.coev) dR.coev,
        stbs_braidNat_inv_eq ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) (𝟙 dR.dual ⊗ₘ M)]
      simp only [blockInterchange_comp_left_hom, stbs_blockInterchange_comp_left_inv,
        (isCast_tensorRightComp _ _ _).eq_eqToHom, (isCast_tensorRightComp _ _ _).inv.eq_eqToHom,
        (isCast_blockInterchange_runitInv_fst _ _).eq_eqToHom, (Cattrace.isCast_blockInterchange_assoc_fst _ _ _ _).eq_eqToHom,
        (Cattrace.isCast_blockInterchange_assoc_fst _ _ _ _).inv.eq_eqToHom,
        Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_eqToHom,
        eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, stbs_nest,
        whisker_assoc, stbs_wr_assoc, stbs_wl_ctx_assoc, stbs_wr_ctx_assoc, ShadowSide.pair]
      simp only [stbs_wr_congr (blockInterchange (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R) dR.coev).inv (stbsm_upB_sufX dR dS M),
        stbs_wr_congr (blockInterchange ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) dR.coev).inv (stbsm_upB_sufX' dR dS dP M),
        stbs_wr_congr (blockInterchange (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R) (𝟙 dR.dual ⊗ₘ M)).inv (stbsm_upT_theta dR dS).symm,
        whiskerLeft_comp, whiskerLeft_eqToHom, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
        stbs_cancel]
      simp only [stbs_slide_inv_ctx (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R) (𝟙 dR.dual ⊗ₘ M), Category.assoc, eqToHom_trans_assoc,
        eqToHom_trans]
      refine stbs_upB3_core ?hu _
        (braid ((dS.dual ⊗ S) ⊗ (dP.dual ⊗ P)) (dR.dual ⊗ R) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ≫
          (𝟙 (dR.dual ⊗ R) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) _ _ ?hw ?hw₀
        (braid ((dS.dual ⊗ S) ⊗ (dP.dual ⊗ P)) (dR.dual ⊗ R)) _ _ ?hv₀ ?hv' ?hs ?hs' ?hr ?hyq
      case hu => rfl
      case hw =>
        have h₁ := braid_natural_id_snd (Y := dR.dual ⊗ R) (assoc dS.dual P (dP.dual ⊗ R))
        have h₂ := braid_natural_id_snd (Y := dR.dual ⊗ R) ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))
        simp only [Category.assoc, ← tensorHom_eq_comp (dS.coev ⊗ₘ dP.coev) dR.coev, h₁, reassoc_of% h₂]
      case hw₀ =>
        have hsp := split_comp_braid_eq_braid_comp_tensorHom (dS.coev ⊗ₘ dP.coev) dR.coev
        simp only [Category.assoc, reassoc_of% hsp, braid_unit_snd, runitInv_eqToHom, eqToHom_tensorHom_id,
          id_tensorHom_eqToHom, eqToHom_trans, eqToHom_trans_assoc]
      case hv₀ =>
        have hsp := split_comp_braid_eq_braid_comp_tensorHom (dS.coev ⊗ₘ dP.coev) dR.coev
        simp only [hsp, braid_unit_snd, runitInv_eqToHom, eqToHom_tensorHom_id, id_tensorHom_eqToHom,
          eqToHom_trans, eqToHom_trans_assoc]
      case hv' => simp only [Category.assoc, ← tensorHom_eq_comp (dS.coev ⊗ₘ dP.coev) dR.coev]
      case hs =>
        have h₃ := braid_natural_id_snd (Y := dR.dual ⊗ R)
          (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ assoc dS.dual P (dP.dual ⊗ R) ≫ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))
        generalize blockCloseMirror dP R = bc at h₃ ⊢
        simp only [Category.assoc, cyclicShiftMirror, reassoc_of% h₃, id_tensorHom_comp]
      case hs' =>
        have hss := (isCast_strandShiftFirstMirror R dR.dual S dS.dual (P ⊗ (dP.dual ⊗ R)) (blockCloseMirror dP R)).choose
        generalize cyclicShiftMirror R dR.dual S dS.dual = PR at hss ⊢
        generalize cyclicShiftMirror (P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual = PX at hss ⊢
        simp only [Category.assoc,
          reassoc_of% (tensorHom_assoc_comp_assoc (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ N) (𝟙 dP.dual ⊗ₘ Q)),
          reassoc_of% (assocInv_comp_assoc (dR.dual ⊗ R) (dS.dual ⊗ S) (dP.dual ⊗ P)),
          tensorHom_eq_comp (𝟙 dR.dual ⊗ₘ M) ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)), ← reassoc_of% hss]
      case hr =>
        have hss := (isCast_strandShiftFirstMirror R dR.dual S dS.dual (P ⊗ (dP.dual ⊗ R)) (blockCloseMirror dP R)).choose
        generalize cyclicShiftMirror R dR.dual S dS.dual = PR at hss ⊢
        generalize cyclicShiftMirror (P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual = PX at hss ⊢
        simp only [Category.assoc, reassoc_of% (assocInv_comp_assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R)),
          ← reassoc_of% hss]
      case hyq =>
        have hc := (Cattrace.isCast_blockInterchange_assoc_snd (𝟙 dR.dual ⊗ₘ M) dS.dual P (dP.dual ⊗ R)).choose
        simp only [cyclicShiftMirror, Category.assoc, reassoc_of% hc]
  case hL =>
    exact stbs_lowerB_core _ _ _ _ _ _ _ (stbsm_lowB_join dR dS dP M N Q)
      (braidNat_natural_inv (closeOpenMirror dR dP).hom (𝟙 dS.ev)) (stbsm_lowB_split dR dS dP) stbsm_br
      (stbsm_lowB_ctx dR dS dP M N Q) (stbsm_lowB_X3' dR dS dP M N Q) rfl

end Cattrace.ShadowDatum
