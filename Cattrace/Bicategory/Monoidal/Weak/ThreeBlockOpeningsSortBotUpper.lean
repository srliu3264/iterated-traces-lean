import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.UpperLevels
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotSplitMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SplitBottomMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsAssemblyMirror

/-!
# The bottom route of the upper three-block opening, sorted to the canonical form

DAG node `lem_three_block_openings_sort_bot_upper` (G2; design `lean/.sandbox/G2/residue_design/CANONICAL_FORMS.md` v3.4, md5 aab8048c,
§3 (ii), §5 the mirror dictionary, §15.3; UPPER_NOTES.md §1). Over `[SymmetricMonoidalBicategoryWeak B]`, at `j = 1`
(`(A₁, A₂, A₃) = (R, S, P)`, `(f₁, f₂, f₃) = (M, N, Q)`, `F = M ⊙ (T_S ⊙ N)`, `G = N ⊙ (T_P ⊙ Q)`), upper data: the right route of (O°),
`Sh°_R(a°_1) ; κ°^{(b)}_1 ; ω°^{bot}_1 = closedAssocMirror ≪≫ kappaBotMirror ≪≫ omegaBotMirror : Cl°_1 ≅ Φ°_3^{[1]}` (the landed cells
`closedAssocMirror`, `k1Mirror`-`k20Mirror` at `(M, G)` in the slot `1_{R'} ⊗ (−)`, `omegaBotOpenMirror`, `omegaBotCloseMirror`,
`omegaBotRebracketFrontMirror`, `omegaBotRebracketBackMirror`), equals the canonical opening in the bottom evaluation order,
`canonicalOpenBotMirror = splitIsoMirror ≪≫ coevLevelMirror ≪≫ boxLevelMirror ≪≫ evalLevelBotMirror ≪≫ assemblyBotMirror`
(`Weak.ThreeBlockCanonical.UpperLevels`, bc, md5 5aed4ff3). Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14
(`fig:shadow_isomorphism_assoc`, `iterated_traces.tex` l. 1111: "all regions commute by the naturality of the monoidal symmetry map and the
unit maps"), read for the second shadow of Theorem 6.18 (the upper side, l. 1244); the regions are steps S1°-S5° of
`lem_shadow_three_block_openings_agree_upper_weak` (right route), assigned to the levels of the canonical form by the design.

This module is the MIRROR of `Weak.ThreeBlockOpeningsSortBot` (G4 hand SB, md5 72abeac5) under the dictionary of
`def_shadow_functor_either_side` (tensor factors reversed, the box in the SECOND slot, `a ↔ a•`, `L ↔ R`, `b_{X,Y} ↔ b_{Y,X}`,
`tensorRightComp ↔ tensorLeftComp`, `unitBlockMerge ↔ blockUnitMerge`, every landed cell ↔ its `…Mirror`), in SB's two-part shape.

## State of this module (G2 hand su, 2026-11-14; re-cut 16:5xZ as the mirror of bc's SplitBottom set)

The node's theorem `closedAssocMirror_kappaBotMirror_omegaBotMirror_eq_canonicalOpenBotMirror` is PROVED from S1° and the levels lemma.
S1°, `splitBottomMirror` and `closedAssocMirror_trans_splitBottomMirror`, is PROVED and lives in `ThreeBlockOpenings/SplitBottomMirror` (moved
verbatim, so that the upper levels parts `SortBotLevelsHeadMirror` … import it without this module, and this module can import their assembly
when the levels lemma is proved inline here — the mirror of the lower re-cut `ThreeBlockOpenings/SplitBottom`): through the mirror bricks
`ThreeBlockOpenings/SortBotSplitMirror` (the two splittings agree in the slot, `bottomSlotMirror_eq`) and `ThreeBlockCells/SplitGenericCellsFlatMirror`
(the `tensorLeft` word-splitting kit `wordL`/`splitLeft` and `w1MirrorGen_hom_eq`), the transcription of SB's `SortBotSplit`/`SplitGenericCellsFlat` on
MS's pseudofunctor-generic `WordSplitAssoc`. The levels lemma `kappaBotMirror_omegaBotMirror_eq_levels` is the one named `sorry`, with the mirror of
SB's steps S2-S6 in its docstring and its own DAG node `lem_three_block_openings_sort_bot_upper_levels`; it is PROVED inline here from its three named
parts — `nestedCoevLHSMirror_eq` (G1°, `SortBotLevelsCoevEqMirror`), `bottom_eq_cut_qhalf_mirror` (H-B°, `SortBotLevelsBottomCutMirror`),
`boxes_identity_mirror` (H-C°, `SortBotLevelsBoxesMirror`) — and the landed glue (`splitBottomMirror_symm_kappaBotMirror`, `head_flat_hom_extract_mirror`,
`omegaBotOpenMirror_hom`, `tail_hom_mirror`, `canonicalBotMirror_hom`, the bridges of `SortBotLevelsCoevMirror`); `sorryAx` enters only through the three
named parts until their proofs land. The proof text is the mirror of bc's inline proof (ThreeBlockOpeningsSortBot 7866e7c7, `gen/gen_reland_upper.py`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)


set_option maxHeartbeats 3200000 in
/-- **S2°-S6°**: the sorted route after the splitting, `splitBottomMirror⁻¹ ; κ°^{(b)}_1 ; ω°^{bot}_1 = coevLevelMirror ; boxLevelMirror ;
evalLevelBotMirror ; assemblyBotMirror` as isomorphisms `W1° ≅ Φ°_3^{[1]}` — `closedAssocMirror_kappaBotMirror_omegaBotMirror_eq_canonicalOpenBotMirror`
(below) with S1° applied (`closedAssocMirror = splitIsoMirror ≪≫ splitBottomMirror.symm`, `closedAssocMirror_trans_splitBottomMirror`) and
`splitIsoMirror` cancelled against the first factor of `canonicalOpenBotMirror`. DAG node `lem_three_block_openings_sort_bot_upper_levels` (G2; a
stage-1 part of `lem_three_block_openings_sort_bot_upper`, whose steps S2°-S6° it is). Source: Campbell–Ponto, proof of Proposition 6.11,
Figure 6.14 (`iterated_traces.tex` l. 1111), read for the upper side; design CANONICAL_FORMS.md v3.4 (md5 aab8048c) §3 (ii), §5. The mirror of
SB's `kappaBot_omegaBot_eq_levels` (node `lem_three_block_openings_sort_bot_levels`), statement and plan.
PROOF (in words; every cell genuine over the weak class, no cast; SB's S2-S6 read through the dictionary). After `Iso.ext` both sides are
2-cells `W1° ⟶ Φ°_3^{[1]}` glued by the coherence of `⊙`. On the left, `splitBottomMirror⁻¹` merges the fourteen factors of `W1°` back into
`1 ⊗ (M ⊙ (T_S ⊙ G))` and `kappaBotMirror`'s `k1Mirror dR dS M G` splits the first seven again (`k1Mirror = w1MirrorGen`,
`SplitGenericCellsFlatMirror.w1MirrorGen_hom_eq`): the two cancel up to the inverse `w1MirrorGen` at `G` of `splitBottomMirror`
(`SortBotSplitMirror`), so the left side reads `W1°` with `1 ⊗ G` merged from its seven factors, followed by the cells of `kappaBotMirror`
after k1° (k2°-k20° at `(M, G)`) and all of `omegaBotMirror`; the right side is the four level isomorphisms of bc's `UpperLevels`. Then:
S2° (the composite box `G`). The cells of `kappaMirror dR dS M G` at `1_{R'} ⊗ G` are `k9Mirror dR G`, `k10Mirror dR dS G`, `k11Mirror dR dS G`,
`k12Mirror dR dS G` (k2°-k8° act on `M`, a factor). By `KappaMirrorGenericCells2.k9Mirror_eq_k9MirrorGen`, `k10Mirror_eq_k10MirrorGen` and
`KappaMirrorGenericCells.k11Mirror_eq_k11MirrorGen`, `k12Mirror_eq_k12MirrorGen` they are the generic cells `k9MirrorGen R' G`,
`k10MirrorGen R' E'_S G`, `k11MirrorGen R' S S' G`, `k12MirrorGen R' S S' G`, and by `UpperCellsComp.k9Mirror_comp_inv`, `k10Mirror_comp_inv` and
`KappaMirrorGenericCells.k11MirrorGen_comp_inv`, `k12MirrorGen_comp_inv` each is, at the composite `G = g₁ ⊙ g₂`, the pasting of the same cell at
`g₁` and at `g₂` with `tensorLeftComp` splitting the box in front and merging it behind; iterated along the right-nested word
`N ⊙ (R•_P ⊙ ((U_P ⊗ C'_P) ⊙ (a•_{P,P',P} ⊙ ((E'_P ⊗ U_P) ⊙ (L_P ⊙ Q)))))` (six applications each) this writes k9°-k12° at `G` as the factor cells at
`N, R•_P, U_P ⊗ C'_P, a•_{P,P',P}, E'_P ⊗ U_P, L_P, Q`, FIRST factor first (`L`, `E'_S`, `a•`, `a` move right past the box), with the merges
`tensorLeftComp` between them, which cancel against the splittings of S1° and against the splitting of `k13° = blockUnitMerge (1 ⊗ M) (1' ⊗ G)` at
the composite box (the mirror of `UnitBlockMergeComp.unitBlockMerge_comp_left` — the join at the SECOND block's first factor followed by
`compTensorLeftId`, the box split by `tensorLeftComp`, iterated along `1' ⊗ G`'s factors; a brick to write, as is the mirror of SB's
`SortBotBoxDecomp`, the five cells at `G` decomposed along the seven factors).
S3° (the inner opening). `omegaBotOpenMirror` isolates `C'_S ⊙ (1_{S'} ⊗ G)` inside `C'_R ⊗ (−)` (`unitBlockMerge⁻¹`, `compTensorLeftId`) and
applies `innerOpenMirror dS dP N Q` there: `w1Mirror dS dP N Q` (the same seven-fold splitting of `1_{S'} ⊗ G` as S1°'s, now on the strand `S'`),
`k2Mirror dS N`, `k3Mirror dS dP N`, `runitInvTensor S' S`, `k5Mirror dS`, `k6Mirror dS dP`, `blockUnitMerge dS.coev dP.coev`, `k8Mirror dS dP N`
(the P-pair's coevaluation to the front past `N`) and `w9Mirror dS Q`, `w10Mirror dS dP Q`, `w11Mirror dS dP Q`, `w12Mirror dS dP Q`,
`blockUnitMerge`, `tensorLeftComp₃` (the box `Q` before `blockCloseMirror dP`), then distributes the result (`tensorIdCompLeft⁻¹`,
`compTensorLeftId⁻¹`, `tensorLeftComp⁻¹`, `omegaBotOpenRestMirror`). Lift every cell out of the slot `C'_R ⊗ (−)`
(`TensorSlotLift.tensorLeft_map₂_whiskerLeft/Right_weak`; `CompTensorLeftIdNatural.compTensorLeftId_natural(_left)`,
`tensorIdCompLeft_natural(_left)` and their `_inv` forms) so that it acts on the fourteen-factor word of S1°; the strand it acts under is `S'`
where the canonical form's `coevLevelMirror`/`boxLevelMirror` act under `R'` (the whole S-block `(1 ⊗ M) ⊗ (1' ⊗ G)` sits behind k13°):
commute the lifted cells backwards past k14°-k20° (the S-pair's evaluation, disjoint factors: `whisker_exchange`) and past k13°, k12°, …, k9° at
the factors of `G` other than the one each cell moves (`whisker_exchange`), and through the factor cells they share a factor with by the
naturality of `L`, the interchange, `a`, `a•` in 2-cells (`lunitNat`'s `naturality_naturality`, `blockInterchange_natural_left/right`,
`assocNat`/`assocInvNat`'s `naturality_naturality` — the mirror of SB's `KappaGenericCellsNatural`, a brick to write), until each sits right
after S1°'s splitting, under `R'`: this turns the P-pair's coevaluation moves of `innerOpenMirror` into `k2MirrorGen R' f`, `k3MirrorGen R' C'_P f`,
`k8MirrorGen R' f (P' ⊗ P)` at the factors (`KappaMirrorGenericCells(2)`) and `Q`'s moves into `k9MirrorGen R' Q`, …, exactly the cells
`coevLevelMirror` and `boxLevelMirror` are built from (CANONICAL_FORMS.md §2.1 mirrored; the header of `UpperLevels`).
S4° (the order of the two coevaluation moves). After S3° the left side has the S-pair's coevaluation moves (`k2Mirror dR M`, …, `k8Mirror dR dS M`)
BEFORE the P-pair's; `coevLevelMirror = coevMovePMirror ≪≫ coevMoveSMirror` has `C'_P` first then `C'_S`. The two groups act on disjoint factors
except where `U ⊗ C'_P` passes `U_S ⊗ C'_S`, `R•_S`, `M` and `C'_R`: there the cells are `k3MirrorGen`-type interchanges, which commute with the
S-moves by `blockInterchange_natural_*` and `whisker_exchange`; so the two groups exchange (one `whisker_exchange` per pair of disjoint cells,
one naturality per shared factor), giving `coevLevelMirror` — up to the prefix cells.
S5° (the level nesting, the (w5°) half of this lemma). The left side's prefix after S3° is `R•_I ⊙ (U_I ⊗ R•_I)`, its coevaluations
`C'_R ⊗ (C'_S ⊗ C'_P)`, its boxes `(1 ⊗ M) ⊗ ((1 ⊗ N) ⊗ (1 ⊗ Q))` (RIGHT-nested, the target of `omegaBotOpenMirror`), renested only at the end by
`omegaBotRebracketFrontMirror`'s `runitInvUnitSplit`, `(assocNat dR.coev dS.coev dP.coev)⁻¹`, `(assocNat (1 ⊗ M) (1 ⊗ N) (1 ⊗ Q))⁻¹` together
with the strand rebracketing. These three cells act on the prefix, C- and box letters only, disjoint from everything between them and the box
level (`omegaBotTailMirror`'s evaluation moves, `rebracketPreMirror`, `braidNat`): move them back by `whisker_exchange` to the end of the box
level, where `a`-naturality at the three coevaluations followed by `a`-naturality at the three boxes, preceded by the right-nested creation of
the prefix (`runitInvUnitSplit`) and of `C'_R ⊗ (C'_S ⊗ C'_P)` (`blockUnitMerge`, `unitBlockMerge` of `omegaBotOpenRestMirror`), equal the
left-nested creation `coevLevelMirror`/`boxLevelMirror` perform (`blockUnitMerge (dR.coev ⊗ dS.coev) dP.coev`-type cells and the prefix
`R•_I ⊙ (R•_I ⊗ U_I)` created by k5°, k6°, `runitInvTensor` under `(−) ⊗ C'_P`): the coherence identity of `a`-naturality against the tensorator
grouping — `assocNat` at `(C'_R, C'_S, C'_P)` is the composite of `blockUnitMerge`/`unitBlockMerge` cells in the two bracketings
(`TensoratorCellsNatural`, `blockUnitMerge_natural*`, the pseudofunctor axioms of `⊗` as in `AssocSlotComp2`'s constraint lemmas), and
`runitInvUnitSplit` is its definition in `ShadowThreeBlockRebracketUpper` (the mirror of `lunitInvUnitSplit`).
S6° (identification). What remains of the left side after S1°-S5° is `splitIsoMirror`, `coevLevelMirror`, `boxLevelMirror`, then k14°-k20° at
`(M, G)` decomposed (the S-pair's closing word through `b_{R',R}` and `E'_S` collected: `evalTailUpper dR dS` of `UpperLevels` with the composite
box's factors in front), `omegaBotTailMirror` (`strandShiftFirstMirror R R' S S' V (blockCloseMirror dP R)`, `closeOpenMirror dR dP`,
`evalTailMirror`) and the strand/suffix cells of (w5°) (`rebracketPreMirror`, `braidNat` at the five-strand rebracketing,
`rebracketPostAMirror`/`rebracketPostBMirror`, `runitUnitMerge`): by definition these are `evalLevelBotMirror` (bc's `UpperLevels`:
`evalCloseBotMirror` under the four prefix factors, the bottom order — `slotCloseSplitMirror` and `slotToCarriedMirror` (`k8MirrorGen⁻¹` ×3,
`pentagonInvPairMirror`, `k6Gen`, `leftTwoUnitorAssocInv`: the S-closing's slot cells read at the carried block, which is where the
S2°-decomposed factors of k14°-k20° that act in the S-slot land after S3°/S4°), `boxPastCloseMirror` (`k9MirrorGen`, `k10MirrorGen`, `k11MirrorGen`
at `f° = blockCloseMirror dP R`), `prefixRegroupMirror` (`pentShiftRight`, `assocCounit`, `k16Gen` ×2), `evalTailUpper dR dS` (`blockCloseMirror dS`
through `b` first), `omegaBotTailMirror` (`blockCloseMirror dP` through the shift in its first slot, `closeOpenMirror dR dP`, `evalTailMirror`),
`botAssemblyMirror⁻¹`) followed by `assemblyBotMirror = whisker (botAssemblyMirror ≪≫ cyclicShiftThreeMirrorFirstIso)` (`Strands`:
`cyclicShiftThreeMirrorFirstIso` is `rebracketPreMirror`, `braidNat`, `rebracketPostA/BMirror` at the strands; `botAssemblyMirror` is the
mirrored `closePhi`, `botTailShift`), where the seam `botAssemblyMirror⁻¹ ≪≫ botAssemblyMirror` cancels (`Iso.symm_self_id`); the glue is the
coherence of `⊙` (`bicategory`). The seam lesson of the parent's note: across `(tensorFun B).map`/`⊗ₘ` seams use `erw`, pre-associated
`have`s, explicit-argument lemmas, a final `try rfl`. ∎ -/
theorem kappaBotMirror_omegaBotMirror_eq_levels :
    (splitBottomMirror dR dS dP M N Q).symm ≪≫ kappaBotMirror dR dS dP M N Q ≪≫ omegaBotMirror dR dS dP M N Q =
      coevLevelMirror dR dS dP M N Q ≪≫ boxLevelMirror dR dS dP M N Q ≪≫ evalLevelBotMirror dR dS dP M N Q ≪≫
        assemblyBotMirror dR dS dP M N Q := by
  have hL : ((splitBottomMirror dR dS dP M N Q).symm ≪≫ kappaBotMirror dR dS dP M N Q ≪≫ omegaBotMirror dR dS dP M N Q).hom = ((splitBottomMirror dR dS dP M N Q).symm ≪≫ kappaBotMirror dR dS dP M N Q ≪≫ omegaBotOpenMirror dR dS dP M N Q).hom ≫ (omegaBotCloseMirror dR dS dP M N Q ≪≫ omegaBotRebracketFrontMirror dR dS dP M N Q ≪≫ omegaBotRebracketBackMirror dR dS dP M N Q).hom := by
    simp only [omegaBotMirror, Iso.trans_hom, Category.assoc]
  have hb := congrArg Iso.hom (boxes_identity_mirror dR dS dP M N Q)
  apply Iso.ext
  rw [canonicalBotMirror_hom, hL, bottom_eq_cut_qhalf_mirror, tail_hom_mirror, nestedCoevLHSMirror_eq, ← coevMovePMirror_eq_gen, ← coevMoveSMirror_eq_gen, ← boxMoveNMirror_eq_gen]
  simp only [Iso.trans_hom, bicategoricalIsoComp, bicategoricalComp, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp, Category.comp_id, Category.assoc] at hb ⊢
  calc _ = (dR.coevMovePMirror dS dP M N Q).hom ≫ (dR.coevMoveSMirror dS dP M N Q).hom ≫ (dR.boxMoveNMirror dS dP M N Q).hom ≫ ((nestedCoevConvMirror dR.coev dS.coev dP.coev dS.ev dP.ev M N (upperTail dR Q)).hom ≫ (QhalfMirror dR dS dP M N Q).hom ≫ (BicategoricalCoherence.iso : B6WordMirror dR dS dP M N Q ≅ (runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev)) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)))) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))).hom ≫ (renestGenMirror dP.coev dS.coev dR.coev (𝟙 dP.dual ⊗ₘ Q) (𝟙 dS.dual ⊗ₘ N) (𝟙 dR.dual ⊗ₘ M)).hom ▷ ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≫ (BicategoricalCoherence.iso : (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R)) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≅ W3pWordMirror dR dS dP M N Q).hom) ≫ (BicategoricalCoherence.iso : (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R)) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≅ W3pWordMirror dR dS dP M N Q).inv ≫ (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R)) ◁ ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁ (omegaBotTailMirror dR dS dP).hom) ⊗≫ (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ◁ ((cyclicShiftThreeMirrorFirstIso R dR.dual P dP.dual S dS.dual).hom ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = (dR.coevMovePMirror dS dP M N Q).hom ≫ (dR.coevMoveSMirror dS dP M N Q).hom ≫ (dR.boxMoveNMirror dS dP M N Q).hom ≫ ((dR.boxMoveQMirror dS dP M N Q).hom ≫ runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ◁ ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ◁ (evalCloseBotHeadMirror dR dS dP).hom))) ≫ (BicategoricalCoherence.iso : _ ≅ W3pWordMirror dR dS dP M N Q).hom) ≫ (BicategoricalCoherence.iso : (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R)) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≅ W3pWordMirror dR dS dP M N Q).inv ≫ (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R)) ◁ ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁ (omegaBotTailMirror dR dS dP).hom) ⊗≫ (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ◁ ((cyclicShiftThreeMirrorFirstIso R dR.dual P dP.dual S dS.dual).hom ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ⊗≫ 𝟙 _ := by
        rw [hb]
    _ = _ := by
        bicategory

/-- **The right route of (O°), sorted** (DAG node `lem_three_block_openings_sort_bot_upper`): `Sh°_R(a°_1) ; κ°^{(b)}_1 ; ω°^{bot}_1 =
canonicalOpenBotMirror` as isomorphisms `Cl°_1 ≅ Φ°_3^{[1]}`. Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14
(`iterated_traces.tex` l. 1111), read for the upper side (l. 1244); CANONICAL_FORMS.md v3.4 §3 (ii), §5, the node's steps S1°-S5°. The mirror of
SB's `closedAssoc_kappaBot_omegaBot_eq_canonicalOpenBot`.

PROOF (in words; every cell genuine over the weak class, no cast). Both sides are composites of the invertible cells of
`ShadowRearrangementUpper` (k1°-k20°), `ShadowThreeBlockOpeningCellsUpper` (w1°, w9°-w12°, `innerOpenMirror`, `closeOpenMirror`,
`strandShiftFirstMirror`), `ShadowThreeBlockRebracketUpper` ((w5°)) and `ShadowThreeBlockOpeningUpper`, glued by the coherence of `⊙` (`≪⊗≫`);
compare them after `Iso.ext` as 2-cells `closedFormMirror ⟶ necklaceThreeMirror`, moving each cell of the left side to its level of the canonical
form by the sorting invariant of the design (§3): a cell commutes with a cell on DISJOINT tensor factors by `whisker_exchange`, a MOVING cell
(`R•`, `L`, `a`, `a•`, `b`, a tensorator) commutes with a 2-cell applied to a factor of the 1-cell it transports by its naturality in 2-cells
(`braidNat_natural`, `StrongTrans.naturality_naturality`/`iterNat_naturality`, `tensorLeftComp_natural_*`, `blockUnitMerge_natural*`,
`blockInterchange_natural_*`, `compTensorLeftId_natural`, `tensorIdCompLeft_natural`), and a cell at a COMPOSITE box is first decomposed
into the cells at its factors (S2°).

S1° (the splitting). `closedAssocMirror = Sh°_R(α_ ≪≫ M ◁ α_)` followed by `eqToIso (mirrorShadowFunctor_obj …)` and `k1Mirror dR dS M G`
(seven factors, the box `1_{R'} ⊗ G` composite) followed by the seven-fold splitting of `1_{R'} ⊗ G` (six `tensorLeftComp⁻¹`:
`KappaMirrorGenericCells2.w1MirrorGen dR.dual dP N Q`; `k1Mirror dR dS M G = w1MirrorGen dR.dual dS M G` by `k1Mirror_eq_w1MirrorGen`) equals
`splitIsoMirror` (= `eqToIso`, `k1Mirror dR dP F Q`, `w1Mirror dR dS M N`): the two ways of splitting `1 ⊗ ((M ⊙ T_S ⊙ N) ⊙ (T_P ⊙ Q))` into
fourteen factors differ only by the associator `α_` of `⊙` on the box, which `Sh°_R(a°)` carries (`mirrorShadowFunctor_map`:
`(tensorFun B).map₂ (𝟙 ×ₘ α)` whiskered), and the collected tensorators of `tensorLeft R'` along the two bracketings agree by the pseudofunctor's
associator axiom (`splitLeft_assoc`, MS's `wordSplitIso_assoc`), applied twice along the tree, with the refinements
(`SortBotSplitMirror.bottomSlotMirror_eq`).
The steps S2°-S6° are the docstring of `kappaBotMirror_omegaBotMirror_eq_levels` (above).
PROOF: S1° (`closedAssocMirror_trans_splitBottomMirror`, so `closedAssocMirror = splitIsoMirror ≪≫ splitBottomMirror.symm`), then
`splitIsoMirror` cancels against the first factor of `canonicalOpenBotMirror = splitIsoMirror ≪≫ coevLevelMirror ≪≫ boxLevelMirror ≪≫
evalLevelBotMirror ≪≫ assemblyBotMirror` (bc's definition), and what remains is `kappaBotMirror_omegaBotMirror_eq_levels`. -/
theorem closedAssocMirror_kappaBotMirror_omegaBotMirror_eq_canonicalOpenBotMirror :
    closedAssocMirror dR dS dP M N Q ≪≫ kappaBotMirror dR dS dP M N Q ≪≫ omegaBotMirror dR dS dP M N Q =
      canonicalOpenBotMirror dR dS dP M N Q := by
  have h : closedAssocMirror dR dS dP M N Q = splitIsoMirror dR dS dP M N Q ≪≫ (splitBottomMirror dR dS dP M N Q).symm := by
    rw [← closedAssocMirror_trans_splitBottomMirror dR dS dP M N Q, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  rw [h, Iso.trans_assoc, kappaBotMirror_omegaBotMirror_eq_levels]
  rfl

end Cattrace.ShadowDatum
