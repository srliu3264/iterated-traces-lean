import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsQhalfMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsRenestMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBottomCutGlueMirror

/-!
# Sorting the bottom opening, upper side: the bottom route restructured to the cut (`bottom_eq_cut_qhalf_mirror`, H-B°)

DAG node `lem_three_block_openings_sort_bot_upper_levels_bottom_cut` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md
v3.4, md5 aab8048c, §5), of hb's `SortBotLevelsBottomCut` (9d0414e1; node `lem_three_block_openings_sort_bot_levels_bottom_cut`),
generated token for token from the landed text by `gen/gen_boxes.py`. The bottom route of the upper three-block opening up to `B6°`
(`omegaBotOpenMirror`'s target), `splitBottomMirror⁻¹ ≪≫ kappaBotMirror ≪≫ omegaBotOpenMirror : W1° ≅ B6°`, as the landed parts read it
(`splitBottomMirror_symm_kappaBotMirror`, `head_flat_hom_extract_mirror`, `omegaBotOpenMirror_hom`), equals the cut `nestedCoevLHSMirror : W1° ≅ T_G1°`
(`SortBotLevelsCoevGenMirror`, at the route's letters by the bridges of `SortBotLevelsCoevMirror`) followed by `QhalfMirror : T_G1° ≅ B6°`
(`SortBotLevelsQhalfMirror`). With `nestedCoevLHSMirror_eq` and the Boxes identity's mirror this is the left half of
`kappaBotMirror_omegaBotMirror_eq_levels`. PROVED: the proof is the mirror of hb's (`SortBotLevelsBottomCutGlueMirror` and its chain).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

set_option maxHeartbeats 1600000 in
/-- Mirror of `bottom_eq_cut_qhalf` (`SortBotLevelsBottomCut`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **H-B, the restructuring of the bottom route to lv's cut.** Both sides are 2-cells `W1 ⟶ B6°` built from the landed cells; the proof is
by hand, in the steps of BOXES_WORDS.md §4.
LEFT, by `splitBottomMirror_symm_kappaBotMirror`, `head_flat_hom_extract_mirror`, `omegaBotOpenMirrorMirror_hom`: `coevExtractMirror` at `M`; the flat cells `k9FlatPairMirror⁻¹ …
k12FlatPairMirror⁻¹` at the seven letters `ℓ ∈ (N, R•_P, U_P ⊗ C'_P, a•_P, E'_P ⊗ U_P, L_P, Q)` of `G ⊗ 1_{R'}` (the `S`-closing passes them, row-major);
the merge `splitPairLLMirror⁻¹` of the seven at the strand `S'`; `k13 = unitBlockMerge (G ⊗ 1_{S'}) (1 ⊗ M)`; `evalTailUpper` (β); then `omegaBotOpenMirrorMirror`:
`blockUnitMerge⁻¹`, `compTensorLeftId cR cS (G ⊗ 1_{S'})`, the slot cell `innerOpenMirrorMirror` (= `w1Mirror`, `coevExtractMirror` at `N`, `w9Mirror`–`w12Mirror` at `Q`,
`unitBlockMerge (Q ⊗ 1)(1 ⊗ N)`, `tensorLeftComp₃`), the distribution and `omegaBotOpenMirrorRestMirror` (`blockInterchange⁻¹` at `f'` and at `a`,
`blockUnitMerge`). RIGHT: lv's `nestedCoevLHSMirror` (`coevExtractMirror` at `M`; `k9MirrorGen`–`k12MirrorGen` at `N`, `R•_P`, `U_P ⊗ C'_P` column-major; the merge of
the three at `S ⊗ R'`; `blockInterchange F3' (1 ⊗ M)`; `compTensorLeftId cR cS F3'`; `coevExtractMirror` at `N` in the slot; the distribution;
`blockInterchange⁻¹` at `a_{PP',P,S'}`; `blockUnitMerge`) then `QhalfMirror` ((α) the closing passes the four tail letters at `R'`, row-major; (γ) `Q`
passes the `P`-closing letters and `a` at the `RR` level, the letters re-merged into `f'`; (δ) `compTensorLeftId (1 ⊗ M) (U ⊗ (1 ⊗ N)) ((Q ⊗ 1) ⊗ 1)`
then `unitBlockMerge (Q ⊗ 1_{P'}) (1 ⊗ N_{S'})`; (β) `evalTailUpper`).
(1) Letters. `k*FlatPair⁻¹ = ((k*Cells R').flatIso (pairWordMirror dP N Q))⁻¹` is the pasting of the seven letter cells `k*Gen ℓ R'` in word order
(`BoxMoveGenericCellsFlat`, `CompCells.flatIso` by recursion on `.comp`/`.of`, `k*Gen_eval_hom`), so the left side's four flat cells are the 28 letter
cells row-major. Cells at different letters act on disjoint factors (`whisker_exchange`), so they equal: the twelve cells at `N`, `R•_P`, `U_P ⊗ C'_P`
column-major — lv's cells (2)–(4) — followed by the sixteen (α) cells at the tail letters, row-major, still at the strand `R'`. The common head
`coevExtractMirror at M ; (2)–(4)` is cancelled; the word there is `W_c`.
(2) Positions. On the right, (α) acts on the closing and the tail letters, factors 7–14 of `W_c`, while lv's cells (5)–(10) act on factors 1–6:
`whisker_exchange` moves (α) to the front. On the left, (β) acts on the closing alone: it moves to the end past every cell of `omegaBotOpenMirrorMirror`.
Both sides now read `(α) ; X ; (β)` from `W_c`, and `X` is to be compared from `W_d` (the seven letters at `S'`, the closing at `R`) to `B6°` before (β).
(3) k13 and the slot (BOXES_WORDS §4, PLAN §7.2 (iii)). On the left, `splitPairLLMirror⁻¹ ; k13 ; blockUnitMerge⁻¹ ; compTensorLeftId ; w1Mirror-in-the-slot`:
the split `w1Mirror` of `G ⊗ 1_{S'}` is a 2-cell on the box, pulled back through `compTensorLeftId` (`compTensorLeftId_natural`), `blockUnitMerge⁻¹`
(`unitBlockMerge_natural_left`) and `k13` (`blockUnitMerge_natural_left`) to the factor `(G ⊗ 1_{S'}) ⊗ U_{S⊗R'}`, where against the merge
`splitPairLLMirror⁻¹` it leaves the seven letters split at `(· ⊗ 1_{S'}) ⊗ U_{S⊗R'}` (`WordSplitAssoc`, `splitRight_refine_*`, `SplitGenericCellsFlat`:
`w1Mirror` is the word split at the strand `S'`, `splitPairLLMirror` the same split lifted by `⊗ U`, the difference the `tensorLeftComp` distribution). So the
left side is: `k13` at the composite = `blockUnitMerge_comp_left` at `F3' | T4'` (the front three letters merged at `S ⊗ R'` — lv's (5) — and the four
tail letters): `unitBlockMerge F3' (1 ⊗ M)` then `compTensorLeftId (1 ⊗ M) F3' T4'`; `blockUnitMerge⁻¹` at `F3' ≫ T4'` = `blockUnitMerge⁻¹ F3'`
followed by `T4' ⊗ U_{S⊗R'}` passing `1 ⊗ M` backwards, letter by letter (`blockInterchange⁻¹ (ℓ ⊗ 1_{S'}) (1 ⊗ M)`, `blockInterchange_comp_hom`;
the `blockUnitMerge`/`compTensorLeftId` bookkeeping of `TensoratorCellsNatural`); `compTensorLeftId cR cS (F3' ≫ T4')` = `compTensorLeftId cR cS
F3'` followed by the four tail letters entering the slot `C'_R ⊗ (−)` (`compTensorLeftId cR (cS ≫ F3') ℓ`, iterated). The front part
`unitBlockMerge F3' ; blockUnitMerge⁻¹ F3'` is lv's (6) `blockInterchange F3' (1 ⊗ M)` by definition, and `compTensorLeftId cR cS F3'` is lv's (7).
(4) The slot. Inside `C'_R ⊗ (−)` the left side applies `coevExtractMirror` at `N` to `cS ≫ F3'` (lv's (8), whiskered by the tail letters), then `w9Mirror`–`w12Mirror`
at `Q` and the join and `tensorLeftComp₃` on the tail letters. The tail letters entered the slot by `compTensorLeftId` (step 3), and a 2-cell on
them passes `compTensorLeftId` by `compTensorLeftId_natural`: so `w9Mirror`–`w12Mirror`, the join and the merge leave the slot as cells on the factors
`(ℓ ⊗ 1_{S'}) ⊗ U_{R⊗R'}` — su's slot sandwiches `tensorLeftComp ; ⊗.map₂ (k*Gen Q S' ×ₘ 𝟙) ; tensorLeftComp⁻¹` at the strand `R ⊗ R'`
(`tensorRight_slot_pasting`) — and the distribution of lv's (9) applies to `cS ≫ F3'` alone. The join `unitBlockMerge (Q ⊗ 1_{P'}) (1 ⊗ N_{S'})`
inside the slot becomes `⊗.map₂ (unitBlockMerge ×ₘ 𝟙 (𝟙 (R ⊗ R')))` on `((U ⊗ (1 ⊗ N)) ≫ ((Q ⊗ 1) ⊗ 1)) ⊗ U_{R⊗R'}`, which by
`unitBlockMerge_natural_left` passes `blockUnitMerge (U ⊗ (1 ⊗ N)) (1 ⊗ M)` (lv's last cell) to become (δ)'s `compTensorLeftId (1 ⊗ M) (U ⊗ (1 ⊗ N))
((Q ⊗ 1) ⊗ 1) ; ⊗.map₂ (unitBlockMerge ×ₘ 𝟙 (1 ⊗ M))`.
(5) The passive block. After step 3 the left side has `1 ⊗ M` before the four tail letters only through the `blockInterchange⁻¹`s of `omegaBotOpenMirrorRestMirror`
(at `f' ⊗ 1_{S'}` and `a_{Bx,P,S'}`, the letters after `Q`'s passage and the merge), while lv's (10) moves it back past `a_{PP',P,S'}` before `Q`'s
passage. The four `blockInterchange⁻¹ (ℓ ⊗ 1_{S'}) (1 ⊗ M)` of step 3 and the sandwiches of step 4 at the strand `R ⊗ R'` commute with
`blockInterchange⁻¹ … (1 ⊗ M)` by `blockInterchange_natural_left` (a 2-cell on the first argument passes the interchange), which turns the
strand-`R ⊗ R'` sandwiches into Qhalf's strand-`S ⊗ R'` sandwiches (γ) and `omegaBotOpenMirrorRestMirror`'s two `blockInterchange⁻¹`s (`blockInterchange_comp_hom`
at `f' = a ≫ (U ⊗ E') ≫ R` and at the merged word) into lv's (10) at `a_{PP'}` plus the inverses of step 3's letter interchanges, which cancel.
(6) Glue. Every remaining difference is the re-association of `≫` and of whiskers (`bicategory`), in `calc` steps of at most eight atoms. ∎ -/
theorem bottom_eq_cut_qhalf_mirror :
    ((splitBottomMirror dR dS dP M N Q).symm ≪≫ kappaBotMirror dR dS dP M N Q ≪≫ omegaBotOpenMirror dR dS dP M N Q).hom =
      (nestedCoevLHSMirror dR.coev dS.coev dP.coev dS.ev dP.ev M N (upperTail dR Q)).hom ⊗≫
      (QhalfMirror dR dS dP M N Q).hom := by
  rw [← Iso.trans_assoc, Iso.trans_hom, splitBottomMirror_symm_kappaBotMirror, head_flat_hom_extract_mirror, omegaBotOpenMirror_hom_front, nestedCoevLHSMirror_hom_split, QhalfMirror_hom, qhalfGenMirror_hom_eq, qPassJoinGenMirror_hom_eq]
  dsimp only [upperTail]
  simp only [tailUnderMirror, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 (splitWordMirror dR dS dP M N Q) ⊗≫
        (coevExtractMirror dR.coev dS.coev M).hom ▷ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ (triFiveMirror dR.dual dP ≫ (𝟙 dR.dual ⊗ₘ Q)) ≫ braid dR.dual R ≫ dR.ev) ⊗≫
        (𝟙 (runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ (𝟙 dR.dual ⊗ₘ runitInv P) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev) ⊗≫ runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ (assoc dR.dual S (dS.dual ⊗ S) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ◁ ((k9FlatPairMirror dR.dual dP N Q).inv ▷ (braid dR.dual R ≫ dR.ev))))))) ⊗≫ runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ (assoc dR.dual S (dS.dual ⊗ S) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((k10FlatPairMirror dR.dual dS.ev dP N Q).inv ▷ ((𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))))) ⊗≫ runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ (assoc dR.dual S (dS.dual ⊗ S) ◁ ((k11FlatPairMirror dR.dual S dS.dual dP N Q).inv ▷ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))) ⊗≫ runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((k12FlatPairMirror dR.dual S dS.dual dP N Q).inv ▷ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))) ⊗≫ 𝟙 (runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (runitInv P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (assocInv P dP.dual P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (lunit P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ Q)) ≫ assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)) ⊗≫
        runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((splitPairLLMirror dS.dual (dR.dual ⊗ S) dP N Q).inv ▷ (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))) ⊗≫
        (k13UnderMirror dR dS dP M N Q).hom ⊗≫
        (runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q))))) ◁ (evalTailUpper dR dS).hom ⊗≫
        (openFrontMirror dR dS dP M N Q).hom ▷ (cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ⊗≫
        𝟙 (runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev)) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) := by
        bicategory
    _ = 𝟙 (splitWordMirror dR dS dP M N Q) ⊗≫
          (coevExtractMirror dR.coev dS.coev M).hom ▷ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ (triFiveMirror dR.dual dP ≫ (𝟙 dR.dual ⊗ₘ Q)) ≫ braid dR.dual R ≫ dR.ev) ⊗≫
          (runitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((assoc dR.dual S (dS.dual ⊗ S)) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ◁ ((k9MirrorGen dR.dual N).hom ▷ ((𝟙 dR.dual ⊗ₘ runitInv P) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ ((𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)))))))) ⊗≫
          (runitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((assoc dR.dual S (dS.dual ⊗ S)) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((k10MirrorGen dR.dual dS.ev N).hom ▷ ((𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ runitInv P) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ ((𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))))))) ⊗≫
          (runitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((assoc dR.dual S (dS.dual ⊗ S)) ◁ ((k11MirrorGen dR.dual S dS.dual N).hom ▷ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ runitInv P) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ ((𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)))))) ⊗≫
          (runitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((k12MirrorGen dR.dual S dS.dual N).hom ▷ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ runitInv P) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ ((𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))))) ⊗≫
          (runitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ◁ ((assoc dR.dual S (dS.dual ⊗ P)) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) ◁ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 P)) ◁ ((k9MirrorGen dR.dual (runitInv P)).hom ▷ ((𝟙 dR.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ ((𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))))))))) ⊗≫
          (runitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ◁ ((assoc dR.dual S (dS.dual ⊗ P)) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) ◁ ((k10MirrorGen dR.dual dS.ev (runitInv P)).hom ▷ ((𝟙 dR.dual ⊗ₘ lunit (P ⊗ unitObj B)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ ((𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)))))))) ⊗≫
          (runitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ◁ ((assoc dR.dual S (dS.dual ⊗ P)) ◁ ((k11MirrorGen dR.dual S dS.dual (runitInv P)).hom ▷ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 (P ⊗ unitObj B))) ≫ (𝟙 dR.dual ⊗ₘ lunit (P ⊗ unitObj B)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ ((𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))))))) ⊗≫
          (runitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ◁ ((k12MirrorGen dR.dual S dS.dual (runitInv P)).hom ▷ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual (P ⊗ unitObj B)) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 (P ⊗ unitObj B))) ≫ (𝟙 dR.dual ⊗ₘ lunit (P ⊗ unitObj B)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ ((𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)))))) ⊗≫
          (runitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ◁ ((𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ runitInv P)) ◁ ((assoc dR.dual S (dS.dual ⊗ (P ⊗ unitObj B))) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual (P ⊗ unitObj B)) ◁ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 (P ⊗ unitObj B))) ◁ ((k9MirrorGen dR.dual (𝟙 P ⊗ₘ dP.coev)).hom ▷ ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ ((𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)))))))))) ⊗≫
          (runitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ◁ ((𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ runitInv P)) ◁ ((assoc dR.dual S (dS.dual ⊗ (P ⊗ unitObj B))) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual (P ⊗ unitObj B)) ◁ ((k10MirrorGen dR.dual dS.ev (𝟙 P ⊗ₘ dP.coev)).hom ▷ ((𝟙 dR.dual ⊗ₘ lunit (P ⊗ (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ ((𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))))))))) ⊗≫
          (runitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ◁ ((𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ runitInv P)) ◁ ((assoc dR.dual S (dS.dual ⊗ (P ⊗ unitObj B))) ◁ ((k11MirrorGen dR.dual S dS.dual (𝟙 P ⊗ₘ dP.coev)).hom ▷ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 (P ⊗ (dP.dual ⊗ P)))) ≫ (𝟙 dR.dual ⊗ₘ lunit (P ⊗ (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ ((𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)))))))) ⊗≫
          (runitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ◁ ((𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ runitInv P)) ◁ ((k12MirrorGen dR.dual S dS.dual (𝟙 P ⊗ₘ dP.coev)).hom ▷ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual (P ⊗ (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 (P ⊗ (dP.dual ⊗ P)))) ≫ (𝟙 dR.dual ⊗ₘ lunit (P ⊗ (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ ((𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))))))) ⊗≫
          ((cutFrontGenMirror dR.coev dS.coev dP.coev M N).hom ▷ (assoc dR.dual S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual (P ⊗ (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 (P ⊗ (dP.dual ⊗ P)))) ≫ (𝟙 dR.dual ⊗ₘ lunit (P ⊗ (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev) ≫ (runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev)) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P))) ◁ (tailPassGenMirror dS.ev dP.ev Q (braid dR.dual R ≫ dR.ev)).hom) ⊗≫
          (qPassJoinFrontMirror dR.coev dS.coev dP.coev dP.ev M N Q).hom ▷ (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev) ⊗≫
          (runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev)) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) ◁ (evalTailUpper dR dS).hom ⊗≫
          𝟙 (runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev)) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) :=
        (bottom_cut_glue₁_mirror dR dS dP M N Q).trans (bottom_cut_glue₂_mirror dR dS dP M N Q)
    _ = _ := by
        bicategory

end Cattrace.ShadowDatum
