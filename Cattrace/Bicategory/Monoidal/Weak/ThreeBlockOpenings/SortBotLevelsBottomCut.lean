import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsQhalf
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsRenest
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBottomCutGlue

/-!
# Sorting the bottom opening: the bottom route restructured to lv's cut (`bottom_eq_cut_qhalf`, H-B)

DAG node `lem_three_block_openings_sort_bot_levels` (G2 hand hb; bc's PLAN.md §7.2 (iv) step 1, BOXES_WORDS.md §1, §4). The bottom route of the
lower three-block opening up to `B6` (`omegaBotOpen`'s target), `splitBottom⁻¹ ≪≫ kappaBot ≪≫ omegaBotOpen : W1 ≅ B6`, as the landed parts read it
(`splitBottom_symm_kappaBot`, `head_flat_hom_extract`, `omegaBotOpen_hom`), equals lv's cut `nestedCoevLHS : W1 ≅ T_G1` (`SortBotLevelsCoevGen`, at
the route's letters by the `rfl` bridges of `SortBotLevelsCoev`) followed by `Qhalf : T_G1 ≅ B6` (`SortBotLevelsQhalf`). With lv's
`nestedCoevLHS_eq` and bc's Boxes identity this is the left half of `kappaBot_omegaBot_eq_levels`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

set_option maxHeartbeats 1600000 in
/-- **H-B, the restructuring of the bottom route to lv's cut.** Both sides are 2-cells `W1 ⟶ B6` built from the landed cells; the proof is
by hand, in the steps of BOXES_WORDS.md §4.
LEFT, by `splitBottom_symm_kappaBot`, `head_flat_hom_extract`, `omegaBotOpen_hom`: `coevExtract` at `M`; the flat cells `k9FlatPair⁻¹ …
k12FlatPair⁻¹` at the seven letters `ℓ ∈ (N, L•_P, C'_P ⊗ U_P, a_P, U_P ⊗ E'_P, R_P, Q)` of `G ⊗ 1_{R'}` (the `S`-closing passes them, row-major);
the merge `splitPairRR⁻¹` of the seven at the strand `S'`; `k13 = unitBlockMerge (G ⊗ 1_{S'}) (M ⊗ 1)`; `evalTailLower` (β); then `omegaBotOpen`:
`blockUnitMerge⁻¹`, `compTensorRightId cR cS (G ⊗ 1_{S'})`, the slot cell `innerOpen` (= `w1`, `coevExtract` at `N`, `w9`–`w12` at `Q`,
`unitBlockMerge (Q ⊗ 1)(N ⊗ 1)`, `tensorRightComp₃`), the distribution and `omegaBotOpenRest` (`blockInterchange⁻¹` at `f'` and at `a•`,
`blockUnitMerge`). RIGHT: lv's `nestedCoevLHS` (`coevExtract` at `M`; `k9Gen`–`k12Gen` at `N`, `L•_P`, `C'_P ⊗ U_P` column-major; the merge of
the three at `S ⊗ R'`; `blockInterchange F3' (M ⊗ 1)`; `compTensorRightId cR cS F3'`; `coevExtract` at `N` in the slot; the distribution;
`blockInterchange⁻¹` at `a•_{PP',P,S'}`; `blockUnitMerge`) then `Qhalf` ((α) the closing passes the four tail letters at `R'`, row-major; (γ) `Q`
passes the `P`-closing letters and `a•` at the `RR` level, the letters re-merged into `f'`; (δ) `compTensorRightId (M ⊗ 1) (U ⊗ (N ⊗ 1)) ((Q ⊗ 1) ⊗ 1)`
then `unitBlockMerge (Q ⊗ 1_{P'}) (N ⊗ 1_{S'})`; (β) `evalTailLower`).
(1) Letters. `k*FlatPair⁻¹ = ((k*Cells R').flatIso (pairWord dP N Q))⁻¹` is the pasting of the seven letter cells `k*Gen ℓ R'` in word order
(`BoxMoveGenericCellsFlat`, `CompCells.flatIso` by recursion on `.comp`/`.of`, `k*Gen_eval_hom`), so the left side's four flat cells are the 28 letter
cells row-major. Cells at different letters act on disjoint factors (`whisker_exchange`), so they equal: the twelve cells at `N`, `L•_P`, `C'_P ⊗ U_P`
column-major — lv's cells (2)–(4) — followed by the sixteen (α) cells at the tail letters, row-major, still at the strand `R'`. The common head
`coevExtract at M ; (2)–(4)` is cancelled; the word there is `W_c`.
(2) Positions. On the right, (α) acts on the closing and the tail letters, factors 7–14 of `W_c`, while lv's cells (5)–(10) act on factors 1–6:
`whisker_exchange` moves (α) to the front. On the left, (β) acts on the closing alone: it moves to the end past every cell of `omegaBotOpen`.
Both sides now read `(α) ; X ; (β)` from `W_c`, and `X` is to be compared from `W_d` (the seven letters at `S'`, the closing at `R`) to `B6` before (β).
(3) k13 and the slot (BOXES_WORDS §4, PLAN §7.2 (iii)). On the left, `splitPairRR⁻¹ ; k13 ; blockUnitMerge⁻¹ ; compTensorRightId ; w1-in-the-slot`:
the split `w1` of `G ⊗ 1_{S'}` is a 2-cell on the box, pulled back through `compTensorRightId` (`compTensorRightId_natural`), `blockUnitMerge⁻¹`
(`blockUnitMerge_natural_left`) and `k13` (`unitBlockMerge_natural_left`) to the factor `(G ⊗ 1_{S'}) ⊗ U_{S⊗R'}`, where against the merge
`splitPairRR⁻¹` it leaves the seven letters split at `(· ⊗ 1_{S'}) ⊗ U_{S⊗R'}` (`WordSplitAssoc`, `splitRight_refine_*`, `SplitGenericCellsFlat`:
`w1` is the word split at the strand `S'`, `splitPairRR` the same split lifted by `⊗ U`, the difference the `tensorRightComp` distribution). So the
left side is: `k13` at the composite = `unitBlockMerge_comp_left` at `F3' | T4'` (the front three letters merged at `S ⊗ R'` — lv's (5) — and the four
tail letters): `unitBlockMerge F3' (M ⊗ 1)` then `compTensorRightId (M ⊗ 1) F3' T4'`; `blockUnitMerge⁻¹` at `F3' ≫ T4'` = `blockUnitMerge⁻¹ F3'`
followed by `T4' ⊗ U_{S⊗R'}` passing `M ⊗ 1` backwards, letter by letter (`blockInterchange⁻¹ (ℓ ⊗ 1_{S'}) (M ⊗ 1)`, `blockInterchange_comp_hom`;
the `blockUnitMerge`/`compTensorRightId` bookkeeping of `TensoratorCellsNatural`); `compTensorRightId cR cS (F3' ≫ T4')` = `compTensorRightId cR cS
F3'` followed by the four tail letters entering the slot `(−) ⊗ C'_R` (`compTensorRightId cR (cS ≫ F3') ℓ`, iterated). The front part
`unitBlockMerge F3' ; blockUnitMerge⁻¹ F3'` is lv's (6) `blockInterchange F3' (M ⊗ 1)` by definition, and `compTensorRightId cR cS F3'` is lv's (7).
(4) The slot. Inside `(−) ⊗ C'_R` the left side applies `coevExtract` at `N` to `cS ≫ F3'` (lv's (8), whiskered by the tail letters), then `w9`–`w12`
at `Q` and the join and `tensorRightComp₃` on the tail letters. The tail letters entered the slot by `compTensorRightId` (step 3), and a 2-cell on
them passes `compTensorRightId` by `compTensorRightId_natural`: so `w9`–`w12`, the join and the merge leave the slot as cells on the factors
`(ℓ ⊗ 1_{S'}) ⊗ U_{R⊗R'}` — SB's slot sandwiches `tensorRightComp ; ⊗.map₂ (k*Gen Q S' ×ₘ 𝟙) ; tensorRightComp⁻¹` at the strand `R ⊗ R'`
(`tensorRight_slot_pasting`) — and the distribution of lv's (9) applies to `cS ≫ F3'` alone. The join `unitBlockMerge (Q ⊗ 1_{P'}) (N ⊗ 1_{S'})`
inside the slot becomes `⊗.map₂ (unitBlockMerge ×ₘ 𝟙 (𝟙 (R ⊗ R')))` on `((U ⊗ (N ⊗ 1)) ≫ ((Q ⊗ 1) ⊗ 1)) ⊗ U_{R⊗R'}`, which by
`blockUnitMerge_natural_left` passes `blockUnitMerge (U ⊗ (N ⊗ 1)) (M ⊗ 1)` (lv's last cell) to become (δ)'s `compTensorRightId (M ⊗ 1) (U ⊗ (N ⊗ 1))
((Q ⊗ 1) ⊗ 1) ; ⊗.map₂ (unitBlockMerge ×ₘ 𝟙 (M ⊗ 1))`.
(5) The passive block. After step 3 the left side has `M ⊗ 1` before the four tail letters only through the `blockInterchange⁻¹`s of `omegaBotOpenRest`
(at `f' ⊗ 1_{S'}` and `a•_{Bx,P,S'}`, the letters after `Q`'s passage and the merge), while lv's (10) moves it back past `a•_{PP',P,S'}` before `Q`'s
passage. The four `blockInterchange⁻¹ (ℓ ⊗ 1_{S'}) (M ⊗ 1)` of step 3 and the sandwiches of step 4 at the strand `R ⊗ R'` commute with
`blockInterchange⁻¹ … (M ⊗ 1)` by `blockInterchange_natural_left` (a 2-cell on the first argument passes the interchange), which turns the
strand-`R ⊗ R'` sandwiches into Qhalf's strand-`S ⊗ R'` sandwiches (γ) and `omegaBotOpenRest`'s two `blockInterchange⁻¹`s (`blockInterchange_comp_hom`
at `f' = a ≫ (U ⊗ E') ≫ R` and at the merged word) into lv's (10) at `a•_{PP'}` plus the inverses of step 3's letter interchanges, which cancel.
(6) Glue. Every remaining difference is the re-association of `≫` and of whiskers (`bicategory`), in `calc` steps of at most eight atoms. ∎ -/
theorem bottom_eq_cut_qhalf :
    ((splitBottom dR dS dP M N Q).symm ≪≫ kappaBot dR dS dP M N Q ≪≫ omegaBotOpen dR dS dP M N Q).hom =
      (nestedCoevLHS dR.coev dS.coev dP.coev dS.ev dP.ev M N (lowerTail dR Q)).hom ⊗≫ (Qhalf dR dS dP M N Q).hom := by
  rw [← Iso.trans_assoc, Iso.trans_hom, splitBottom_symm_kappaBot, head_flat_hom_extract, omegaBotOpen_hom_front, nestedCoevLHS_hom_split,
    Qhalf_hom, qhalfGen_hom_eq, qPassJoinGen_hom_eq]
  dsimp only [lowerTail]
  simp only [tailUnder, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 (splitWord dR dS dP M N Q) ⊗≫
      (coevExtract dR.coev dS.coev M).hom ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (triFive dR.dual dP ≫ (Q ⊗ₘ 𝟙 dR.dual)) ≫ braid R dR.dual ≫ dR.ev) ⊗≫
      (𝟙 (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv P ⊗ₘ 𝟙 dR.dual) ≫ ((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (assocInv (S ⊗ dS.dual) S dR.dual ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ ((k9FlatPair dR.dual dP N Q).inv ▷ (braid R dR.dual ≫ dR.ev))))))) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (assocInv (S ⊗ dS.dual) S dR.dual ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((k10FlatPair dS.ev dR.dual dP N Q).inv ▷ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))))) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (assocInv (S ⊗ dS.dual) S dR.dual ◁ ((k11FlatPair dS.dual S dR.dual dP N Q).inv ▷ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))))) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((k12FlatPair dS.dual S dR.dual dP N Q).inv ▷ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ⊗≫
      𝟙 (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ (((lunitInv P) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ (((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ (((assoc P dP.dual P) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ (((runit P) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((Q ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((splitPairRR dS.dual (S ⊗ dR.dual) dP N Q).inv ▷ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ⊗≫
      (k13Under dR dS dP M N Q).hom ⊗≫
      (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ◁ (evalTailLower dR dS).hom ⊗≫
      (openFront dR dS dP M N Q).hom ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ⊗≫
      𝟙 (lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ≫ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) := by
        bicategory
    _ = 𝟙 (splitWord dR dS dP M N Q) ⊗≫
      (coevExtract dR.coev dS.coev M).hom ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (triFive dR.dual dP ≫ (Q ⊗ₘ 𝟙 dR.dual)) ≫ braid R dR.dual ≫ dR.ev) ⊗≫
      (lunitInv (unitObj B)) ◁ (((dS.coev ⊗ₘ dR.coev)) ◁ (((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ◁ ((assocInv (S ⊗ dS.dual) S dR.dual) ◁ (((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)) ◁ ((((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ◁ (((k9Gen N dR.dual)).hom ▷ ((lunitInv P ⊗ₘ 𝟙 dR.dual) ≫ ((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))))))) ⊗≫
      (lunitInv (unitObj B)) ◁ (((dS.coev ⊗ₘ dR.coev)) ◁ (((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ◁ ((assocInv (S ⊗ dS.dual) S dR.dual) ◁ (((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)) ◁ (((k10Gen dS.ev N dR.dual)).hom ▷ ((runit P ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv P ⊗ₘ 𝟙 dR.dual) ≫ ((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))))))) ⊗≫
      (lunitInv (unitObj B)) ◁ (((dS.coev ⊗ₘ dR.coev)) ◁ (((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ◁ ((assocInv (S ⊗ dS.dual) S dR.dual) ◁ (((k11Gen dS.dual S N dR.dual)).hom ▷ (((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv P ⊗ₘ 𝟙 dR.dual) ≫ ((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))))) ⊗≫
      (lunitInv (unitObj B)) ◁ (((dS.coev ⊗ₘ dR.coev)) ◁ (((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ◁ (((k12Gen dS.dual S N dR.dual)).hom ▷ ((assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv P ⊗ₘ 𝟙 dR.dual) ≫ ((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))))) ⊗≫
      (lunitInv (unitObj B)) ◁ (((dS.coev ⊗ₘ dR.coev)) ◁ (((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ◁ ((((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ◁ ((assocInv (P ⊗ dS.dual) S dR.dual) ◁ (((assoc P dS.dual S ⊗ₘ 𝟙 dR.dual)) ◁ ((((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ◁ (((k9Gen (lunitInv P) dR.dual)).hom ▷ (((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))))))))) ⊗≫
      (lunitInv (unitObj B)) ◁ (((dS.coev ⊗ₘ dR.coev)) ◁ (((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ◁ ((((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ◁ ((assocInv (P ⊗ dS.dual) S dR.dual) ◁ (((assoc P dS.dual S ⊗ₘ 𝟙 dR.dual)) ◁ (((k10Gen dS.ev (lunitInv P) dR.dual)).hom ▷ ((runit (unitObj B ⊗ P) ⊗ₘ 𝟙 dR.dual) ≫ ((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))))))) ⊗≫
      (lunitInv (unitObj B)) ◁ (((dS.coev ⊗ₘ dR.coev)) ◁ (((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ◁ ((((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ◁ ((assocInv (P ⊗ dS.dual) S dR.dual) ◁ (((k11Gen dS.dual S (lunitInv P) dR.dual)).hom ▷ (((𝟙 (unitObj B ⊗ P) ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit (unitObj B ⊗ P) ⊗ₘ 𝟙 dR.dual) ≫ ((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))))))) ⊗≫
      (lunitInv (unitObj B)) ◁ (((dS.coev ⊗ₘ dR.coev)) ◁ (((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ◁ ((((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ◁ (((k12Gen dS.dual S (lunitInv P) dR.dual)).hom ▷ ((assoc (unitObj B ⊗ P) dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (unitObj B ⊗ P) ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit (unitObj B ⊗ P) ⊗ₘ 𝟙 dR.dual) ≫ ((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))))) ⊗≫
      (lunitInv (unitObj B)) ◁ (((dS.coev ⊗ₘ dR.coev)) ◁ (((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ◁ ((((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ◁ ((((lunitInv P ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ◁ ((assocInv ((unitObj B ⊗ P) ⊗ dS.dual) S dR.dual) ◁ (((assoc (unitObj B ⊗ P) dS.dual S ⊗ₘ 𝟙 dR.dual)) ◁ ((((𝟙 (unitObj B ⊗ P) ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ◁ (((k9Gen (dP.coev ⊗ₘ 𝟙 P) dR.dual)).hom ▷ ((assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))))))))) ⊗≫
      (lunitInv (unitObj B)) ◁ (((dS.coev ⊗ₘ dR.coev)) ◁ (((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ◁ ((((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ◁ ((((lunitInv P ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ◁ ((assocInv ((unitObj B ⊗ P) ⊗ dS.dual) S dR.dual) ◁ (((assoc (unitObj B ⊗ P) dS.dual S ⊗ₘ 𝟙 dR.dual)) ◁ (((k10Gen dS.ev (dP.coev ⊗ₘ 𝟙 P) dR.dual)).hom ▷ ((runit ((P ⊗ dP.dual) ⊗ P) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))))))))) ⊗≫
      (lunitInv (unitObj B)) ◁ (((dS.coev ⊗ₘ dR.coev)) ◁ (((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ◁ ((((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ◁ ((((lunitInv P ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ◁ ((assocInv ((unitObj B ⊗ P) ⊗ dS.dual) S dR.dual) ◁ (((k11Gen dS.dual S (dP.coev ⊗ₘ 𝟙 P) dR.dual)).hom ▷ (((𝟙 ((P ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit ((P ⊗ dP.dual) ⊗ P) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))))))) ⊗≫
      (lunitInv (unitObj B)) ◁ (((dS.coev ⊗ₘ dR.coev)) ◁ (((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ◁ ((((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ◁ ((((lunitInv P ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ◁ (((k12Gen dS.dual S (dP.coev ⊗ₘ 𝟙 P) dR.dual)).hom ▷ ((assoc ((P ⊗ dP.dual) ⊗ P) dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 ((P ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit ((P ⊗ dP.dual) ⊗ P) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))))))) ⊗≫
      ((cutFrontGen dR.coev dS.coev dP.coev M N).hom ▷ (assocInv (((P ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ≫ (assoc ((P ⊗ dP.dual) ⊗ P) dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 ((P ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit ((P ⊗ dP.dual) ⊗ P) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≫ (lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ (assocInv (P ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual))) ◁ (tailPassGen dS.ev dP.ev Q (braid R dR.dual ≫ dR.ev)).hom) ⊗≫
      (qPassJoinFront dR.coev dS.coev dP.coev dP.ev M N Q).hom ▷ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫
      (lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ≫ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ◁ (evalTailLower dR dS).hom ⊗≫
      𝟙 (lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ≫ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) := (bottom_cut_glue₁ dR dS dP M N Q).trans (bottom_cut_glue₂ dR dS dP M N Q)
    _ = _ := by
        bicategory

end Cattrace.ShadowDatum
