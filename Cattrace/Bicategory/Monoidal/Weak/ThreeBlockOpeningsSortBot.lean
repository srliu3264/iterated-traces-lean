import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.LowerLevels
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SplitGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCellsComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitBlockMergeComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.CompTensorRightIdNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.LowerCellsComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotSplit
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.StrongTransNaturalityComposite
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SplitBottom
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsAssembly

/-!
# The bottom route of the lower three-block opening, sorted to the canonical form

DAG node `lem_three_block_openings_sort_bot` (G2; design `lean/.sandbox/G2/residue_design/CANONICAL_FORMS.md` v3.3 §3, §2.1;
REVIEW_et.md finding 7 assigns the level-nesting half of (w5) to this lemma). Over `[SymmetricMonoidalBicategoryWeak B]`, at `j = 1`
(`(A₁, A₂, A₃) = (R, S, P)`, `(f₁, f₂, f₃) = (M, N, Q)`, `F = M ⊙ (T_S ⊙ N)`, `G = N ⊙ (T_P ⊙ Q)`): the right route of (O),
`Sh_R(a°_1) ; κ^{(b)}_1 ; ω^{bot}_1 = closedAssoc ≪≫ kappaBot ≪≫ omegaBot : Cl_1 ≅ Φ_3^{[1]}` (the landed cells `closedAssoc`, `k1`-`k20`
at `(M, G)`, `omegaBotOpen`, `omegaBotClose`, `omegaBotRebracketFront`, `omegaBotRebracketBack`), equals the canonical opening in the
bottom evaluation order, `canonicalOpenBot = splitIso ≪≫ coevLevel ≪≫ boxLevel ≪≫ evalLevelBot ≪≫ assemblyBot`
(`Weak.ThreeBlockCanonical.LowerLevels`, bc's second cut of `def_three_block_canonical_forms`). Source: Campbell–Ponto, proof of
Proposition 6.11, Figure 6.14 (`fig:shadow_isomorphism_assoc`, `iterated_traces.tex` l. 1111: "all regions commute by the naturality
of the monoidal symmetry map and the unit maps"); the regions are steps S1-S5 of `lem_shadow_three_block_openings_agree_lower_weak`
(right route), assigned to the levels of the canonical form by the design.

## State of this module (G4 hand SB, text protocol for G2, 2026-11-14; re-landed proofs-only by G2 hand bc)

`kappaBot_omegaBot_eq_levels` is PROVED from its three named parts, each with its own DAG node — `nestedCoevLHS_eq` (lv, G1,
`lem_three_block_openings_sort_bot_levels_coev`, `SortBotLevelsCoevEq`), `bottom_eq_cut_qhalf` (hb, `lem_three_block_openings_sort_bot_levels_bottom_cut`,
`SortBotLevelsBottomCut`), `boxes_identity` (rj, `lem_three_block_openings_sort_bot_levels_boxes`, `SortBotLevelsBoxes`) — and the landed glue
(`tail_hom`, `canonicalBot_hom`, the rfl bridges); `sorryAx` enters only through those three. Step S1, `splitBottom` and `closedAssoc_trans_splitBottom`, lives
in `ThreeBlockOpenings/SplitBottom` (moved verbatim, so that the levels parts import it without this module). The S2 bricks are PROVED in
`Weak/ThreeBlockCells/TensorSlotPasting`, `…/BlockInterchangeCompFirst`, `…/AssocInvSlotCompFirst`, `…/BoxMoveGenericCells`, `…/BoxMoveGenericCellsComp`,
`…/BoxMoveGenericCellsFlat` (all landed) and `Weak/ThreeBlockOpenings/LowerCellsComp`; the S1 splitting cell with a free strand is `SplitGenericCells.w1Gen` (bc).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)


set_option maxHeartbeats 3200000 in
/-- **S2-S6**: the sorted route after the splitting, `splitBottom⁻¹ ; κ^{(b)}_1 ; ω^{bot}_1 = coevLevel ; boxLevel ; evalLevelBot ;
assemblyBot` as isomorphisms `W1 ≅ Φ_3^{[1]}` — `closedAssoc_kappaBot_omegaBot_eq_canonicalOpenBot` (below) with S1 applied
(`closedAssoc = splitIso ≪≫ splitBottom.symm`, `closedAssoc_trans_splitBottom`) and `splitIso` cancelled against the first factor of
`canonicalOpenBot`. DAG node `lem_three_block_openings_sort_bot_levels` (G2; a stage-1 part of `lem_three_block_openings_sort_bot`, whose
steps S2-S6 it is). Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14 (`iterated_traces.tex` l. 1111); design
CANONICAL_FORMS.md v3.4 (md5 aab8048c) §3.
PROOF (in words; every cell genuine over the weak class, no cast). After `Iso.ext` both sides are 2-cells `W1 ⟶ Φ_3^{[1]}` glued by the
coherence of `⊙`. On the left, `splitBottom⁻¹` merges the fourteen factors of `W1` back into `(M ⊙ (T_S ⊙ G)) ⊗ 1` and `kappaBot`'s
`k1 dR dS M G` splits the first seven again (`k1 = w1Gen`, `SplitGenericCellsFlat.w1Gen_hom_eq`): the two cancel up to the inverse
`w1Gen` at `G` of `splitBottom` (`SortBotSplit`), so the left side reads `W1` with `G ⊗ 1` merged from its seven factors, followed by
the cells of `kappaBot` after k1 (k2-k20 at `(M, G)`) and all of `omegaBot`; the right side is the four level isomorphisms of bc's
`LowerLevels`. Then:
S2 (the composite box `G`). The cells of `kappaLower dR dS M G` at `G ⊗ₘ 𝟙 R'` are `k9 dR G`, `k10 dR dS G`, `k11 dR dS G`, `k12 dR dS G`
(`k2`-`k8` act on `M`, a factor). By `LowerCellsComp.k9_eq_k9Gen` … `k12_eq_k12Gen` they are the generic cells `k9Gen G R'`, `k10Gen dS.ev G R'`,
`k11Gen S' S G R'`, `k12Gen S' S G R'`, and by `BoxMoveGenericCells.k9Gen_comp`, `k10Gen_comp` and `BoxMoveGenericCellsComp.k11Gen_comp`,
`k12Gen_comp` each is,
at the composite `G = g₁ ⊙ g₂`, the pasting of the same cell at `g₁` and at `g₂` with `tensorRightComp` splitting the box in front and merging it
behind; iterated along the right-nested word `N ⊙ (L•_P ⊙ ((C'_P ⊗ U_P) ⊙ (a ⊙ ((U_P ⊗ E'_P) ⊙ (R_P ⊙ Q)))))` (six applications each) this writes k9-k12
at `G` as the factor cells at `N, L•_P, C'_P ⊗ U_P, a_{P,P',P}, U_P ⊗ E'_P, R_P, Q`, FIRST factor first (`R`, `E'_S`, `a`, `a•` move right past the
box), with the merges `tensorRightComp` between them, which cancel against the splittings of S1 and against the splitting of
`k13 = unitBlockMerge (G ⊗ 1') (M ⊗ 1)` at the composite box (`UnitBlockMergeComp.unitBlockMerge_comp_left`: the merge at the first factor
followed by `compTensorRightId`, the box split by `tensorRightComp`, iterated along `G ⊗ 1'`'s factors).

S3 (the inner opening). `omegaBotOpen` isolates `C'_S ⊙ (G ⊗ 1_S)` inside `(−) ⊗ C'_R` (`blockUnitMerge⁻¹`, `compTensorRightId`) and applies
`innerOpen dS dP N Q` there: `w1 dS dP N Q` (the same seven-fold splitting of `G ⊗ 1_S'` as S1's, now on the strand `S'`), `k2 dS N`, `k3 dS dP N`,
`lunitInvTensor S S'`, `k5 dS`, `k6 dS dP`, `unitBlockMerge dP.coev dS.coev`, `k8 dS dP N` (the P-pair's coevaluation to the front past `N`) and
`w9 dS Q`, `w10 dS dP Q`, `w11 dS dP Q`, `w12 dS dP Q`, `unitBlockMerge`, `tensorRightComp₃` (the box `Q` before `blockClose dP`), then distributes the
result (`tensorIdCompRight⁻¹`, `compTensorRightId⁻¹`, `tensorRightComp⁻¹`, `omegaBotOpenRest`). Lift every cell out of the slot `(−) ⊗ C'_R`
(`TensorSlotLift.tensorRight_map₂_whiskerLeft/Right_weak`; `CompTensorRightIdNatural.compTensorRightId_natural(_left)`,
`tensorIdCompRight_natural(_left)` and their `_inv` forms, the right-slot twins of MF's `CompTensorLeftIdNatural`) so that it acts on the
fourteen-factor word of S1;
the strand it acts under is `S'` where the canonical form's `coevLevel`/`boxLevel` act under `R'` (the whole S-block `(G ⊗ 1_S') ⊗ (M ⊗ 1_R)` sits behind
`k13`): commute the lifted cells backwards past `k14`-`k20` (the S-pair's evaluation, disjoint factors: `whisker_exchange`) and past `k13`, `k12`, …, `k9`
at the factors of `G` other than the one each cell moves (`whisker_exchange`), and through the factor cells they share a factor with by the naturality
of `R`, the interchange, `a`, `a•` in 2-cells (`runitNat`'s `naturality_naturality`, `blockInterchange_natural_left/right`, `assocNat`/`assocInvNat`'s
`naturality_naturality`), until each sits right after S1's splitting, under `R'`: this turns the P-pair's coevaluation moves of `innerOpen` into
`k2Gen R' f`, `k3Gen dP.coev f R'`, `k8Gen (P ⊗ P') f R'` at the factors (`KappaGenericCells`) and `Q`'s moves into `k9Gen Q R'`, …, exactly the
cells `coevLevel` and `boxLevel` are built from (CANONICAL_FORMS.md §2.1, CELL_ORDER.md §1a/§2b).

S4 (the order of the two coevaluation moves). After S3 the left side has the S-pair's coevaluation moves (`k2 dR M`, …, `k8 dR dS M`) BEFORE the
P-pair's; `coevLevel` has `C'_P` first then `C'_S`. The two groups act on disjoint factors except where `C'_P ⊗ U` passes `C'_S ⊗ U_S`, `L•_S`, `M` and
`C'_R`: there the cells are `k3Gen`-type interchanges, which commute with the S-moves by `blockInterchange_natural_*` and `whisker_exchange`; so the
two groups exchange (one `whisker_exchange` per pair of disjoint cells, one naturality per shared factor), giving `coevLevel` — up to the prefix cells.

S5 (the level nesting, the (w5) half of this lemma). The left side's prefix after S3 is `L•_I ⊙ (L•_I ⊗ U_I)`, its coevaluations `((C'_P ⊗ C'_S) ⊗ C'_R)`,
its boxes `(((Q ⊗ 1_P) ⊗ (N ⊗ 1_S)) ⊗ (M ⊗ 1_R))` (LEFT-nested, the target of `omegaBotOpen`), renested only at the end by `omegaBotRebracketFront`'s
`lunitInvUnitSplit`, `(assocInvNat dP.coev dS.coev dR.coev)⁻¹`, `(assocInvNat (Q ⊗ 1) (N ⊗ 1) (M ⊗ 1))⁻¹` together with the strand rebracketing. These
three cells act on the prefix, C- and box letters only, disjoint from everything between them and the box level (`omegaBotTail`'s evaluation moves,
`rebracketPre`, `braidNat`): move them back by `whisker_exchange` to the end of the box level, where `a•`-naturality at the three coevaluations
followed by `a•`-naturality at the three boxes, preceded by the left-nested creation of the prefix (`lunitInvUnitSplit`) and of `(C'_P ⊗ C'_S) ⊗ C'_R`
(`unitBlockMerge`, `blockUnitMerge` of `omegaBotOpenRest`), equal the right-nested creation `coevLevel`/`boxLevel` perform (`unitBlockMerge dP.coev
(dS.coev ⊗ dR.coev)`-type cells and the prefix `L•_I ⊙ (U_I ⊗ L•_I)` created by `k5`, `k6`, `lunitInvTensor` under `C'_P ⊗ (−)`): the coherence identity of
`a•`-naturality against the tensorator grouping — `assocInvNat` at `(C'_P, C'_S, C'_R)` is the composite of `unitBlockMerge`/`blockUnitMerge` cells in the
two bracketings (`TensoratorCellsNatural`, `blockUnitMerge_natural*`, the pseudofunctor axioms of `⊗` as in `AssocSlotComp`'s constraint lemmas), and
`lunitInvUnitSplit = whiskerLeftIso L•_I (lunitInvTensor I I) ≪⊗≫ lunitInvNatLunitInv ▷ a•` by definition (`ShadowThreeBlockRebracket`).

S6 (identification). What remains of the left side after S1-S5 is `splitIso`, `coevLevel`, `boxLevel`, then `k14`-`k20` at `(M, G)` decomposed (the
S-pair's closing word through `b_{R,R'}` and `E'_S` collected: `evalTailLower dR dS` of `LowerLevels` with the composite box's factors in front),
`omegaBotTail` (`strandShiftFirst R R' S S' V (blockClose dP R)`, `closeOpen dR dP`, `evalTail`) and the strand/suffix cells of (w5) (`rebracketPre`,
`braidNat` at the five-strand rebracketing, `rebracketPostA/B`, `lunitUnitMerge`): by definition these are `evalLevelBot` (bc's
`LowerLevels`: `evalCloseBot` under the four prefix factors, the bottom order — `slotCloseSplit` and `slotToCarried` (`k8Gen⁻¹` ×3, `pentagonInvPair`,
`k16Gen`, `rightTwoUnitor⁻¹`: the S-closing's slot cells read at the carried block, which is where the S2-decomposed factors of `k14`-`k20` that act
in the S-slot land after S3/S4), `boxPastClose` (`k9Gen`, `k10Gen`, `k11Gen` at `f = blockClose dP R`), `prefixRegroup` (`pentShiftLeft`, `k6Gen`,
`k12Gen`), `evalTailLower dR dS` (`blockClose dS` through `b` first), `omegaBotTail` (`blockClose dP` through the shift in its first slot,
`closeOpen dR dP`, `evalTail`), `botAssembly⁻¹`) followed by `assemblyBot = whisker (botAssembly ≪≫ cyclicShiftThreeFirstIso)` (`Strands`:
`cyclicShiftThreeFirstIso` is `rebracketPre`, `braidNat`, `rebracketPostA/B` at the strands; `botAssembly` is `closePhi`, `botTailShift`), where the
seam `botAssembly⁻¹ ≪≫ botAssembly` cancels (`Iso.symm_self_id`); the glue is the coherence of `⊙` (`bicategory`). ∎ -/
theorem kappaBot_omegaBot_eq_levels :
    (splitBottom dR dS dP M N Q).symm ≪≫ kappaBot dR dS dP M N Q ≪≫ omegaBot dR dS dP M N Q =
      coevLevel dR dS dP M N Q ≪≫ boxLevel dR dS dP M N Q ≪≫ evalLevelBot dR dS dP M N Q ≪≫ assemblyBot dR dS dP M N Q := by
  have hL : ((splitBottom dR dS dP M N Q).symm ≪≫ kappaBot dR dS dP M N Q ≪≫ omegaBot dR dS dP M N Q).hom =
      ((splitBottom dR dS dP M N Q).symm ≪≫ kappaBot dR dS dP M N Q ≪≫ omegaBotOpen dR dS dP M N Q).hom ≫
        (omegaBotClose dR dS dP M N Q ≪≫ omegaBotRebracketFront dR dS dP M N Q ≪≫ omegaBotRebracketBack dR dS dP M N Q).hom := by
    simp only [omegaBot, Iso.trans_hom, Category.assoc]
  have hb := congrArg Iso.hom (boxes_identity dR dS dP M N Q)
  apply Iso.ext
  rw [canonicalBot_hom, hL, bottom_eq_cut_qhalf, tail_hom, nestedCoevLHS_eq, ← coevMoveP_eq_gen, ← coevMoveS_eq_gen, ← boxMoveN_eq_gen]
  simp only [Iso.trans_hom, bicategoricalIsoComp, bicategoricalComp, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.id_comp, Category.comp_id, Category.assoc] at hb ⊢
  calc _ = (dR.coevMoveP dS dP M N Q).hom ≫ (dR.coevMoveS dS dP M N Q).hom ≫ (dR.boxMoveN dS dP M N Q).hom ≫
        ((nestedCoevConv dR.coev dS.coev dP.coev dS.ev dP.ev M N (lowerTail dR Q)).hom ≫ (Qhalf dR dS dP M N Q).hom ≫ (BicategoricalCoherence.iso : B6Word dR dS dP M N Q ≅ (lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ≫ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).hom ≫
          (renestGen dP.coev dS.coev dR.coev (Q ⊗ₘ 𝟙 dP.dual) (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom ▷ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≫
          (BicategoricalCoherence.iso : (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫ assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual)) ≫ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≅ W3pWord dR dS dP M N Q).hom) ≫
        (BicategoricalCoherence.iso : (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫ assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual)) ≫ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≅ W3pWord dR dS dP M N Q).inv ≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫ assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual)) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (omegaBotTail dR dS dP).hom) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))) ◁ ((cyclicShiftThreeFirstIso R dR.dual P dP.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = (dR.coevMoveP dS dP M N Q).hom ≫ (dR.coevMoveS dS dP M N Q).hom ≫ (dR.boxMoveN dS dP M N Q).hom ≫
        ((dR.boxMoveQ dS dP M N Q).hom ≫ lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ◁ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ◁ ((evalCloseBotHead dR dS dP).hom)))) ≫
          (BicategoricalCoherence.iso : _ ≅ W3pWord dR dS dP M N Q).hom) ≫
        (BicategoricalCoherence.iso : (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫ assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual)) ≫ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≅ W3pWord dR dS dP M N Q).inv ≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫ assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual)) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (omegaBotTail dR dS dP).hom) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))) ◁ ((cyclicShiftThreeFirstIso R dR.dual P dP.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫ 𝟙 _ := by
        rw [hb]
    _ = _ := by
        bicategory

/-- **The right route of (O), sorted** (DAG node `lem_three_block_openings_sort_bot`): `Sh_R(a°_1) ; κ^{(b)}_1 ; ω^{bot}_1 =
canonicalOpenBot` as isomorphisms `Cl_1 ≅ Φ_3^{[1]}`. Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14
(`iterated_traces.tex` l. 1111); CANONICAL_FORMS.md v3.3 §3 (ii), the node's steps S1-S5.

PROOF (in words; every cell genuine over the weak class, no cast). Both sides are composites of the invertible cells of
`ShadowRearrangement` (k1-k20), `ShadowThreeBlockOpeningCells` (w1, w9-w12, innerOpen, closeOpen, strandShiftFirst), `ShadowThreeBlockRebracket`
((w5)) and `ShadowThreeBlockOpening`, glued by the coherence of `⊙` (`≪⊗≫`); compare them after `Iso.ext` as 2-cells `closedForm ⟶ necklaceThree`,
moving each cell of the left side to its level of the canonical form by the sorting invariant of the design (§3): a cell commutes with a cell
on DISJOINT tensor factors by `whisker_exchange`, a MOVING cell (`L•`, `R`, `a`, `a•`, `b`, a tensorator) commutes with a 2-cell applied to a
factor of the 1-cell it transports by its naturality in 2-cells (`braidNat_natural`, `StrongTrans.naturality_naturality`/`iterNat_naturality`,
`tensorRightComp_natural_*`, `unitBlockMerge_natural*`, `blockInterchange_natural_*`, `compTensorLeftId_natural`, `tensorIdCompLeft_natural`),
and a cell at a COMPOSITE box is first decomposed into the cells at its factors (S2).

S1 (the splitting). `closedAssoc = Sh_R(α_ ≪≫ M ◁ α_)` followed by `eqToIso (shadowFunctor_lower_obj …)` and `k1 dR dS M G` (seven factors, the box
`G ⊗ₘ 𝟙 R'` composite) followed by the seven-fold splitting of `G ⊗ₘ 𝟙 R'` (six `tensorRightComp⁻¹`: `SplitGenericCells.w1Gen dR.dual dP N Q`;
`k1 dR dS M G = w1Gen dR.dual dS M G` by `k1_eq_w1Gen`) equals
`splitIso` (= `eqToIso`, `k1 dR dP F Q`, `w1 dR dS M N`): the two ways of splitting `((M ⊙ T_S ⊙ N) ⊙ (T_P ⊙ Q)) ⊗ 1` into fourteen factors differ only by
the associator `α_` of `⊙` on the box, which `Sh_R(a°)` carries (`shadowFunctor_lower_map`: `(tensorFun B).map₂ (α ×ₘ 𝟙)` whiskered), and
`tensorRightMerge_assoc` (`TensorInterchange`, `lem_tensor_unit_interchange_assoc`) is exactly the statement that merging three factors in either
order equals that associator cell; applied along the right-nested word (twelve times, `tensorRightMerge_assoc` iterated through `iterNat`-style
induction) it identifies the two splittings.
The steps S2-S6 are the docstring of `kappaBot_omegaBot_eq_levels` (above).
PROOF: S1 (`closedAssoc_trans_splitBottom`, so `closedAssoc = splitIso ≪≫ splitBottom.symm`), then `splitIso` cancels against the first
factor of `canonicalOpenBot = splitIso ≪≫ coevLevel ≪≫ boxLevel ≪≫ evalLevelBot ≪≫ assemblyBot` (bc's definition), and what remains is
`kappaBot_omegaBot_eq_levels`. -/
theorem closedAssoc_kappaBot_omegaBot_eq_canonicalOpenBot :
    closedAssoc dR dS dP M N Q ≪≫ kappaBot dR dS dP M N Q ≪≫ omegaBot dR dS dP M N Q =
      canonicalOpenBot dR dS dP M N Q := by
  have h : closedAssoc dR dS dP M N Q = splitIso dR dS dP M N Q ≪≫ (splitBottom dR dS dP M N Q).symm := by
    rw [← closedAssoc_trans_splitBottom dR dS dP M N Q, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  rw [h, Iso.trans_assoc, kappaBot_omegaBot_eq_levels]
  rfl

end Cattrace.ShadowDatum
