import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsQhalf
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsConv
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxQGen
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsTail
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsRenestJoin
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesCore

/-!
# Sorting the bottom opening: the Boxes identity (H-C), `W2a ≅ W3'`

DAG node `lem_three_block_openings_sort_bot_levels_boxes` (G2 hand rj; bc's PLAN.md §7.2 (iv) step 3, BOXES_WORDS.md §2, statement
template `STATEMENT_HC.lean`). After lv's cut (`nestedCoevLHS = coevPGen ≪≫ coevSGen ≪≫ boxNGen ≪≫ nestedCoevConv : W1 ≅ T_G1`) and hb's
restructuring (`bottom_eq_cut_qhalf`: the bottom route up to `B6` is `nestedCoevLHS` then `Qhalf : T_G1 ≅ B6`), the two routes of
`kappaBot_omegaBot_eq_levels` differ, between the level word `W2a` (`boxMoveN`'s target) and the word `W3'` before `omegaBotTail`, by:
BOTTOM `nestedCoevConv ≪≫ Qhalf ≪≫ renestGen (cP, cS, cR; Q ⊗ 1, N ⊗ 1, M ⊗ 1)` whiskered, CANONICAL `boxMoveQ ≪≫ evalCloseBotHead` under
`levelPrefix` (`evalCloseBotHead` = the first five cells of `evalCloseBot`: `slotCloseSplit`, `slotToCarried`, `boxPastClose`, `prefixRegroup`,
`evalTailLower`). `boxes_identity` says they agree. Words `B6Word` (`omegaBotOpen`'s target), `W3pWord` (bc's template, transcribed).
Namespace `Cattrace.ShadowDatum`, `[SymmetricMonoidalBicategoryWeak B]`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- B6: `omegaBotOpen`'s target (the bottom route's word before `omegaBotTail`, left-nested, `Q` joined); `Qhalf`'s target is this word
written out. -/
abbrev B6Word : unitObj B ⟶ unitObj B :=
  lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ≫ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)

/-- W3': the word before `omegaBotTail` on both sides, after the renesting (bottom) / after `prefixRegroup` and `evalTailLower` (canonical). -/
abbrev W3pWord : unitObj B ⟶ unitObj B :=
  lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫ assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)

/-- The first five cells of `evalCloseBot` (`slotCloseSplit`, `slotToCarried`, `boxPastClose`, `prefixRegroup`, `evalTailLower`), under nothing:
`closingWord ≅` the closing part of `W3'`. -/
def evalCloseBotHead :
    closingWord dR dS dP ≅
      assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) (whiskerRightIso (slotCloseSplit dR dS dP) (assocInv (R ⊗ dP.dual) P dR.dual ≫ (blockClose dP R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫
    whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) (whiskerRightIso (slotToCarried dR dS dP) ((blockClose dP R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫
    whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) (whiskerLeftIso (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual) (whiskerLeftIso (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) (whiskerLeftIso ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) (whiskerRightIso (boxPastClose dR dS dP) (braid R dR.dual ≫ dR.ev))))) ≪⊗≫
    whiskerRightIso (prefixRegroup dR dS dP) ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual)) (whiskerLeftIso (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) (whiskerLeftIso ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) (evalTailLower dR dS))) ≪⊗≫
    Iso.refl _


/-- `evalCloseBotHead` is the generic `convCanonGen` at the route's letters followed by `evalTailLower` under the six renested factors
(`slotCloseSplit_eq_gen`, `slotToCarried_eq_gen`, `boxPastClose_eq_gen`, `prefixRegroup_eq`; `boxPastClose` and `prefixRegroupNoF` act on
disjoint factors, one `whisker_exchange`). -/
theorem evalCloseBotHead_eq :
    evalCloseBotHead dR dS dP =
      convCanonGen dS.ev dP.ev (braid R dR.dual ≫ dR.ev) ≪⊗≫
        whiskerLeftIso (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual)) (whiskerLeftIso (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual))
          (whiskerLeftIso ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) (evalTailLower dR dS))) ≪⊗≫
        Iso.refl _ := by
  ext
  simp only [evalCloseBotHead, convCanonGen, convSlotGen, boxPastClose_eq_gen, slotCloseSplit_eq_gen, slotToCarried_eq_gen,
    prefixRegroup_eq, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.id_comp, Category.comp_id, Category.assoc]
  calc _ = 𝟙 _ ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ ((slotCloseSplitGen (Bx := R ⊗ dP.dual) (R' := dR.dual) dS.ev).hom ▷
          (assocInv (R ⊗ dP.dual) P dR.dual ≫ (blockClose dP R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ ((slotToCarriedGen (Bx := R ⊗ dP.dual) (R' := dR.dual) dS.ev).hom ▷
          ((blockClose dP R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫
        (((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫
            (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ◁
            ((boxPastCloseGen dS.ev dP.ev R dR.dual).hom ▷ (braid R dR.dual ≫ dR.ev)) ≫
          (prefixRegroupNoF (Bx := R ⊗ dP.dual) (P := P) (S := S) (S' := dS.dual) (R' := dR.dual)).hom ▷
            (((((blockCloseGen dP.ev R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
              ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual)) ≫ (braid R dR.dual ≫ dR.ev))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ ((k12Gen dS.dual S (blockCloseGen dP.ev R) dR.dual).hom ▷
          ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (evalTailLower dR dS).hom)) ⊗≫
        𝟙 _ := by
          bicategory
    _ = 𝟙 _ ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ ((slotCloseSplitGen (Bx := R ⊗ dP.dual) (R' := dR.dual) dS.ev).hom ▷
          (assocInv (R ⊗ dP.dual) P dR.dual ≫ (blockClose dP R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ ((slotToCarriedGen (Bx := R ⊗ dP.dual) (R' := dR.dual) dS.ev).hom ▷
          ((blockClose dP R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫
        ((prefixRegroupNoF (Bx := R ⊗ dP.dual) (P := P) (S := S) (S' := dS.dual) (R' := dR.dual)).hom ▷
            (((assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
              (runit ((R ⊗ dP.dual) ⊗ P) ⊗ₘ 𝟙 dR.dual) ≫ (blockCloseGen dP.ev R ⊗ₘ 𝟙 dR.dual)) ≫ (braid R dR.dual ≫ dR.ev)) ≫
          (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual) ◁
            ((boxPastCloseGen dS.ev dP.ev R dR.dual).hom ▷ (braid R dR.dual ≫ dR.ev))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ ((k12Gen dS.dual S (blockCloseGen dP.ev R) dR.dual).hom ▷
          ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (evalTailLower dR dS).hom)) ⊗≫
        𝟙 _ := by
          rw [whisker_exchange]
    _ = _ := by
          bicategory

/-- **H-C, the Boxes identity** (`W2a ≅ W3'`): `nestedCoevConv ≪≫ Qhalf ≪≫ renestGen (cP, cS, cR; Q ⊗ 1, N ⊗ 1, M ⊗ 1)` whiskered by the rest of
`B6` equals `boxMoveQ ≪≫ evalCloseBotHead` under `levelPrefix`. With lv's `nestedCoevLHS_eq` and hb's `bottom_eq_cut_qhalf` this is the
box level of `kappaBot_omegaBot_eq_levels` (the assembly, bc).

PROOF (BOXES_WORDS.md §2, region by region; every cell named is a landed generic cell, letters free except where said).
(1) The ends. `nestedCoevConv`'s part (iii) is `renestGen (cP, cS, cR; U_{PP'}, N ⊗ 1, M ⊗ 1)⁻¹` (the same three cells `lunitInvUnitSplit`,
`assocInvNat` at the coevaluations, `assocInvNat` at the boxes, inverted), and `Qhalf` ends with (δ) `= joinLeftNested (Q ⊗ 1_{P'}) (N ⊗ 1_{S'})
(M ⊗ 1_{R'})` by definition, followed by (β) `evalTailLower`, which acts on the closing and commutes with the renesting (disjoint factors,
`whisker_exchange`). So by `renestGen_join` the bottom side is `nestedCoevConv (i), (ii)` ; `renestGen (U_{PP'})⁻¹` ; `(α)(γ)` ; `renestGen (U_{PP'}) ▷ Q-letter` ;
`k6Gen (Q ⊗ 1_{P'}) By Bz` ; `unitBlockMerge (Q ⊗ 1_{P'}) ((N ⊗ 1) ⊗ (M ⊗ 1))` ; `evalTailLower`, and `(α)(γ)` act on factors after the box, so the
two `renestGen (U_{PP'})` cancel after `whisker_exchange`, leaving `(α)(γ)` under the right-nested prefix `L•_I ⊙ (U ⊗ L•_I) ⊙ (cP ⊗ (cS ⊗ cR)) ⊙
(U_{PP'} ⊗ ((N ⊗ 1) ⊗ (M ⊗ 1))) ⊙ a•_{PP',By,Bz}`. On the canonical side `boxMoveQ = boxQGen` (rfl) ends with the same `unitBlockMerge` then the
`P`-closing merge, and `evalCloseBotHead`'s cells act on the closing: the join moves to the end (`whisker_exchange`) and cancels against the
bottom side's (`cancel_mono`); `evalTailLower` is last on both sides and cancels likewise; `nestedCoevConv`'s (i) is `boxQGen`'s first cell (the
`P`-closing split, `tensorRightComp₃⁻¹`), cancelled in front (`cancel_epi`).
(2) The conversion is natural in the carried block. What remains of the bottom side is `Conv(ii) := slotCloseSplitGen, slotToCarriedGen,
prefixRegroupNoF` at `Bx := P ⊗ P'`, then the 16 cells (α) (the carried `S`-closing passes `a_P, U_P ⊗ E'_P, R_P, Q` at the strand `R'`), the
sandwiches (γ) (`Q ⊗ 1_{P'}` passes `R_P, U ⊗ E'_P, a_P` and `a•_{PP',P,S'}` at the `RR` level, `k9Gen Q S'`, `k10Gen eP Q S'`, `k11Gen P' P Q S'`,
`k12Gen P' P Q S'` in the slot `(−) ⊗ U_{Bz}`), the merge of the three `P`-closing letters into `f' = blockClose dP R`, and `k6Gen`; of the canonical
side: `k9Gen Q R'`, `k10Gen eP Q R'`, `k11Gen P' P Q R'`, `k12Gen P' P Q R'` (`Q` passes the `P`-closing letters and `a•_{PP',P,R'}` at `R'`),
`blockInterchange (Q ⊗ U_{P'}) (blockClose dS P ⊗ U)`, `blockInterchange (Q ⊗ U_{P'}) a•_{By,S,R'}` (`Q` passive past the slot's `S`-closing), the merge,
`Conv(ii)` at `Bx := R ⊗ P'`, `boxPastClose` (`k9Gen`, `k10Gen eS`, `k11Gen S' S` at `f'`), `k12Gen S' S f' R'`. Each cell of `Conv(ii)` is natural in `Bx`
along the 1-cell `u = Q ⊗ 1_{P'} : P ⊗ P' ⟶ R ⊗ P'`: `slotCloseSplitGen` (two `⊗.map₂ (U ×ₘ tensorRightComp⁻¹)` and two `tensorLeftComp⁻¹`) against
`blockInterchange u (−)` by `blockInterchange_natural_right` and `blockInterchange_comp_right`; `slotToCarriedGen`'s `k8Gen Bx ℓ R'` (`a•` at
`(U_{Bx}, ℓ, U)`) against `k12Gen P' X Q R'` (`a•` at `(u, U_X, U)`) and `k10Gen ℓ u R'` (`u` past `U ⊗ ℓ`): `a•`'s pseudonaturality at the composite
`(U, ℓ, U) ⊙ (u, U, U) = (u, ℓ, U) = (u, U, U) ⊙ (U, ℓ, U)` (`StrongTrans.naturality_iso_comp_hom`, the constraints = `unitBlockMerge`/`blockUnitMerge`
whose difference is the `blockInterchange` of `k10Gen`), as `assocInvNat_join`; the `pentagonInvPair Bx P S' S` sandwich by the modification
axiom of the pentagonator in its first slot (`pentagonInvPair_isModif` at `(u, U, U, U)`, et's `PentagonInvPairNatural`); the `k16Gen Bx P eS`
sandwich (`a` at `(U_{Bx}, U_P, eS)` with `tensorIdLeft`) against `a` at `(u, U, U)` by the same composite-naturality; `rightTwoUnitor Bx P` by
`rightTwoUnitor_naturality` at `(u, U_P)`; `prefixRegroupNoF`'s `pentShiftLeft Bx By S R'` by the pentagonator's modification axiom, its
`assocUnit` sandwich by `assocUnit_isModif`, its `k6Gen a•_{Bx,P,S'} S R'` against `k12Gen P' P Q S'` by `assocInvNat_comp_id_id` (`a•` at
`(u-letter ⊙ a•, U, U)`). Pasted (one `whisker_exchange` per pair of cells on disjoint factors) they say: `Conv(ii) (P ⊗ P') ▷ u-letter ; [u through
the carried word: k9Gen/k10Gen eS/k11Gen S' S/k12Gen S' S at u ⊗ U_P, the k12Gen P' P Q S' sandwich, k6Gen u By Bz] = [u through the slot word: k12Gen P' P Q R',
the two blockInterchanges] ; (u ⊗ U) ◁ Conv(ii) (R ⊗ P')`. With it the canonical side becomes `Conv(ii) (P ⊗ P')` first (it is disjoint from the
cells at the tail letters), and `Conv(ii) (P ⊗ P')` cancels against the bottom side's; the last two cells `k12Gen P' P Q S'` sandwich and `k6Gen` are
then common and cancel.
(3) The closing and the tail. Left: the carried closing at `X₀ = (P ⊗ P') ⊗ P` passes `a_P, U ⊗ E'_P, R_P, Q` (16 cells, (α)), then `Q` passes
`R_P, U ⊗ E'_P, a_P` at the `RR` level ((γ), the first three sandwiches), then the merge. Right: `Q` passes `R_P, U ⊗ E'_P, a_P` at `R'` (`k9Gen Q R'`,
`k10Gen eP Q R'`, `k11Gen P' P Q R'`), the merge, the closing passes `u ⊗ U_P` (four cells) then `f'` (`boxPastClose` and `k12Gen S' S f' R'`). Both are
the closing passing the 2-cell `θ : (a_P ⊙ (U ⊗ E'_P) ⊙ R_P) ⊙ Q ⟶ ((u ⊗ U_P) ⊙ f'` (`Q`'s passage through `blockClose dP P`, the composite of the inner
cells of `k9Gen Q`, `k10Gen eP Q`, `k11Gen P' P Q`): `k9Gen_natural`, `k10Gen_natural`, `k11Gen_natural`, `k12Gen_natural` (`KappaGenericCellsNatural`, the
cube) carry `θ` from the strand `R'` to the `RR` level `(− ⊗ U_{S'}) ⊗ U_{Bz}` through the four closing cells, and `k9Gen_comp`, `k10Gen_comp`,
`k11Gen_comp`, `k12Gen_comp` (`BoxMoveGenericCells`, `…Comp`) split the cells at the composites `blockClose dP P ⊙ Q` and `(u ⊗ U_P) ⊙ f'` into the
cells at the letters, `tensorRightComp` merging and splitting in between (`tensorRight_slot_pasting` for the slot lifts).
(4) Glue: every remaining difference is a re-association of `≫` and of whiskers (`bicategory`), in calc steps of at most eight atoms. -/
theorem boxes_identity :
    nestedCoevConv dR.coev dS.coev dP.coev dS.ev dP.ev M N (lowerTail dR Q) ≪≫ Qhalf dR dS dP M N Q ≪≫
        (Iso.refl (B6Word dR dS dP M N Q) ≪⊗≫
          whiskerRightIso (renestGen dP.coev dS.coev dR.coev (Q ⊗ₘ 𝟙 dP.dual) (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual))
            ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≪⊗≫ Iso.refl (W3pWord dR dS dP M N Q)) =
      boxMoveQ dR dS dP M N Q ≪≫
        (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))
          (whiskerLeftIso (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))
            (whiskerLeftIso ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) (evalCloseBotHead dR dS dP)))) ≪⊗≫
          Iso.refl (W3pWord dR dS dP M N Q)) := by
  rw [boxMoveQ_eq_gen, evalCloseBotHead_eq]
  have e1 : nestedCoevConv dR.coev dS.coev dP.coev dS.ev dP.ev M N (lowerTail dR Q) ≪≫ Qhalf dR dS dP M N Q ≪≫
        (Iso.refl (B6Word dR dS dP M N Q) ≪⊗≫
          whiskerRightIso (renestGen dP.coev dS.coev dR.coev (Q ⊗ₘ 𝟙 dP.dual) (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual))
            ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≪⊗≫ Iso.refl (W3pWord dR dS dP M N Q)) =
      (nestedCoevConv dR.coev dS.coev dP.coev dS.ev dP.ev M N ((Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≪≫ qhalfGen dR.coev dS.coev dP.coev dS.ev dP.ev M N Q (braid R dR.dual ≫ dR.ev) ≪≫
        (Iso.refl _ ≪⊗≫
          whiskerRightIso (renestGen dP.coev dS.coev dR.coev (Q ⊗ₘ 𝟙 dP.dual) (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual))
            ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((blockCloseGen dP.ev R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫
              carriedCloseGen dS.ev R dR.dual ≫ braid R dR.dual ≫ dR.ev) ≪⊗≫
          Iso.refl (w3ppGen dR.coev dS.coev dP.coev dS.ev dP.ev M N Q (braid R dR.dual ≫ dR.ev)))) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) (whiskerLeftIso (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) (whiskerLeftIso ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual)) (whiskerLeftIso (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) (whiskerLeftIso ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) (evalTailLower dR dS))))))) ≪⊗≫ Iso.refl (W3pWord dR dS dP M N Q) := by
    ext
    simp only [Qhalf, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Category.id_comp, Category.comp_id, Category.assoc]
    calc _ = 𝟙 _ ⊗≫ (nestedCoevConv dR.coev dS.coev dP.coev dS.ev dP.ev M N ((Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)).hom ⊗≫
          (qhalfGen dR.coev dS.coev dP.coev dS.ev dP.ev M N Q (braid R dR.dual ≫ dR.ev)).hom ⊗≫
          ((lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ≫ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ◁ (((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ◁ (evalTailLower dR dS).hom) ≫
            (renestGen dP.coev dS.coev dR.coev (Q ⊗ₘ 𝟙 dP.dual) (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom ▷
              (((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫ 𝟙 _ := by
            bicategory
      _ = 𝟙 _ ⊗≫ (nestedCoevConv dR.coev dS.coev dP.coev dS.ev dP.ev M N ((Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)).hom ⊗≫
          (qhalfGen dR.coev dS.coev dP.coev dS.ev dP.ev M N Q (braid R dR.dual ≫ dR.ev)).hom ⊗≫
          ((renestGen dP.coev dS.coev dR.coev (Q ⊗ₘ 𝟙 dP.dual) (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom ▷
              (((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≫
            (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫ assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual)) ◁ (((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ◁ (evalTailLower dR dS).hom)) ⊗≫ 𝟙 _ := by
            rw [whisker_exchange]
      _ = _ := by
            bicategory
  have e2 : boxQGen dR.coev dS.coev dP.coev dS.ev dP.ev M N Q (braid R dR.dual ≫ dR.ev) ≪≫
        (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))
          (whiskerLeftIso (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))
            (whiskerLeftIso ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))
              (convCanonGen dS.ev dP.ev (braid R dR.dual ≫ dR.ev) ≪⊗≫
                whiskerLeftIso (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual)) (whiskerLeftIso (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual))
                  (whiskerLeftIso ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) (evalTailLower dR dS))) ≪⊗≫
                Iso.refl (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫
                  ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))))) ≪⊗≫
          Iso.refl (W3pWord dR dS dP M N Q)) =
      (boxQGen dR.coev dS.coev dP.coev dS.ev dP.ev M N Q (braid R dR.dual ≫ dR.ev) ≪≫
        (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))
          (whiskerLeftIso (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))
            (whiskerLeftIso ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) (convCanonGen dS.ev dP.ev (braid R dR.dual ≫ dR.ev))))) ≪⊗≫
          Iso.refl (w3ppGen dR.coev dS.coev dP.coev dS.ev dP.ev M N Q (braid R dR.dual ≫ dR.ev)))) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) (whiskerLeftIso (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) (whiskerLeftIso ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual)) (whiskerLeftIso (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) (whiskerLeftIso ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) (evalTailLower dR dS))))))) ≪⊗≫ Iso.refl (W3pWord dR dS dP M N Q) := by
    ext
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Category.id_comp, Category.comp_id, Category.assoc]
    bicategory
  rw [e1, e2, boxesGen]

end Cattrace.ShadowDatum
