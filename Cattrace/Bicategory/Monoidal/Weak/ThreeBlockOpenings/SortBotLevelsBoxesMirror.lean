import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsQhalfMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsConvMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxQGenMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsTailMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsRenestJoinMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesCoreMirror

/-!
# Sorting the bottom opening, upper side: the Boxes identity (`boxes_identity_mirror`, H-C°)

DAG node `lem_three_block_openings_sort_bot_upper_levels_boxes` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5
aab8048c, §5), of rj's `SortBotLevelsBoxes` (455eab91; node `lem_three_block_openings_sort_bot_levels_boxes`, bc's BOXES_WORDS.md §2
and STATEMENT_HC.lean), generated token for token from the landed text by `gen/gen_boxes.py`: the words `B6WordMirror` (`omegaBotOpenMirror`'s target),
`W3pWordMirror` (the word before `omegaBotTailMirror`), the grouping `evalCloseBotHeadMirror` (the first five cells of `evalCloseBotMirror`:
`slotCloseSplitMirror`, `slotToCarriedMirror`, `boxPastCloseMirror`, `prefixRegroupMirror`, `evalTailUpper`), and the identity between the two routes
`W2a° ≅ W3'°`: BOTTOM `nestedCoevConvMirror ≪≫ QhalfMirror ≪≫ (renestGenMirror whiskered)` = CANONICAL `boxMoveQMirror ≪≫ evalCloseBotHeadMirror` under
`levelPrefixMirror`. PROVED: the proof is the mirror of rj's (`SortBotLevelsBoxesCoreMirror` and its chain).
its mirror twin then — not written here, the statement does not use it).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- Mirror of `B6Word` (`SortBotLevelsBoxes`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). B6°: `omegaBotOpenMirrorMirror`'s target (the bottom route's word before `omegaBotTailMirror`, left-nested, `Q` joined); `QhalfMirror`'s target is this word
written out. -/
abbrev B6WordMirror :
    unitObj B ⟶
      unitObj B :=
  (runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev)) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))

/-- Mirror of `W3pWord` (`SortBotLevelsBoxes`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). W3': the word before `omegaBotTailMirror` on both sides, after the renesting (bottom) / after `prefixRegroupMirror` and `evalTailUpper` (canonical). -/
abbrev W3pWordMirror :
    unitObj B ⟶
      unitObj B :=
  (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))

/-- Mirror of `evalCloseBotHead` (`SortBotLevelsBoxes`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The first five cells of `evalCloseBotMirror` (`slotCloseSplitMirror`, `slotToCarriedMirror`, `boxPastCloseMirror`, `prefixRegroupMirror`, `evalTailUpper`), under nothing:
`closingWordMirror ≅` the closing part of `W3'`. -/
def evalCloseBotHeadMirror :
    closingWordMirror dR dS dP ≅
      assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) (whiskerRightIso (slotCloseSplitMirror dR dS dP) (assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫
    whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) (whiskerRightIso (slotToCarriedMirror dR dS dP) ((𝟙 dR.dual ⊗ₘ blockCloseMirror dP R) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫
    whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) (whiskerLeftIso (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R)) (whiskerLeftIso (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) (whiskerLeftIso (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) (whiskerRightIso (boxPastCloseMirror dR dS dP) (braid dR.dual R ≫ dR.ev))))) ≪⊗≫
    whiskerRightIso (prefixRegroupMirror dR dS dP) ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev) ≪⊗≫
    whiskerLeftIso (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R)) (whiskerLeftIso (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) (whiskerLeftIso (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) (evalTailUpper dR dS))) ≪⊗≫
    Iso.refl _

/-- Mirror of `evalCloseBotHead_eq` (`SortBotLevelsBoxes`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `evalCloseBotHeadMirror` is the generic `convCanonGenMirror` at the route's letters followed by `evalTailUpper` under the six renested factors
(`slotCloseSplit_eq_gen`, `slotToCarried_eq_gen`, `boxPastCloseMirror_eq_gen`, `prefixRegroupMirror_eq`; `boxPastCloseMirror` and `prefixRegroupNoFMirror` act on
disjoint factors, one `whisker_exchange`). -/
theorem evalCloseBotHeadMirror_eq :
    evalCloseBotHeadMirror dR dS dP =
      convCanonGenMirror dS.ev dP.ev (braid dR.dual R ≫ dR.ev) ≪⊗≫
      whiskerLeftIso (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R)) (whiskerLeftIso (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) (whiskerLeftIso (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) (evalTailUpper dR dS))) ≪⊗≫
      Iso.refl _ := by
  ext
  simp only [evalCloseBotHeadMirror, convCanonGenMirror, convSlotGenMirror, boxPastCloseMirror_eq_gen, prefixRegroupMirror_eq, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp, Category.comp_id, Category.assoc]
  calc _ = 𝟙 _ ⊗≫
        (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ ((slotCloseSplitGenMirror (Bx := dP.dual ⊗ R) (R' := dR.dual) dS.ev).hom ▷ (assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R) ≫ braid dR.dual R ≫ dR.ev)) ⊗≫
        (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ ((slotToCarriedGenMirror (Bx := dP.dual ⊗ R) (R' := dR.dual) dS.ev).hom ▷ ((𝟙 dR.dual ⊗ₘ blockCloseMirror dP R) ≫ braid dR.dual R ≫ dR.ev)) ⊗≫
        (((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)))) ◁ ((boxPastCloseGenMirror dS.ev dP.ev R dR.dual).hom ▷ (braid dR.dual R ≫ dR.ev)) ≫ (prefixRegroupNoFMirror (Bx := dP.dual ⊗ R) (P := P) (S := S) (S' := dS.dual) (R' := dR.dual)).hom ▷ (((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirrorGen dP.ev R))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R)) ≫ (braid dR.dual R ≫ dR.ev))) ⊗≫
        assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ◁ ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁ ((k12MirrorGen dR.dual S dS.dual (blockCloseMirrorGen dP.ev R)).hom ▷ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))) ⊗≫
        assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ◁ ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁ ((𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ◁ (evalTailUpper dR dS).hom)) ⊗≫
        𝟙 _ := by
          bicategory
    _ = 𝟙 _ ⊗≫
          (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ ((slotCloseSplitGenMirror (Bx := dP.dual ⊗ R) (R' := dR.dual) dS.ev).hom ▷ (assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R) ≫ braid dR.dual R ≫ dR.ev)) ⊗≫
          (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ ((slotToCarriedGenMirror (Bx := dP.dual ⊗ R) (R' := dR.dual) dS.ev).hom ▷ ((𝟙 dR.dual ⊗ₘ blockCloseMirror dP R) ≫ braid dR.dual R ≫ dR.ev)) ⊗≫
          ((prefixRegroupNoFMirror (Bx := dP.dual ⊗ R) (P := P) (S := S) (S' := dS.dual) (R' := dR.dual)).hom ▷ (((𝟙 dR.dual ⊗ₘ assocInv S dS.dual (P ⊗ (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 (P ⊗ (dP.dual ⊗ R)))) ≫ (𝟙 dR.dual ⊗ₘ lunit (P ⊗ (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirrorGen dP.ev R)) ≫ (braid dR.dual R ≫ dR.ev)) ≫ (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ assoc dR.dual S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R)))) ◁ ((boxPastCloseGenMirror dS.ev dP.ev R dR.dual).hom ▷ (braid dR.dual R ≫ dR.ev))) ⊗≫
          assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ◁ ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁ ((k12MirrorGen dR.dual S dS.dual (blockCloseMirrorGen dP.ev R)).hom ▷ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))) ⊗≫
          assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ◁ ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁ ((𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ◁ (evalTailUpper dR dS).hom)) ⊗≫
          𝟙 _ := by
          rw [whisker_exchange]
    _ = _ := by
          bicategory

/-- Mirror of `boxes_identity` (`SortBotLevelsBoxes`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **H-C, the Boxes identity** (`W2a° ≅ W3'`): `nestedCoevConvMirror ≪≫ QhalfMirror ≪≫ renestGenMirror (cP, cS, cR; Q ⊗ 1, 1 ⊗ N, 1 ⊗ M)` whiskered by the rest of
`B6°` equals `boxMoveQMirror ≪≫ evalCloseBotHeadMirror` under `levelPrefixMirror`. With lv's `nestedCoevLHSMirror_eq` and hb's `bottom_eq_cut_qhalf_mirror` this is the
box level of `kappaBot_omegaBot_eq_levels` (the assembly, bc).

PROOF (BOXES_WORDS.md §2, region by region; every cell named is a landed generic cell, letters free except where said).
(1) The ends. `nestedCoevConvMirror`'s part (iii) is `renestGenMirror (cP, cS, cR; U_{PP'}, 1 ⊗ N, 1 ⊗ M)⁻¹` (the same three cells `runitInvUnitSplit`,
`assocNat` at the coevaluations, `assocNat` at the boxes, inverted), and `QhalfMirror` ends with (δ) `= joinLeftNestedMirror (Q ⊗ 1_{P'}) (1 ⊗ N_{S'})
(1 ⊗ M_{R'})` by definition, followed by (β) `evalTailUpper`, which acts on the closing and commutes with the renesting (disjoint factors,
`whisker_exchange`). So by `renestGenMirror_join` the bottom side is `nestedCoevConvMirror (i), (ii)` ; `renestGenMirror (U_{PP'})⁻¹` ; `(α)(γ)` ; `renestGenMirror (U_{PP'}) ▷ Q-letter` ;
`k16Gen (Q ⊗ 1_{P'}) By Bz` ; `unitBlockMerge (Q ⊗ 1_{P'}) ((1 ⊗ N) ⊗ (1 ⊗ M))` ; `evalTailUpper`, and `(α)(γ)` act on factors after the box, so the
two `renestGenMirror (U_{PP'})` cancel after `whisker_exchange`, leaving `(α)(γ)` under the right-nested prefix `R•_I ⊙ (U ⊗ R•_I) ⊙ (cP ⊗ (cS ⊗ cR)) ⊙
(U_{PP'} ⊗ ((1 ⊗ N) ⊗ (1 ⊗ M))) ⊙ a_{PP',By,Bz}`. On the canonical side `boxMoveQMirror = boxQGenMirror` (rfl) ends with the same `unitBlockMerge` then the
`P`-closing merge, and `evalCloseBotHeadMirror`'s cells act on the closing: the join moves to the end (`whisker_exchange`) and cancels against the
bottom side's (`cancel_mono`); `evalTailUpper` is last on both sides and cancels likewise; `nestedCoevConvMirror`'s (i) is `boxQGenMirror`'s first cell (the
`P`-closing split, `tensorLeftComp₃⁻¹`), cancelled in front (`cancel_epi`).
(2) The conversion is natural in the carried block. What remains of the bottom side is `Conv(ii) := slotCloseSplitGenMirror, slotToCarriedGenMirror,
prefixRegroupNoFMirror` at `Bx := P ⊗ P'`, then the 16 cells (α) (the carried `S`-closing passes `a•_P, E'_P ⊗ U_P, L_P, Q` at the strand `R'`), the
sandwiches (γ) (`Q ⊗ 1_{P'}` passes `L_P, U ⊗ E'_P, a•_P` and `a_{PP',P,S'}` at the `RR` level, `k9MirrorGen Q S'`, `k10MirrorGen eP Q S'`, `k11MirrorGen P' P Q S'`,
`k12MirrorGen P' P Q S'` in the slot `(−) ⊗ U_{Bz}`), the merge of the three `P`-closing letters into `f' = blockCloseMirror dP R`, and `k16Gen`; of the canonical
side: `k9MirrorGen Q R'`, `k10MirrorGen eP Q R'`, `k11MirrorGen P' P Q R'`, `k12MirrorGen P' P Q R'` (`Q` passes the `P`-closing letters and `a_{PP',P,R'}` at `R'`),
`blockInterchange (Q ⊗ U_{P'}) (blockCloseMirror dS P ⊗ U)`, `blockInterchange (Q ⊗ U_{P'}) a_{By,S,R'}` (`Q` passive past the slot's `S`-closing), the merge,
`Conv(ii)` at `Bx := R ⊗ P'`, `boxPastCloseMirror` (`k9MirrorGen`, `k10MirrorGen eS`, `k11MirrorGen S' S` at `f'`), `k12MirrorGen S' S f' R'`. Each cell of `Conv(ii)` is natural in `Bx`
along the 1-cell `u = Q ⊗ 1_{P'} : P ⊗ P' ⟶ R ⊗ P'`: `slotCloseSplitGenMirror` (two `⊗.map₂ (U ×ₘ tensorLeftComp⁻¹)` and two `tensorLeftComp⁻¹`) against
`blockInterchange u (−)` by `blockInterchange_natural_right` and `blockInterchange_comp_right`; `slotToCarriedGenMirror`'s `k8MirrorGen Bx ℓ R'` (`a` at
`(U_{Bx}, ℓ, U)`) against `k12MirrorGen P' X Q R'` (`a` at `(u, U_X, U)`) and `k10MirrorGen ℓ u R'` (`u` past `U ⊗ ℓ`): `a`'s pseudonaturality at the composite
`(U, ℓ, U) ⊙ (u, U, U) = (u, ℓ, U) = (u, U, U) ⊙ (U, ℓ, U)` (`StrongTrans.naturality_iso_comp_hom`, the constraints = `unitBlockMerge`/`blockUnitMerge`
whose difference is the `blockInterchange` of `k10MirrorGen`), as `assocInvNat_join`; the `pentagonInvPairMirror Bx P S' S` sandwich by the modification
axiom of the pentagonator in its first slot (`pentagonInvPair_isModif` at `(u, U, U, U)`, et's `PentagonInvPairNatural`); the `k16Gen Bx P eS`
sandwich (`a` at `(U_{Bx}, U_P, eS)` with `tensorIdRight`) against `a` at `(u, U, U)` by the same composite-naturality; `leftTwoUnitorAssocInv Bx P` by
`rightTwoUnitor_naturality` at `(u, U_P)`; `prefixRegroupNoFMirror`'s `pentShiftRight Bx By S R'` by the pentagonator's modification axiom, its
`assocCounit` sandwich by `assocUnit_isModif`, its `k16Gen a_{Bx,P,S'} S R'` against `k12MirrorGen P' P Q S'` by `assocInvNat_comp_id_id` (`a` at
`(u-letter ⊙ a, U, U)`). Pasted (one `whisker_exchange` per pair of cells on disjoint factors) they say: `Conv(ii) (P ⊗ P') ▷ u-letter ; [u through
the carried word: k9MirrorGen/k10MirrorGen eS/k11MirrorGen S' S/k12MirrorGen S' S at u ⊗ U_P, the k12MirrorGen P' P Q S' sandwich, k16Gen u By Bz] = [u through the slot word: k12MirrorGen P' P Q R',
the two blockInterchanges] ; (u ⊗ U) ◁ Conv(ii) (R ⊗ P')`. With it the canonical side becomes `Conv(ii) (P ⊗ P')` first (it is disjoint from the
cells at the tail letters), and `Conv(ii) (P ⊗ P')` cancels against the bottom side's; the last two cells `k12MirrorGen P' P Q S'` sandwich and `k16Gen` are
then common and cancel.
(3) The closing and the tail. Left: the carried closing at `X₀ = (P ⊗ P') ⊗ P` passes `a•_P, U ⊗ E'_P, L_P, Q` (16 cells, (α)), then `Q` passes
`L_P, U ⊗ E'_P, a•_P` at the `RR` level ((γ), the first three sandwiches), then the merge. Right: `Q` passes `L_P, U ⊗ E'_P, a•_P` at `R'` (`k9MirrorGen Q R'`,
`k10MirrorGen eP Q R'`, `k11MirrorGen P' P Q R'`), the merge, the closing passes `u ⊗ U_P` (four cells) then `f'` (`boxPastCloseMirror` and `k12MirrorGen S' S f' R'`). Both are
the closing passing the 2-cell `θ : (a•_P ⊙ (U ⊗ E'_P) ⊙ L_P) ⊙ Q ⟶ ((u ⊗ U_P) ⊙ f'` (`Q`'s passage through `blockCloseMirror dP P`, the composite of the inner
cells of `k9MirrorGen Q`, `k10MirrorGen eP Q`, `k11MirrorGen P' P Q`): `k9MirrorGen_natural`, `k10MirrorGen_natural`, `k11MirrorGen_natural`, `k12MirrorGen_natural` (`KappaGenericCellsNatural`, the
cube) carry `θ` from the strand `R'` to the `RR` level `(− ⊗ U_{S'}) ⊗ U_{Bz}` through the four closing cells, and `k9MirrorGen_comp`, `k10MirrorGen_comp`,
`k11MirrorGen_comp`, `k12MirrorGen_comp` (`BoxMoveGenericCells`, `…Comp`) split the cells at the composites `blockCloseMirror dP P ⊙ Q` and `(u ⊗ U_P) ⊙ f'` into the
cells at the letters, `tensorLeftComp` merging and splitting in between (`tensorRight_slot_pasting` for the slot lifts).
(4) Glue: every remaining difference is a re-association of `≫` and of whiskers (`bicategory`), in calc steps of at most eight atoms. -/
theorem boxes_identity_mirror :
    nestedCoevConvMirror dR.coev dS.coev dP.coev dS.ev dP.ev M N (upperTail dR Q) ≪≫ QhalfMirror dR dS dP M N Q ≪≫ (Iso.refl (B6WordMirror dR dS dP M N Q) ≪⊗≫ whiskerRightIso (renestGenMirror dP.coev dS.coev dR.coev (𝟙 dP.dual ⊗ₘ Q) (𝟙 dS.dual ⊗ₘ N) (𝟙 dR.dual ⊗ₘ M)) ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≪⊗≫ Iso.refl (W3pWordMirror dR dS dP M N Q)) =
      boxMoveQMirror dR dS dP M N Q ≪≫ (whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) (evalCloseBotHeadMirror dR dS dP)))) ≪⊗≫ Iso.refl (W3pWordMirror dR dS dP M N Q)) := by
  rw [boxMoveQMirror_eq_gen, evalCloseBotHeadMirror_eq]
  have e1 : nestedCoevConvMirror dR.coev dS.coev dP.coev dS.ev dP.ev M N (upperTail dR Q) ≪≫ QhalfMirror dR dS dP M N Q ≪≫ (Iso.refl (B6WordMirror dR dS dP M N Q) ≪⊗≫ whiskerRightIso (renestGenMirror dP.coev dS.coev dR.coev (𝟙 dP.dual ⊗ₘ Q) (𝟙 dS.dual ⊗ₘ N) (𝟙 dR.dual ⊗ₘ M)) ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≪⊗≫ Iso.refl (W3pWordMirror dR dS dP M N Q)) = (nestedCoevConvMirror dR.coev dS.coev dP.coev dS.ev dP.ev M N ((𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev) ≪≫ qhalfGenMirror dR.coev dS.coev dP.coev dS.ev dP.ev M N Q (braid dR.dual R ≫ dR.ev) ≪≫ (Iso.refl _ ≪⊗≫ whiskerRightIso (renestGenMirror dP.coev dS.coev dR.coev (𝟙 dP.dual ⊗ₘ Q) (𝟙 dS.dual ⊗ₘ N) (𝟙 dR.dual ⊗ₘ M)) ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirrorGen dP.ev R)) ≫ carriedCloseGenMirror dS.ev R dR.dual ≫ braid dR.dual R ≫ dR.ev) ≪⊗≫ Iso.refl (w3ppGenMirror dR.coev dS.coev dP.coev dS.ev dP.ev M N Q (braid dR.dual R ≫ dR.ev)))) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) (whiskerLeftIso (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R)) (whiskerLeftIso (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) (whiskerLeftIso (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) (evalTailUpper dR dS))))))) ≪⊗≫ Iso.refl (W3pWordMirror dR dS dP M N Q) := by
    ext
    simp only [QhalfMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp, Category.comp_id, Category.assoc]
    calc _ = 𝟙 _ ⊗≫
          (nestedCoevConvMirror dR.coev dS.coev dP.coev dS.ev dP.ev M N ((𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)).hom ⊗≫
          (qhalfGenMirror dR.coev dS.coev dP.coev dS.ev dP.ev M N Q (braid dR.dual R ≫ dR.ev)).hom ⊗≫
          ((runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev)) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)))) ◁ (((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) ◁ (evalTailUpper dR dS).hom) ≫ (renestGenMirror dP.coev dS.coev dR.coev (𝟙 dP.dual ⊗ₘ Q) (𝟙 dS.dual ⊗ₘ N) (𝟙 dR.dual ⊗ₘ M)).hom ▷ (((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ⊗≫
          𝟙 _ := by
            bicategory
      _ = 𝟙 _ ⊗≫
            (nestedCoevConvMirror dR.coev dS.coev dP.coev dS.ev dP.ev M N ((𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)).hom ⊗≫
            (qhalfGenMirror dR.coev dS.coev dP.coev dS.ev dP.ev M N Q (braid dR.dual R ≫ dR.ev)).hom ⊗≫
            ((renestGenMirror dP.coev dS.coev dR.coev (𝟙 dP.dual ⊗ₘ Q) (𝟙 dS.dual ⊗ₘ N) (𝟙 dR.dual ⊗ₘ M)).hom ▷ (((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) ≫ assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev) ≫ (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R)) ◁ (((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) ◁ (evalTailUpper dR dS).hom)) ⊗≫
            𝟙 _ := by
            rw [whisker_exchange]
      _ = _ := by
            bicategory
  have e2 : boxQGenMirror dR.coev dS.coev dP.coev dS.ev dP.ev M N Q (braid dR.dual R ≫ dR.ev) ≪≫ (whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) (convCanonGenMirror dS.ev dP.ev (braid dR.dual R ≫ dR.ev) ≪⊗≫ whiskerLeftIso (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R)) (whiskerLeftIso (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) (whiskerLeftIso (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) (evalTailUpper dR dS))) ≪⊗≫ Iso.refl (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)))))) ≪⊗≫ Iso.refl (W3pWordMirror dR dS dP M N Q)) = (boxQGenMirror dR.coev dS.coev dP.coev dS.ev dP.ev M N Q (braid dR.dual R ≫ dR.ev) ≪≫ (whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) (convCanonGenMirror dS.ev dP.ev (braid dR.dual R ≫ dR.ev))))) ≪⊗≫ Iso.refl (w3ppGenMirror dR.coev dS.coev dP.coev dS.ev dP.ev M N Q (braid dR.dual R ≫ dR.ev)))) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) (whiskerLeftIso (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R)) (whiskerLeftIso (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) (whiskerLeftIso (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) (evalTailUpper dR dS))))))) ≪⊗≫ Iso.refl (W3pWordMirror dR dS dP M N Q) := by
    ext
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, Category.comp_id, Category.assoc]
    bicategory
  rw [e1, e2, boxesGenMirror]

end Cattrace.ShadowDatum
