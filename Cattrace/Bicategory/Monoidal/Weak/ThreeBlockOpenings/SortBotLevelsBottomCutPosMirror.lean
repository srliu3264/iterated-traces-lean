import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBottomCutFlatMirror

/-!
# MIRROR — `bottom_eq_cut_qhalf_mirror`, part B (positions): the fronts without their suffixes, and the core identity

DAG node `lem_three_block_openings_sort_bot_upper_levels_bottom_cut` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of hb's
`SortBotLevelsBottomCutPos` (a2a54dd2), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror).
The Lean text is authoritative; the paragraph below is hb's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). PREPARED 2026-11-14 for the batch after G1's green.

DAG node `lem_three_block_openings_sort_bot_levels_bottom_cut` (G2 hand hb; the docstring's step (2)). Three groups of cells act on the factors
before the carried closing and are here written without their suffix, so that the exchanges with the cells on the closing and the tail letters are single
`whisker_exchange`s:
* `cutFrontGen cR cS cP M N`: lv's cells (5)–(10) of `nestedCoevLHSMirror` — the merge of the front three letters, the interchange with `1 ⊗ M`, the slot entry,
  `coevExtractMirror` at `N`, the distribution, the interchange back and the join — as an iso of the prefix (`nestedCoevLHS_hom_split`);
* `openFront dR dS dP M N Q`: `omegaBotOpenMirrorMirror`'s cells as an iso of the three factors before the closing (`omegaBotOpenMirror_hom_front`);
* `qPassJoinFront cR cS cP eP M N Q`: `QhalfMirror`'s (γ)(δ) as an iso of the factors before the closing (`qPassJoinGen_hom_eq`); `Qhalf_hom`.
`boxCore` is the identity that remains once the letters (part A), (α) and (β) are in place: the bottom route's merge of the seven letters, `k13` and
`openFront` equal lv's `cutFrontGen` followed by `qPassJoinFront` — BOXES_WORDS §4, steps (3)–(5) of the proof.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Fronts

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]
variable {R R' S S' P P' V : B} (cR : unitObj B ⟶ R' ⊗ R) (cS : unitObj B ⟶ S' ⊗ S) (cP : unitObj B ⟶ P' ⊗ P) (eS : S ⊗ S' ⟶ unitObj B)
  (eP : P ⊗ P' ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R) (tail : R' ⊗ P ⟶ V) (tail' : R' ⊗ R ⟶ V)

/-- Mirror of `cutFrontGen` (`SortBotLevelsBottomCutPos`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). lv's cells (5)–(10) of `nestedCoevLHSMirror` on the prefix alone: `R•_I ⊙ (C'_S ⊗ C'_R) ⊙ ((1 ⊗ M) ⊗ U) ⊙ F3' ≅ R•_I ⊙ (R•_I ⊗ U) ⊙ ((C'_P ⊗ C'_S) ⊗ C'_R) ⊙
((U ⊗ (1 ⊗ N)) ⊗ (1 ⊗ M)) ⊙ (a_{PP',P,S'} ⊗ U)`. -/
def cutFrontGenMirror :
    runitInv (unitObj B) ≫ (cR ⊗ₘ cS) ≫ ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ runitInv P)) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ cP))) ≅
      runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (cR ⊗ₘ (cS ⊗ₘ cP)) ≫ ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) (tensorLeftComp (R' ⊗ S) (𝟙 S' ⊗ₘ runitInv P) (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ cP)))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (tensorLeftComp (R' ⊗ S) (𝟙 S' ⊗ₘ N) ((𝟙 S' ⊗ₘ runitInv P) ≫ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ cP)))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (blockInterchange (𝟙 R' ⊗ₘ M) ((𝟙 S' ⊗ₘ N) ≫ (𝟙 S' ⊗ₘ runitInv P) ≫ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ cP)))).symm) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (compTensorLeftId cR cS ((𝟙 S' ⊗ₘ N) ≫ (𝟙 S' ⊗ₘ runitInv P) ≫ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ cP)))) ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ (P ⊗ (P' ⊗ P))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl cR) (coevExtractMirror cS cP N))) ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ (P ⊗ (P' ⊗ P))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (tensorIdCompLeft cR (runitInv (unitObj B)) ((cS ⊗ₘ cP) ≫ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc S' P (P' ⊗ P))).symm ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ (P ⊗ (P' ⊗ P))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerRightIso (compTensorLeftId cR (cS ⊗ₘ cP) (((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc S' P (P' ⊗ P))).symm ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ (P ⊗ (P' ⊗ P)))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ (cS ⊗ₘ cP)) (whiskerRightIso (tensorLeftComp (R' ⊗ R) ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P)) (assoc S' P (P' ⊗ P))).symm ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ (P ⊗ (P' ⊗ P))))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ (cS ⊗ₘ cP)) (whiskerLeftIso (𝟙 (R' ⊗ R) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) (blockInterchange (𝟙 R' ⊗ₘ M) (assoc S' P (P' ⊗ P)))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ (cS ⊗ₘ cP)) (whiskerRightIso (unitBlockMerge (𝟙 R' ⊗ₘ M) ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))))) ≪⊗≫
    Iso.refl _

/-- Mirror of `nestedCoevLHS_hom_split` (`SortBotLevelsBottomCutPos`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `nestedCoevLHSMirror` split: `coevExtractMirror` at `M`, the twelve column cells, then `cutFrontGenMirror` whiskered by the closing and the tail. -/
theorem nestedCoevLHSMirror_hom_split :
    (nestedCoevLHSMirror cR cS cP eS eP M N tail).hom =
      𝟙 _ ⊗≫
      (whiskerRightIso (coevExtractMirror cR cS M) ((𝟙 R' ⊗ₘ assocInv S S' S) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ lunit S) ≫ (𝟙 R' ⊗ₘ N) ≫ (𝟙 R' ⊗ₘ runitInv P) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)).hom ⊗≫
      (whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (whiskerLeftIso (assoc R' S (S' ⊗ S)) (whiskerLeftIso (𝟙 R' ⊗ₘ assocInv S S' S) (whiskerLeftIso (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)) (whiskerRightIso (k9MirrorGen R' N) ((𝟙 R' ⊗ₘ runitInv P) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)))))))).hom ⊗≫
      (whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (whiskerLeftIso (assoc R' S (S' ⊗ S)) (whiskerLeftIso (𝟙 R' ⊗ₘ assocInv S S' S) (whiskerRightIso (k10MirrorGen R' eS N) ((𝟙 R' ⊗ₘ lunit P) ≫ (𝟙 R' ⊗ₘ runitInv P) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))))))).hom ⊗≫
      (whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (whiskerLeftIso (assoc R' S (S' ⊗ S)) (whiskerRightIso (k11MirrorGen R' S S' N) ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ (𝟙 R' ⊗ₘ runitInv P) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)))))).hom ⊗≫
      (whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (whiskerRightIso (k12MirrorGen R' S S' N) ((𝟙 R' ⊗ₘ assocInv S S' P) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ (𝟙 R' ⊗ₘ runitInv P) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))))).hom ⊗≫
      (whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) (whiskerLeftIso (assoc R' S (S' ⊗ P)) (whiskerLeftIso (𝟙 R' ⊗ₘ assocInv S S' P) (whiskerLeftIso (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) (whiskerRightIso (k9MirrorGen R' (runitInv P)) ((𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))))))))).hom ⊗≫
      (whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) (whiskerLeftIso (assoc R' S (S' ⊗ P)) (whiskerLeftIso (𝟙 R' ⊗ₘ assocInv S S' P) (whiskerRightIso (k10MirrorGen R' eS (runitInv P)) ((𝟙 R' ⊗ₘ lunit (P ⊗ unitObj B)) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)))))))).hom ⊗≫
      (whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) (whiskerLeftIso (assoc R' S (S' ⊗ P)) (whiskerRightIso (k11MirrorGen R' S S' (runitInv P)) ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ unitObj B))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ unitObj B)) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))))))).hom ⊗≫
      (whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) (whiskerRightIso (k12MirrorGen R' S S' (runitInv P)) ((𝟙 R' ⊗ₘ assocInv S S' (P ⊗ unitObj B)) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ unitObj B))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ unitObj B)) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)))))).hom ⊗≫
      (whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ runitInv P)) (whiskerLeftIso (assoc R' S (S' ⊗ (P ⊗ unitObj B))) (whiskerLeftIso (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ unitObj B)) (whiskerLeftIso (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ unitObj B))) (whiskerRightIso (k9MirrorGen R' (𝟙 P ⊗ₘ cP)) ((𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)))))))))).hom ⊗≫
      (whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ runitInv P)) (whiskerLeftIso (assoc R' S (S' ⊗ (P ⊗ unitObj B))) (whiskerLeftIso (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ unitObj B)) (whiskerRightIso (k10MirrorGen R' eS (𝟙 P ⊗ₘ cP)) ((𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))))))))).hom ⊗≫
      (whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ runitInv P)) (whiskerLeftIso (assoc R' S (S' ⊗ (P ⊗ unitObj B))) (whiskerRightIso (k11MirrorGen R' S S' (𝟙 P ⊗ₘ cP)) ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)))))))).hom ⊗≫
      (whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ runitInv P)) (whiskerRightIso (k12MirrorGen R' S S' (𝟙 P ⊗ₘ cP)) ((𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))))))).hom ⊗≫
      (cutFrontGenMirror cR cS cP M N).hom ▷ (assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail) ⊗≫
      𝟙 _ := by
  simp only [nestedCoevLHSMirror, cutFrontGenMirror, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.symm_hom, Category.id_comp, Category.comp_id]
  bicategory

/-- Mirror of `qPassJoinFront` (`SortBotLevelsBottomCutPos`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `QhalfMirror`'s (γ)(δ) on the factors before the closing. -/
def qPassJoinFrontMirror :
    runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (cR ⊗ₘ (cS ⊗ₘ cP)) ≫ ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (lunit P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ Q)) ≅
      runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (cR ⊗ₘ (cS ⊗ₘ cP)) ≫ ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ (𝟙 P' ⊗ₘ Q))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ R)) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ blockCloseMirrorGen eP R)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ (cS ⊗ₘ cP)) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P))) (tensorLeftComp (R' ⊗ S) (𝟙 S' ⊗ₘ lunit P) (𝟙 S' ⊗ₘ Q) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (R' ⊗ S))) (k9MirrorGen S' Q)) ≪≫ (tensorLeftComp (R' ⊗ S) (𝟙 S' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ Q)) (𝟙 S' ⊗ₘ lunit R)).symm))))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ (cS ⊗ₘ cP)) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (assocInv P P' P))) (whiskerRightIso (tensorLeftComp (R' ⊗ S) (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 P)) (𝟙 S' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ Q)) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (R' ⊗ S))) (k10MirrorGen S' eP Q)) ≪≫ (tensorLeftComp (R' ⊗ S) (𝟙 S' ⊗ₘ (𝟙 (P ⊗ P') ⊗ₘ Q)) (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))).symm) (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ lunit R)))))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ (cS ⊗ₘ cP)) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) (whiskerRightIso (tensorLeftComp (R' ⊗ S) (𝟙 S' ⊗ₘ assocInv P P' P) (𝟙 S' ⊗ₘ (𝟙 (P ⊗ P') ⊗ₘ Q)) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (R' ⊗ S))) (k11MirrorGen S' P P' Q)) ≪≫ (tensorLeftComp (R' ⊗ S) (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q))) (𝟙 S' ⊗ₘ assocInv P P' R)).symm) ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ lunit R)))))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ (cS ⊗ₘ cP)) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerRightIso (tensorLeftComp (R' ⊗ S) (assoc S' P (P' ⊗ P)) (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ (𝟙 P' ⊗ₘ Q))) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (R' ⊗ S))) (k12MirrorGen S' P P' Q)) ≪≫ (tensorLeftComp (R' ⊗ S) (𝟙 (S' ⊗ P) ⊗ₘ (𝟙 P' ⊗ₘ Q)) (assoc S' P (P' ⊗ R))).symm) ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ assocInv P P' R)) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ lunit R))))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ (cS ⊗ₘ cP)) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 (S' ⊗ P) ⊗ₘ (𝟙 P' ⊗ₘ Q))) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ R)) (tensorLeftComp₃ (R' ⊗ S) (𝟙 S' ⊗ₘ assocInv P P' R) (𝟙 S' ⊗ₘ (eP ⊗ₘ 𝟙 R)) (𝟙 S' ⊗ₘ lunit R) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (R' ⊗ S))) (tensorLeftComp₃ S' (assocInv P P' R) (eP ⊗ₘ 𝟙 R) (lunit R))))))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ (cS ⊗ₘ cP)) (whiskerRightIso (compTensorLeftId (𝟙 R' ⊗ₘ M) ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P)) (𝟙 (S' ⊗ P) ⊗ₘ (𝟙 P' ⊗ₘ Q)) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 R' ⊗ₘ M)) (blockUnitMerge (𝟙 S' ⊗ₘ N) (𝟙 P' ⊗ₘ Q)))) ((𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ R)) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ blockCloseMirrorGen eP R)))))) ≪⊗≫
    Iso.refl _

/-- Mirror of `qPassJoinGen_hom_eq` (`SortBotLevelsBottomCutPos`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `qPassJoinGenMirror` is `qPassJoinFrontMirror` whiskered by the closing. -/
theorem qPassJoinGenMirror_hom_eq :
    (qPassJoinGenMirror cR cS cP eS eP M N Q tail').hom =
      𝟙 _ ⊗≫
      (qPassJoinFrontMirror cR cS cP eP M N Q).hom ▷ (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail') ⊗≫
      𝟙 _ := by
  simp only [qPassJoinGenMirror, qPassJoinFrontMirror, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.symm_hom, Category.id_comp, Category.comp_id]
  bicategory

end Fronts

end Cattrace.MonoidalBicategory

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B} (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S)
  (dP : ShadowDatum .upper P) (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- Mirror of `Qhalf_hom` (`SortBotLevelsBottomCutPos`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `QhalfMirror` is `qhalfGenMirror` at the route's letters followed by (β). -/
theorem QhalfMirror_hom :
    (QhalfMirror dR dS dP M N Q).hom =
      𝟙 _ ⊗≫
      (qhalfGenMirror dR.coev dS.coev dP.coev dS.ev dP.ev M N Q (braid dR.dual R ≫ dR.ev)).hom ⊗≫
      runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev)) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ◁ ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁ ((𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ◁ (evalTailUpper dR dS).hom))))) ⊗≫
      𝟙 _ := by
  simp only [QhalfMirror, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, Category.id_comp, Category.comp_id]

/-- Mirror of `openSlot` (`SortBotLevelsBottomCutPos`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The content of the slot `C'_R ⊗ (−)` in `omegaBotOpenMirrorMirror`: `w1Mirror` splits the box at `S'`, `coevExtractMirror` at `N`, the Q-pass `w9Mirror`–`w12Mirror`, the join
`blockUnitMerge (Q ⊗ 1) (1 ⊗ N)` and the merge of the three `P`-closing letters into `blockCloseMirror`. -/
def openSlotMirror (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P) (N : S ⟶ P) (Q : P ⟶ R) :
    dS.coev ≫ (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q))) ≅
      runitInv (unitObj B) ≫ (dS.coev ⊗ₘ dP.coev) ≫ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ assoc dS.dual P (dP.dual ⊗ R) ≫ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R) :=
  (Iso.refl (dS.coev ≫ (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q)))) ≪⊗≫ whiskerLeftIso dS.coev (w1Mirror dS dP N Q) ≪⊗≫ whiskerRightIso (coevExtractMirror dS.coev dP.coev N) ((𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dS.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dS.dual ⊗ₘ lunit P) ≫ (𝟙 dS.dual ⊗ₘ Q)) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dP.coev) (whiskerLeftIso ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) (whiskerLeftIso (assoc dS.dual P (dP.dual ⊗ P)) (whiskerLeftIso (𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) (whiskerLeftIso (𝟙 dS.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) (w9Mirror dS Q)))))) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dP.coev) (whiskerLeftIso ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) (whiskerLeftIso (assoc dS.dual P (dP.dual ⊗ P)) (whiskerLeftIso (𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) (whiskerRightIso (w10Mirror dS dP Q) (𝟙 dS.dual ⊗ₘ lunit R)))))) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dP.coev) (whiskerLeftIso ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) (whiskerLeftIso (assoc dS.dual P (dP.dual ⊗ P)) (whiskerRightIso (w11Mirror dS dP Q) ((𝟙 dS.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dS.dual ⊗ₘ lunit R)))))) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dP.coev) (whiskerLeftIso ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) (whiskerRightIso (w12Mirror dS dP Q) ((𝟙 dS.dual ⊗ₘ assocInv P dP.dual R) ≫ (𝟙 dS.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dS.dual ⊗ₘ lunit R))))) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dP.coev) (whiskerRightIso (blockUnitMerge (𝟙 dS.dual ⊗ₘ N) (𝟙 dP.dual ⊗ₘ Q)) (assoc dS.dual P (dP.dual ⊗ R) ≫ (𝟙 dS.dual ⊗ₘ assocInv P dP.dual R) ≫ (𝟙 dS.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dS.dual ⊗ₘ lunit R)))) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dP.coev) (whiskerLeftIso ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) (whiskerLeftIso (assoc dS.dual P (dP.dual ⊗ R)) (tensorLeftComp₃ dS.dual (assocInv P dP.dual R) (dP.ev ⊗ₘ 𝟙 R) (lunit R))))) ≪⊗≫ Iso.refl (runitInv (unitObj B) ≫ (dS.coev ⊗ₘ dP.coev) ≫ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ assoc dS.dual P (dP.dual ⊗ R) ≫ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)))

/-- Mirror of `openFront` (`SortBotLevelsBottomCutPos`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `omegaBotOpenMirrorMirror`'s cells on the three factors before the closing: `R•_I ⊙ (C'_S ⊗ C'_R) ⊙ ((G ⊗ 1_{S'}) ⊗ (1 ⊗ M)) ≅ R•_I ⊙ (R•_I ⊗ U) ⊙ ((C'_P ⊗ C'_S) ⊗ C'_R) ⊙
(((Q ⊗ 1) ⊗ (1 ⊗ N)) ⊗ (1 ⊗ M)) ⊙ (a_{Bx,P,S'} ⊗ U) ⊙ ((f' ⊗ 1_{S'}) ⊗ U)`. -/
def openFrontMirror :
    runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q)))) ≅
      runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev)) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev) (unitBlockMerge (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q)))).symm) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (compTensorLeftId dR.coev dS.coev (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q)))) ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl dR.coev) (openSlotMirror dS dP N Q))) ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (tensorIdCompLeft dR.coev (runitInv (unitObj B)) ((dS.coev ⊗ₘ dP.coev) ≫ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ assoc dS.dual P (dP.dual ⊗ R) ≫ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))).symm ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerRightIso (compTensorLeftId dR.coev (dS.coev ⊗ₘ dP.coev) (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ assoc dS.dual P (dP.dual ⊗ R) ≫ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))).symm ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R)))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev)) (whiskerRightIso ((tensorLeftComp (dR.dual ⊗ R) ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) (assoc dS.dual P (dP.dual ⊗ R) ≫ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))).symm ≪≫ whiskerLeftIso (𝟙 (dR.dual ⊗ R) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) (tensorLeftComp (dR.dual ⊗ R) (assoc dS.dual P (dP.dual ⊗ R)) (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)).symm) ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev)) (whiskerLeftIso (𝟙 (dR.dual ⊗ R) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) (whiskerLeftIso (𝟙 (dR.dual ⊗ R) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) (blockInterchange (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev)) (whiskerLeftIso (𝟙 (dR.dual ⊗ R) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) (whiskerRightIso (blockInterchange (𝟙 dR.dual ⊗ₘ M) (assoc dS.dual P (dP.dual ⊗ R))) (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev)) (whiskerRightIso (unitBlockMerge (𝟙 dR.dual ⊗ₘ M) ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)))))) ≪⊗≫
    Iso.refl _

/-- Mirror of `omegaBotOpen_hom_front` (`SortBotLevelsBottomCutPos`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `omegaBotOpenMirrorMirror` is `openFrontMirror` whiskered by the evaluated closing. -/
theorem omegaBotOpenMirror_hom_front :
    (omegaBotOpenMirror dR dS dP M N Q).hom =
      𝟙 _ ⊗≫
      (openFrontMirror dR dS dP M N Q).hom ▷ (cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ⊗≫
      𝟙 _ := by
  rw [omegaBotOpenMirror_hom]
  simp only [openFrontMirror, openSlotMirror, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.symm_hom, Category.id_comp, Category.comp_id]
  bicategory

end Cattrace.ShadowDatum
