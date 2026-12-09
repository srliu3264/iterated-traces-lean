import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBottomCutCoreLeft2Mirror

/-!
# MIRROR — `bottom_eq_cut_qhalf_mirror`, part H: `boxCore'` and `boxCore`

DAG node `lem_three_block_openings_sort_bot_upper_levels_bottom_cut` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of hb's
`SortBotLevelsBottomCutBoxCore` (36bc9694), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror).
The Lean text is authoritative; the paragraph below is hb's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). PREPARED 2026-11-14 for the batch after G1's green.

DAG node `lem_three_block_openings_sort_bot_levels_bottom_cut` (G2 hand hb; BOXES_WORDS §4, steps (3)–(5)). `boxCore'` is the two halves
`boxCore_left` and `boxCore_right'` (the bottom route and lv's cut both reach the common form with the tail merged); `boxCore` is `boxCore'`
whiskered by the carried closing, as `SortBotLevelsBottomCut` consumes it.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B} (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S)
  (dP : ShadowDatum .upper P) (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)


/-- Mirror of `boxCore'` (`SortBotLevelsBottomCutBoxCore`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `boxCoreMirror` without the closing: the identity on the box word alone (every cell of `boxCoreMirror` acts on the factors before the carried closing). -/
theorem boxCoreMirror' :
    𝟙 ((runitInv (unitObj B)) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ runitInv P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ assocInv P dP.dual P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ lunit P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ Q))) ⊗≫ (runitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ (splitPairLLMirror dS.dual (dR.dual ⊗ S) dP N Q).inv)) ⊗≫ (runitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (blockUnitMerge (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q)))).hom) ⊗≫ (openFrontMirror dR dS dP M N Q).hom ⊗≫ 𝟙 ((runitInv (unitObj B)) ≫ (𝟙 (unitObj B) ⊗ₘ (runitInv (unitObj B))) ≫ (dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev)) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (assoc dS.dual P (dP.dual ⊗ R))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) =
      𝟙 ((runitInv (unitObj B)) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ runitInv P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ assocInv P dP.dual P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ lunit P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ Q))) ⊗≫
      (cutFrontGenMirror dR.coev dS.coev dP.coev M N).hom ▷ ((𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ assocInv P dP.dual P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ lunit P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ Q))) ⊗≫
      (qPassJoinFrontMirror dR.coev dS.coev dP.coev dP.ev M N Q).hom ⊗≫
      𝟙 ((runitInv (unitObj B)) ≫ (𝟙 (unitObj B) ⊗ₘ (runitInv (unitObj B))) ≫ (dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev)) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (assoc dS.dual P (dP.dual ⊗ R))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) :=
  ((boxCoreMirror_left₁ dR dS dP M N Q).trans (boxCoreMirror_left₂ dR dS dP M N Q)).trans (boxCoreMirror_right' dR dS dP M N Q)

set_option maxHeartbeats 1600000 in
/-- Mirror of `boxCore` (`SortBotLevelsBottomCutBoxCore`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The core of `bottom_eq_cut_qhalf_mirror`** (BOXES_WORDS §4; steps (3)–(5) of the proof): from the word after (α) — the seven letters at the strand
`S'`, the closing at `R` — the bottom route's merge of the seven letters (`splitPairLLMirror⁻¹`), `k13` and `openFrontMirror` equal lv's `cutFrontGenMirror`
(whiskered by the four tail letters) followed by `qPassJoinFrontMirror`, all whiskered by the closing: `boxCoreMirror'` whiskered. -/
theorem boxCoreMirror :
    𝟙 (runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (runitInv P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (assocInv P dP.dual P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (lunit P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ Q)) ≫ assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev) ⊗≫ runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((splitPairLLMirror dS.dual (dR.dual ⊗ S) dP N Q).inv ▷ (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))) ⊗≫ (k13UnderMirror dR dS dP M N Q).hom ⊗≫ (openFrontMirror dR dS dP M N Q).hom ▷ (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev) ⊗≫ 𝟙 (qhalfTargetGenMirror dR.coev dS.coev dP.coev dS.ev dP.ev M N Q (braid dR.dual R ≫ dR.ev)) =
      𝟙 (runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (runitInv P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (assocInv P dP.dual P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (lunit P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ Q)) ≫ assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev) ⊗≫
      (cutFrontGenMirror dR.coev dS.coev dP.coev M N).hom ▷ ((𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (assocInv P dP.dual P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (lunit P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ Q)) ≫ assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev) ⊗≫
      (qPassJoinFrontMirror dR.coev dS.coev dP.coev dP.ev M N Q).hom ▷ (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev) ⊗≫
      𝟙 (qhalfTargetGenMirror dR.coev dS.coev dP.coev dS.ev dP.ev M N Q (braid dR.dual R ≫ dR.ev)) := by
  have h := boxCoreMirror' dR dS dP M N Q
  simp only [k13UnderMirror, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 (runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (runitInv P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (assocInv P dP.dual P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (lunit P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ Q)) ≫ assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev) ⊗≫
        ((𝟙 ((runitInv (unitObj B)) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ runitInv P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ assocInv P dP.dual P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ lunit P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ Q))) ⊗≫ (runitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ (splitPairLLMirror dS.dual (dR.dual ⊗ S) dP N Q).inv)) ⊗≫ (runitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (blockUnitMerge (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q)))).hom) ⊗≫ (openFrontMirror dR dS dP M N Q).hom ⊗≫ 𝟙 ((runitInv (unitObj B)) ≫ (𝟙 (unitObj B) ⊗ₘ (runitInv (unitObj B))) ≫ (dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev)) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (assoc dS.dual P (dP.dual ⊗ R))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)))) ▷ (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)) ⊗≫
        𝟙 (qhalfTargetGenMirror dR.coev dS.coev dP.coev dS.ev dP.ev M N Q (braid dR.dual R ≫ dR.ev)) := by
        bicategory
    _ = 𝟙 (runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (runitInv P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (assocInv P dP.dual P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (lunit P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ Q)) ≫ assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev) ⊗≫
          ((𝟙 ((runitInv (unitObj B)) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ runitInv P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ assocInv P dP.dual P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ lunit P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ Q))) ⊗≫ (cutFrontGenMirror dR.coev dS.coev dP.coev M N).hom ▷ ((𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ assocInv P dP.dual P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ lunit P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ Q))) ⊗≫ (qPassJoinFrontMirror dR.coev dS.coev dP.coev dP.ev M N Q).hom ⊗≫ 𝟙 ((runitInv (unitObj B)) ≫ (𝟙 (unitObj B) ⊗ₘ (runitInv (unitObj B))) ≫ (dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev)) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (assoc dS.dual P (dP.dual ⊗ R))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)))) ▷ (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)) ⊗≫
          𝟙 (qhalfTargetGenMirror dR.coev dS.coev dP.coev dS.ev dP.ev M N Q (braid dR.dual R ≫ dR.ev)) := by
        rw [h]
    _ = _ := by
        bicategory
end Cattrace.ShadowDatum
