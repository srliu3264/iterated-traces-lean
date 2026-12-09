import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBottomCutCoreLeft2

/-!
# `bottom_eq_cut_qhalf`, part H: `boxCore'` and `boxCore`

DAG node `lem_three_block_openings_sort_bot_levels_bottom_cut` (G2 hand hb; BOXES_WORDS §4, steps (3)–(5)). `boxCore'` is the two halves
`boxCore_left` and `boxCore_right'` (the bottom route and lv's cut both reach the common form with the tail merged); `boxCore` is `boxCore'`
whiskered by the carried closing, as `SortBotLevelsBottomCut` consumes it.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)


/-- `boxCore` without the closing: the identity on the box word alone (every cell of `boxCore` acts on the factors before the carried closing). -/
theorem boxCore' :
    𝟙 ((lunitInv (unitObj B)) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((lunitInv P ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ (((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((assoc P dP.dual P ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((runit P ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((Q ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ⊗≫
      (lunitInv (unitObj B)) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (splitPairRR dS.dual (S ⊗ dR.dual) dP N Q).inv)) ⊗≫
      (lunitInv (unitObj B)) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ (unitBlockMerge ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom) ⊗≫
      (openFront dR dS dP M N Q).hom ⊗≫
      𝟙 ((lunitInv (unitObj B)) ≫ ((lunitInv (unitObj B)) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ≫ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((assocInv (R ⊗ dP.dual) P dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) =
    𝟙 ((lunitInv (unitObj B)) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((lunitInv P ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ (((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((assoc P dP.dual P ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((runit P ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((Q ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ⊗≫
      (cutFrontGen dR.coev dS.coev dP.coev M N).hom ▷ (((assoc P dP.dual P ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((runit P ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((Q ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ⊗≫
      (qPassJoinFront dR.coev dS.coev dP.coev dP.ev M N Q).hom ⊗≫
      𝟙 ((lunitInv (unitObj B)) ≫ ((lunitInv (unitObj B)) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ≫ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((assocInv (R ⊗ dP.dual) P dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) :=
  ((boxCore_left₁ dR dS dP M N Q).trans (boxCore_left₂ dR dS dP M N Q)).trans (boxCore_right' dR dS dP M N Q)

set_option maxHeartbeats 1600000 in
/-- **The core of `bottom_eq_cut_qhalf`** (BOXES_WORDS §4; steps (3)–(5) of the proof): from the word after (α) — the seven letters at the strand
`S'`, the closing at `R` — the bottom route's merge of the seven letters (`splitPairRR⁻¹`), `k13` and `openFront` equal lv's `cutFrontGen`
(whiskered by the four tail letters) followed by `qPassJoinFront`, all whiskered by the closing: `boxCore'` whiskered. -/
theorem boxCore :
    𝟙 (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ (((lunitInv P) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ (((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ (((assoc P dP.dual P) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ (((runit P) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((Q ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((splitPairRR dS.dual (S ⊗ dR.dual) dP N Q).inv ▷ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ⊗≫
      (k13Under dR dS dP M N Q).hom ⊗≫
      (openFront dR dS dP M N Q).hom ▷ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫
      𝟙 (qhalfTargetGen dR.coev dS.coev dP.coev dS.ev dP.ev M N Q (braid R dR.dual ≫ dR.ev)) =
    𝟙 (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ (((lunitInv P) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ (((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ (((assoc P dP.dual P) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ (((runit P) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((Q ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫
      (cutFrontGen dR.coev dS.coev dP.coev M N).hom ▷ ((((assoc P dP.dual P) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ (((runit P) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((Q ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫
      (qPassJoinFront dR.coev dS.coev dP.coev dP.ev M N Q).hom ▷ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫
      𝟙 (qhalfTargetGen dR.coev dS.coev dP.coev dS.ev dP.ev M N Q (braid R dR.dual ≫ dR.ev)) := by
  have h := boxCore' dR dS dP M N Q
  simp only [k13Under, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ (((lunitInv P) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ (((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ (((assoc P dP.dual P) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ (((runit P) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((Q ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫ ((𝟙 ((lunitInv (unitObj B)) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((lunitInv P ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ (((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((assoc P dP.dual P ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((runit P ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((Q ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ⊗≫
      (lunitInv (unitObj B)) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (splitPairRR dS.dual (S ⊗ dR.dual) dP N Q).inv)) ⊗≫
      (lunitInv (unitObj B)) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ (unitBlockMerge ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom) ⊗≫
      (openFront dR dS dP M N Q).hom ⊗≫
      𝟙 ((lunitInv (unitObj B)) ≫ ((lunitInv (unitObj B)) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ≫ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((assocInv (R ⊗ dP.dual) P dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)))) ▷ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫ 𝟙 (qhalfTargetGen dR.coev dS.coev dP.coev dS.ev dP.ev M N Q (braid R dR.dual ≫ dR.ev)) := by
        bicategory
    _ = 𝟙 (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ (((lunitInv P) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ (((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ (((assoc P dP.dual P) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ (((runit P) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((Q ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫ ((𝟙 ((lunitInv (unitObj B)) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((lunitInv P ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ (((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((assoc P dP.dual P ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((runit P ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((Q ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ⊗≫
      (cutFrontGen dR.coev dS.coev dP.coev M N).hom ▷ (((assoc P dP.dual P ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((runit P ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((Q ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ⊗≫
      (qPassJoinFront dR.coev dS.coev dP.coev dP.ev M N Q).hom ⊗≫
      𝟙 ((lunitInv (unitObj B)) ≫ ((lunitInv (unitObj B)) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ≫ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((assocInv (R ⊗ dP.dual) P dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)))) ▷ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫ 𝟙 (qhalfTargetGen dR.coev dS.coev dP.coev dS.ev dP.ev M N Q (braid R dR.dual ≫ dR.ev)) := by
        rw [h]
    _ = _ := by
        bicategory
end Cattrace.ShadowDatum
