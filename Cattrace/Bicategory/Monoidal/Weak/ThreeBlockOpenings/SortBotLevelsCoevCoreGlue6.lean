import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevCoreGlue

/-!
# The core glue, assembly part 6 (step (E))

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv). The rebracketing of the prefix is structural; `remainderGen`'s hom as the chain the glue ends in.
Source: Campbell–Ponto, proof of Proposition 6.11.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod
open Cattrace.Pseudofunctor.StrongTrans (Word)
open Cattrace.Pseudofunctor.StrongTrans.Word (rcons rconsIso eval_of eval_comp)

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section Assembly

variable {R R' S S' P P' V : B} (cR : unitObj B ⟶ R ⊗ R') (cS : unitObj B ⟶ S ⊗ S') (cP : unitObj B ⟶ P ⊗ P')
  (eS : S' ⊗ S ⟶ unitObj B) (eP : P' ⊗ P ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P) (tail : P ⊗ R' ⟶ V)

set_option backward.isDefEq.respectTransparency false in
/-- The rebracketing `sPrefixGen₀ ⟶ (sPrefixGen₂ ⊙ a•) ⊙ (a ⊙ e ⊙ r)` is a coherence cell (associators of `B` only). -/
theorem prefixRebracket_eq :
    prefixRebracket cR cS eS M N = (𝟙 (sPrefixGen₀ cR cS eS M N) ⊗≫ 𝟙 ((sPrefixGen₂ cR cS M N ≫ assocInv (P ⊗ S') S R') ≫ (assoc P S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R')) : sPrefixGen₀ cR cS eS M N ⟶ (sPrefixGen₂ cR cS M N ≫ assocInv (P ⊗ S') S R') ≫ (assoc P S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R')) := by
  dsimp only [prefixRebracket, sPrefixWordGen₁, sClosingWordGen, sPrefixWordGen₂, rconsIso, eval_of, eval_comp]
  simp only [Iso.trans_inv, whiskerLeftIso_inv, Iso.refl_inv]
  bicategory

set_option maxHeartbeats 3200000 in
/-- **`remainderGen` at the hom level is the chain the glue ends in**: `k9Gen`–`k12Gen` at `L•_P`, `k9Gen`–`k12Gen` at `C'_P ⊗ U_P` (the
`k12Gen (L•_P)` exchanged before the latter three), then `nestedCoevLHS`'s cells (9)–(18) (the right side of `pextF₁_box`). -/
theorem remainderGen_hom :
    (remainderGen cR cS cP eS eP M N tail).hom =
    (𝟙 (sPrefixGen₀ cR cS eS M N ≫ (lunitInv P ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail) ⊗≫
        prefixRebracket cR cS eS M N ▷ ((lunitInv P ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ pClosingTailGen eP tail) ⊗≫
        ((sPrefixGen₂ cR cS M N ≫ assocInv (P ⊗ S') S R') ◁ ((assoc P S' S ⊗ₘ 𝟙 R') ◁ (((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') ◁ ((k9Gen (lunitInv P) R').hom ▷ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))))) ▷ pClosingTailGen eP tail ⊗≫
        ((sPrefixGen₂ cR cS M N ≫ assocInv (P ⊗ S') S R') ◁ ((assoc P S' S ⊗ₘ 𝟙 R') ◁ ((k10Gen eS (lunitInv P) R').hom ▷ ((runit (unitObj B ⊗ P) ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))))) ▷ pClosingTailGen eP tail ⊗≫
        ((sPrefixGen₂ cR cS M N ≫ assocInv (P ⊗ S') S R') ◁ ((k11Gen S' S (lunitInv P) R').hom ▷ (((𝟙 (unitObj B ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (unitObj B ⊗ P) ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')))) ▷ pClosingTailGen eP tail ⊗≫
        sPrefixGen₂ cR cS M N ◁ ((k12Gen S' S (lunitInv P) R').hom ▷ _ ≫ (((lunitInv P ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv ((unitObj B ⊗ P) ⊗ S') S R') ◁ (((assoc (unitObj B ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ (((𝟙 (unitObj B ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ◁ (k9Gen (cP ⊗ₘ 𝟙 P) R').hom) ⊗≫ (assoc (unitObj B ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ ((k10Gen eS (cP ⊗ₘ 𝟙 P) R').hom ▷ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R')) ⊗≫ (k11Gen S' S (cP ⊗ₘ 𝟙 P) R').hom ▷ (((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R'))) ▷ pClosingTailGen eP tail)) ⊗≫
        ((sPrefixGen₂ cR cS M N ◁ (((lunitInv P ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (k12Gen S' S (cP ⊗ₘ 𝟙 P) R').hom)) ▷ ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R'))) ▷ pClosingTailGen eP tail ⊗≫
        (Iso.refl _ ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cS ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso (((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerRightIso (tensorRightComp (lunitInv P ⊗ₘ 𝟙 S') ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') (S ⊗ R')) (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))))) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cS ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerRightIso (tensorRightComp (N ⊗ₘ 𝟙 S') ((lunitInv P ⊗ₘ 𝟙 S') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S')) (S ⊗ R')) (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cS ⊗ₘ cR)) (whiskerRightIso (blockInterchange ((N ⊗ₘ 𝟙 S') ≫ (lunitInv P ⊗ₘ 𝟙 S') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S')) (M ⊗ₘ 𝟙 R')) (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (compTensorRightId cR cS ((N ⊗ₘ 𝟙 S') ≫ (lunitInv P ⊗ₘ 𝟙 S') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S'))) ((𝟙 (((P ⊗ P') ⊗ P) ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (coevExtract cS cP N) (Iso.refl cR))) ((𝟙 (((P ⊗ P') ⊗ P) ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso ((tensorIdCompRight cR (lunitInv (unitObj B)) ((cP ⊗ₘ cS) ≫ (𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ≫ assocInv (P ⊗ P') P S')).symm) ((𝟙 (((P ⊗ P') ⊗ P) ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerRightIso ((compTensorRightId cR (cP ⊗ₘ cS) ((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ≫ assocInv (P ⊗ P') P S')).symm) ((𝟙 (((P ⊗ P') ⊗ P) ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerRightIso ((tensorRightComp (𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) (assocInv (P ⊗ P') P S') (R ⊗ R')).symm) ((𝟙 (((P ⊗ P') ⊗ P) ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerLeftIso (((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) (whiskerRightIso ((blockInterchange (assocInv (P ⊗ P') P S') (M ⊗ₘ 𝟙 R')).symm) (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))))) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerRightIso (blockUnitMerge (𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) (M ⊗ₘ 𝟙 R')) ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))) ≪⊗≫ Iso.refl _ : sPrefixGen₂ cR cS M N ≫ ((lunitInv P ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ pClosingTailGen eP tail ≅ nestedCoevTarget cR cS cP eS eP M N tail).hom ⊗≫ 𝟙 (lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((cP ⊗ₘ cS) ⊗ₘ cR) ≫ ((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail) :
        sPrefixGen₀ cR cS eS M N ≫ (lunitInv P ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail ⟶ lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((cP ⊗ₘ cS) ⊗ₘ cR) ≫ ((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail) := by
  rw [prefixRebracket_eq]
  simp only [remainderGen, Iso.trans_hom, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Category.id_comp, Category.comp_id]
  bicategory

end Assembly

end Cattrace.MonoidalBicategory
