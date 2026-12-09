import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevWalk
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotMergedFrame
import Cattrace.Bicategory.Monoidal.TensorWith

/-!
# `coevSGen ⊙ boxNGen` is the slot lift of the `S`-level isomorphism `sLevelGen` (G1, step (B2))

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv), step (B) of its proof. The cells of `coevSGen` and `boxNGen` act
inside the slot `U_{P⊗P'} ⊗ (−)` (the seven lifts of `coevExtract`'s cells, the merge/split of the `S`-closing word, the lifted `k9Gen`–`k12Gen`
at `N`, the lifted join, the merge at the carried `P`), two of them inside `C'_P ⊗ (−)` (k5 and `unitBlockMerge C'_S C'_R` "through `C'_R`"),
and one outside (the merge of the `P`-closing word). Their composite is the image `⊗.map₂ (𝟙, sLevelGen)` of the prefix cell `sLevelGen`
(`SortBotLevelsCoevTheta`) under the slot `U_{P⊗P'} ⊗ (−)`, read on the split words: `slotMergeGen` merges `coevPGen`'s target into
`L•_I ⊙ (C'_P ⊗ U_I) ⊙ (U_{P⊗P'} ⊗ Φ) ⊙ a• ⊙ (closing of P) ⊙ tail` (`blockUnitMerge⁻¹` and the collected tensorators `splitLeftGen⁻¹`),
`slotOutGen` splits `U_{P⊗P'} ⊗ Φ'` back (`splitLeftGen'`), moves `L•_I` out of the slot (`blockInterchange⁻¹`), merges `C'_P ⊗ (C'_S ⊗ C'_R)`
(`blockUnitMerge`) and the `P`-closing word (`tensorRightComp₃`). This is the generic form of MS's "B3a" (`slotS ≪⊗≫ slotN = slotLift`) for
the top route, since `innerOpen = w1 ⊙ sLevelGen` at the instance.

Proof. `sLevelGen` is the walk `sLevelWalkGen` of five blocks on right-nested words (`SortBotLevelsCoevWalk`); each block lifts into the slot
between the collected tensorators by `WordSplitRightNested` (`map₂_lwhisker`, `map₂_rwhisker`), the tensorators of consecutive blocks cancel,
and the lifted blocks are `liftAGen`, the slot lift of k5, `liftB₂Gen`, the slot lift of `unitBlockMerge`, `liftB₃Gen ⊙ liftB₄Gen`
(`lift_sLevelGen`, coherence). The slot form `slotMergeGen ; lift ; slotOutGen` and the merged form `coevSGen ⊙ boxNGen` are the two sides of
the generic `slotFrame_eq_merged` (`SlotMergedFrame`), with the merge of the `P`-closing word as its tail cell.
Source: Campbell–Ponto, proof of Proposition 6.11 (the `S`-pair's moves of Figure 6.14, inside the `P`-pair's coevaluation).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans Cattrace.Pseudofunctor.StrongTrans.Word

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section Words

variable {R R' S S' P P' : B} (cR : unitObj B ⟶ R ⊗ R') (cS : unitObj B ⟶ S ⊗ S') (eS : S' ⊗ S ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P)
  (Z : B)

/-- The eight slot factors `U_Z ⊗ ℓᵢ` of the prefix, right-nested (`wordSplit (tensorLeft Z) (sPrefixWordGen …)`, objects written out). -/
abbrev sSlotGen : Z ⊗ unitObj B ⟶ Z ⊗ (P ⊗ R') :=
  (𝟙 Z ⊗ₘ cR) ≫ (𝟙 Z ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ (𝟙 Z ⊗ₘ (lunitInv S ⊗ₘ 𝟙 R')) ≫ (𝟙 Z ⊗ₘ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ≫
    (𝟙 Z ⊗ₘ (assoc S S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 Z ⊗ₘ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 Z ⊗ₘ (runit S ⊗ₘ 𝟙 R')) ≫ (𝟙 Z ⊗ₘ (N ⊗ₘ 𝟙 R'))

/-- The five slot factors of the moved prefix, right-nested. -/
abbrev sSlotGen' : Z ⊗ unitObj B ⟶ Z ⊗ (P ⊗ R') :=
  (𝟙 Z ⊗ₘ lunitInv (unitObj B)) ≫ (𝟙 Z ⊗ₘ (cS ⊗ₘ cR)) ≫ (𝟙 Z ⊗ₘ ((N ⊗ₘ 𝟙 S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫
    (𝟙 Z ⊗ₘ assocInv (P ⊗ S') S R') ≫ (𝟙 Z ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R'))

/-- The tensorators of `U_Z ⊗ (−)` collected along the prefix word: `U_Z ⊗ Φ ≅ (U_Z ⊗ C'_R) ⊙ (U_Z ⊗ (f₁ ⊗ 1)) ⊙ ⋯` (`wordSplitIso`). -/
def splitLeftGen : (𝟙 Z ⊗ₘ sPrefixGen cR cS eS M N) ≅ sSlotGen cR cS eS M N Z :=
  wordSplitIso (tensorLeft Z) (sPrefixWordGen cR cS eS M N)

/-- The tensorators collected along the moved prefix word. -/
def splitLeftGen' : (𝟙 Z ⊗ₘ sPrefixGen' cR cS eS M N) ≅ sSlotGen' cR cS eS M N Z :=
  wordSplitIso (tensorLeft Z) (sPrefixWordGen' cR cS eS M N)

end Words

section Blocks

variable {R R' S S' P P' : B} (cS : unitObj B ⟶ S ⊗ S') (eS : S' ⊗ S ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P) (Z : B)

/-- The slot lifts of `coevExtract`'s three cells after `C'_R`: `k2Gen` at `M`, `k3Gen` at `M` under `U_Z ⊗ (L•_R ⊗ U)`, `lunitInvTensor R R'`
(`coevSGen`'s first three cells without the factors before `U_Z ⊗ (M ⊗ U)` and without the tail). -/
def liftAGen :
    (𝟙 Z ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ (𝟙 Z ⊗ₘ (lunitInv S ⊗ₘ 𝟙 R')) ≫ (𝟙 Z ⊗ₘ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ≫ (𝟙 Z ⊗ₘ (assoc S S' S ⊗ₘ 𝟙 R')) ≫
        (𝟙 Z ⊗ₘ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 Z ⊗ₘ (runit S ⊗ₘ 𝟙 R')) ≫ (𝟙 Z ⊗ₘ (N ⊗ₘ 𝟙 R')) ⟶
      (𝟙 Z ⊗ₘ lunitInv (R ⊗ R')) ≫ (𝟙 Z ⊗ₘ assocInv (unitObj B) R R') ≫ (𝟙 Z ⊗ₘ ((cS ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R')) ≫
        (𝟙 Z ⊗ₘ ((𝟙 (S ⊗ S') ⊗ₘ M) ⊗ₘ 𝟙 R')) ≫ (𝟙 Z ⊗ₘ (assoc S S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 Z ⊗ₘ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫
        (𝟙 Z ⊗ₘ (runit S ⊗ₘ 𝟙 R')) ≫ (𝟙 Z ⊗ₘ (N ⊗ₘ 𝟙 R')) :=
  𝟙 _ ⊗≫ slotLift₂₂ Z (k2Gen R' M).hom ▷
      ((𝟙 Z ⊗ₘ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ≫ (𝟙 Z ⊗ₘ (assoc S S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 Z ⊗ₘ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫
        (𝟙 Z ⊗ₘ (runit S ⊗ₘ 𝟙 R')) ≫ (𝟙 Z ⊗ₘ (N ⊗ₘ 𝟙 R'))) ⊗≫
    (𝟙 Z ⊗ₘ (lunitInv R ⊗ₘ 𝟙 R')) ◁ (slotLift₂₂ Z (k3Gen cS M R').hom ▷
      ((𝟙 Z ⊗ₘ (assoc S S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 Z ⊗ₘ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 Z ⊗ₘ (runit S ⊗ₘ 𝟙 R')) ≫ (𝟙 Z ⊗ₘ (N ⊗ₘ 𝟙 R')))) ⊗≫
    slotLift₁₂ Z (lunitInvTensor R R').hom ▷
      ((𝟙 Z ⊗ₘ ((cS ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R')) ≫ (𝟙 Z ⊗ₘ ((𝟙 (S ⊗ S') ⊗ₘ M) ⊗ₘ 𝟙 R')) ≫ (𝟙 Z ⊗ₘ (assoc S S' S ⊗ₘ 𝟙 R')) ≫
        (𝟙 Z ⊗ₘ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 Z ⊗ₘ (runit S ⊗ₘ 𝟙 R')) ≫ (𝟙 Z ⊗ₘ (N ⊗ₘ 𝟙 R'))) ⊗≫ 𝟙 _

/-- The slot lift of `k6Gen C'_S R R'` (`coevSGen`'s fifth cell, inside the slot). -/
def liftB₂Gen :
    (𝟙 Z ⊗ₘ assocInv (unitObj B) R R') ≫ (𝟙 Z ⊗ₘ ((cS ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R')) ≫ (𝟙 Z ⊗ₘ ((𝟙 (S ⊗ S') ⊗ₘ M) ⊗ₘ 𝟙 R')) ≫
        (𝟙 Z ⊗ₘ (assoc S S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 Z ⊗ₘ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 Z ⊗ₘ (runit S ⊗ₘ 𝟙 R')) ≫ (𝟙 Z ⊗ₘ (N ⊗ₘ 𝟙 R')) ⟶
      (𝟙 Z ⊗ₘ (cS ⊗ₘ 𝟙 (R ⊗ R'))) ≫ (𝟙 Z ⊗ₘ assocInv (S ⊗ S') R R') ≫ (𝟙 Z ⊗ₘ ((𝟙 (S ⊗ S') ⊗ₘ M) ⊗ₘ 𝟙 R')) ≫
        (𝟙 Z ⊗ₘ (assoc S S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 Z ⊗ₘ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 Z ⊗ₘ (runit S ⊗ₘ 𝟙 R')) ≫ (𝟙 Z ⊗ₘ (N ⊗ₘ 𝟙 R')) :=
  𝟙 _ ⊗≫ slotLift₂₂ Z (k6Gen cS R R').hom ▷
      ((𝟙 Z ⊗ₘ ((𝟙 (S ⊗ S') ⊗ₘ M) ⊗ₘ 𝟙 R')) ≫ (𝟙 Z ⊗ₘ (assoc S S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 Z ⊗ₘ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫
        (𝟙 Z ⊗ₘ (runit S ⊗ₘ 𝟙 R')) ≫ (𝟙 Z ⊗ₘ (N ⊗ₘ 𝟙 R'))) ⊗≫ 𝟙 _

/-- The slot lifts of `k8Gen` at `M` and of the merge of the `S`-closing word (`coevSGen`'s seventh and eighth cells). -/
def liftB₃Gen :
    (𝟙 Z ⊗ₘ assocInv (S ⊗ S') R R') ≫ (𝟙 Z ⊗ₘ ((𝟙 (S ⊗ S') ⊗ₘ M) ⊗ₘ 𝟙 R')) ≫ (𝟙 Z ⊗ₘ (assoc S S' S ⊗ₘ 𝟙 R')) ≫
        (𝟙 Z ⊗ₘ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 Z ⊗ₘ (runit S ⊗ₘ 𝟙 R')) ≫ (𝟙 Z ⊗ₘ (N ⊗ₘ 𝟙 R')) ⟶
      (𝟙 Z ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ (𝟙 Z ⊗ₘ assocInv (S ⊗ S') S R') ≫ (𝟙 Z ⊗ₘ (blockCloseGen eS S ⊗ₘ 𝟙 R')) ≫
        (𝟙 Z ⊗ₘ (N ⊗ₘ 𝟙 R')) :=
  𝟙 _ ⊗≫ slotLift₂₂ Z (k8Gen (S ⊗ S') M R').hom ▷
      ((𝟙 Z ⊗ₘ (assoc S S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 Z ⊗ₘ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 Z ⊗ₘ (runit S ⊗ₘ 𝟙 R')) ≫ (𝟙 Z ⊗ₘ (N ⊗ₘ 𝟙 R'))) ⊗≫
    (𝟙 Z ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ◁ ((𝟙 Z ⊗ₘ assocInv (S ⊗ S') S R') ◁
      (slotLift₃₁ Z (tensorRightComp₃ (assoc S S' S) (𝟙 S ⊗ₘ eS) (runit S) R').hom ▷ (𝟙 Z ⊗ₘ (N ⊗ₘ 𝟙 R'))))

/-- The slot lifts of `boxNGen`'s cells: the split of the `S`-closing word, `k9Gen`–`k12Gen` at `N`, the join, the merge at the carried `P`. -/
def liftB₄Gen :
    (𝟙 Z ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ (𝟙 Z ⊗ₘ assocInv (S ⊗ S') S R') ≫ (𝟙 Z ⊗ₘ (blockCloseGen eS S ⊗ₘ 𝟙 R')) ≫
        (𝟙 Z ⊗ₘ (N ⊗ₘ 𝟙 R')) ⟶
      (𝟙 Z ⊗ₘ ((N ⊗ₘ 𝟙 S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ (𝟙 Z ⊗ₘ assocInv (P ⊗ S') S R') ≫ (𝟙 Z ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R')) :=
  (𝟙 Z ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ◁ ((𝟙 Z ⊗ₘ assocInv (S ⊗ S') S R') ◁
      (slotLift₁₃ Z (tensorRightComp₃ (assoc S S' S) (𝟙 S ⊗ₘ eS) (runit S) R').inv ▷ (𝟙 Z ⊗ₘ (N ⊗ₘ 𝟙 R')))) ⊗≫
    (𝟙 Z ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ◁ ((𝟙 Z ⊗ₘ assocInv (S ⊗ S') S R') ◁ ((𝟙 Z ⊗ₘ (assoc S S' S ⊗ₘ 𝟙 R')) ◁
      ((𝟙 Z ⊗ₘ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) ◁ slotLift₂₂ Z (k9Gen N R').hom))) ⊗≫
    (𝟙 Z ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ◁ ((𝟙 Z ⊗ₘ assocInv (S ⊗ S') S R') ◁ ((𝟙 Z ⊗ₘ (assoc S S' S ⊗ₘ 𝟙 R')) ◁
      (slotLift₂₂ Z (k10Gen eS N R').hom ▷ (𝟙 Z ⊗ₘ (runit P ⊗ₘ 𝟙 R'))))) ⊗≫
    (𝟙 Z ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ◁ ((𝟙 Z ⊗ₘ assocInv (S ⊗ S') S R') ◁
      (slotLift₂₂ Z (k11Gen S' S N R').hom ▷ ((𝟙 Z ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 Z ⊗ₘ (runit P ⊗ₘ 𝟙 R'))))) ⊗≫
    (𝟙 Z ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ◁ (slotLift₂₂ Z (k12Gen S' S N R').hom ▷
      ((𝟙 Z ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 Z ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 Z ⊗ₘ (runit P ⊗ₘ 𝟙 R')))) ⊗≫
    slotLift₂₁ Z (unitBlockMerge (N ⊗ₘ 𝟙 S') (M ⊗ₘ 𝟙 R')).hom ▷
      ((𝟙 Z ⊗ₘ assocInv (P ⊗ S') S R') ≫ (𝟙 Z ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 Z ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫
        (𝟙 Z ⊗ₘ (runit P ⊗ₘ 𝟙 R'))) ⊗≫
    (𝟙 Z ⊗ₘ ((N ⊗ₘ 𝟙 S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ◁ ((𝟙 Z ⊗ₘ assocInv (P ⊗ S') S R') ◁
      slotLift₃₁ Z (tensorRightComp₃ (assoc P S' S) (𝟙 P ⊗ₘ eS) (runit P) R').hom)

end Blocks

section Lift

variable {R R' S S' P P' V : B} (cR : unitObj B ⟶ R ⊗ R') (cS : unitObj B ⟶ S ⊗ S') (cP : unitObj B ⟶ P ⊗ P')
  (eS : S' ⊗ S ⟶ unitObj B) (eP : P' ⊗ P ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P) (tail : P ⊗ R' ⟶ V)

/-- The `P`-closing word of `splitWordGen`, split, with the tail: what follows `a•_{P⊗P',P,R'}` in `coevPGen`'s target. -/
abbrev pCloseTailGen : (P ⊗ P') ⊗ (P ⊗ R') ⟶ V :=
  assocInv (P ⊗ P') P R' ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail

/-- The merge of the `P`-closing word behind `a•` (`coevSGen`'s last cell, `slotOutGen`'s last cell), as a cell on `pCloseTailGen`. -/
def pTailMergeGen : pCloseTailGen eP tail ⟶ assocInv (P ⊗ P') P R' ≫ (blockCloseGen eP P ⊗ₘ 𝟙 R') ≫ tail :=
  𝟙 _ ⊗≫ assocInv (P ⊗ P') P R' ◁ ((tensorRightComp₃ (assoc P P' P) (𝟙 P ⊗ₘ eP) (runit P) R').hom ▷ tail)

/-- `coevPGen`'s target merged into the slot form `L•_I ⊙ (C'_P ⊗ U_I) ⊙ (U_{P⊗P'} ⊗ Φ) ⊙ a• ⊙ (closing of P) ⊙ tail`: `blockUnitMerge⁻¹`
splits `C'_P ⊗ C'_R`, the collected tensorators `splitLeftGen⁻¹` merge the eight slot factors. -/
def slotMergeGen :
    lunitInv (unitObj B) ≫ (cP ⊗ₘ cR) ≫ (𝟙 (P ⊗ P') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (lunitInv S ⊗ₘ 𝟙 R')) ≫
        (𝟙 (P ⊗ P') ⊗ₘ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (assoc S S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫
        (𝟙 (P ⊗ P') ⊗ₘ (runit S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 R')) ≫ pCloseTailGen eP tail ≅
      lunitInv (unitObj B) ≫ (cP ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (P ⊗ P') ⊗ₘ sPrefixGen cR cS eS M N) ≫ pCloseTailGen eP tail :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (blockUnitMerge cP cR).symm
      ((𝟙 (P ⊗ P') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (lunitInv S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ≫
        (𝟙 (P ⊗ P') ⊗ₘ (assoc S S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (runit S ⊗ₘ 𝟙 R')) ≫
        (𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 R')) ≫ pCloseTailGen eP tail)) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (cP ⊗ₘ 𝟙 (unitObj B))
      (whiskerRightIso (splitLeftGen cR cS eS M N (P ⊗ P')).symm (pCloseTailGen eP tail))) ≪⊗≫
    Iso.refl _

/-- From the slot form at the moved prefix to `boxNGen`'s target (`boxNWordGen`): the collected tensorators `splitLeftGen'` split
`U_{P⊗P'} ⊗ Φ'`, `blockInterchange⁻¹` moves `L•_I` out of the slot, `blockUnitMerge` merges `C'_P ⊗ (C'_S ⊗ C'_R)`, and the `P`-closing word
is merged (`tensorRightComp₃`, `coevSGen`'s last cell). -/
def slotOutGen :
    lunitInv (unitObj B) ≫ (cP ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (P ⊗ P') ⊗ₘ sPrefixGen' cR cS eS M N) ≫ pCloseTailGen eP tail ≅
      boxNWordGen cR cS cP eS eP M N tail :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (cP ⊗ₘ 𝟙 (unitObj B))
      (whiskerRightIso (splitLeftGen' cR cS eS M N (P ⊗ P')) (pCloseTailGen eP tail))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (blockInterchange cP (lunitInv (unitObj B))).symm
      ((𝟙 (P ⊗ P') ⊗ₘ (cS ⊗ₘ cR)) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((N ⊗ₘ 𝟙 S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ assocInv (P ⊗ S') S R') ≫
        (𝟙 (P ⊗ P') ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R')) ≫ pCloseTailGen eP tail)) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))
      (whiskerRightIso (blockUnitMerge cP (cS ⊗ₘ cR))
        ((𝟙 (P ⊗ P') ⊗ₘ ((N ⊗ₘ 𝟙 S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ assocInv (P ⊗ S') S R') ≫
          (𝟙 (P ⊗ P') ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R')) ≫ pCloseTailGen eP tail))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))
      (whiskerLeftIso (cP ⊗ₘ (cS ⊗ₘ cR)) (whiskerLeftIso (𝟙 (P ⊗ P') ⊗ₘ ((N ⊗ₘ 𝟙 S') ⊗ₘ (M ⊗ₘ 𝟙 R')))
        (whiskerLeftIso (𝟙 (P ⊗ P') ⊗ₘ assocInv (P ⊗ S') S R') (whiskerLeftIso (𝟙 (P ⊗ P') ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R'))
          (whiskerLeftIso (assocInv (P ⊗ P') P R')
            (whiskerRightIso (tensorRightComp₃ (assoc P P' P) (𝟙 P ⊗ₘ eP) (runit P) R') tail))))))) ≪⊗≫
    Iso.refl _

set_option backward.isDefEq.respectTransparency false in
/-- **The lift of `sLevelGen` into the slot `U_Z ⊗ (−)`**: between the collected tensorators, `⊗.map₂ (𝟙, sLevelGen)` is the slot walk of
`slotFrame_eq_merged` with the blocks `liftAGen`, `liftB₂Gen`, `liftB₃Gen`, `liftB₄Gen` and the cells k5, `unitBlockMerge C'_S C'_R`
(`sLevelGen_hom_rn`, then `map₂_lwhisker`/`map₂_rwhisker` block by block, the tensorators of consecutive blocks cancelling). -/
theorem lift_sLevelGen (Z : B) :
    (splitLeftGen cR cS eS M N Z).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (sLevelGen cR cS eS M N).hom) ≫
        (splitLeftGen' cR cS eS M N Z).hom =
      slotWalk (lunitInvNaturalityWeak cR).hom (unitBlockMerge cS cR).hom (liftAGen cS eS M N Z) (liftB₂Gen cS eS M N Z)
        (liftB₃Gen eS M N Z) (liftB₄Gen eS M N Z) := by
  rw [← tensorLeft_map₂, sLevelGen_hom_rn]
  dsimp only [splitLeftGen, splitLeftGen', sPrefixWordGen, sPrefixWordGen', sLevelWalkGen, sWalkAGen, sWalkCGen]
  simp only [PrelaxFunctor.map₂_comp, map₂_lwhisker, map₂_rwhisker, Category.assoc]
  dsimp only [rcons]
  simp only [Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  dsimp only [wordSplitRcons, rcons, wordSplit, wordSplitIso, Word.map, Word.eval, tensorLeft_map, tensorLeft_obj, cell₂₂, cell₁₂,
    cell₂₁, cell₃₁, cell₁₃]
  simp only [tensorLeft_mapComp_eq, tensorLeft_map₂, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id,
    whiskerLeft_id, id_whiskerRight, Category.assoc]
  simp only [slotWalk, liftAGen, liftB₂Gen, liftB₃Gen, liftB₄Gen, slotLift₂₂, slotLift₁₂, slotLift₂₁, slotLift₃₁, slotLift₁₃,
    tensorLeftComp₃, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
  bicategory

/-- **(B2) `coevSGen ⊙ boxNGen` is the slot lift of `sLevelGen`**: the two level cells of the canonical opening equal `coevPGen`'s target merged into
the slot form (`slotMergeGen`), the image `⊗.map₂ (𝟙, sLevelGen)` of the `S`-level cell under `U_{P⊗P'} ⊗ (−)` (whiskered under
`L•_I ⊙ (C'_P ⊗ U_I)`, with `a•`, the closing of `P` and the tail behind), and the bookkeeping `slotOutGen` back to `boxNWordGen`. -/
theorem coevSGen_boxNGen_eq_lift :
    coevSGen cR cS cP eS eP M N tail ≪≫ boxNGen cR cS cP eS eP M N tail =
      slotMergeGen cR cS cP eS eP M N tail ≪≫
        whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (cP ⊗ₘ 𝟙 (unitObj B))
          (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (P ⊗ P'))) (sLevelGen cR cS eS M N)))
            (pCloseTailGen eP tail))) ≪≫
        slotOutGen cR cS cP eS eP M N tail := by
  ext
  have hR : (slotMergeGen cR cS cP eS eP M N tail ≪≫
        whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (cP ⊗ₘ 𝟙 (unitObj B))
          (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (P ⊗ P'))) (sLevelGen cR cS eS M N)))
            (pCloseTailGen eP tail))) ≪≫
        slotOutGen cR cS cP eS eP M N tail).hom =
      𝟙 _ ⊗≫ lunitInv (unitObj B) ◁
        ((blockUnitMerge cP cR).inv ▷
            (((𝟙 (P ⊗ P') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (lunitInv S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ≫
              (𝟙 (P ⊗ P') ⊗ₘ (assoc S S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (runit S ⊗ₘ 𝟙 R')) ≫
              (𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 R'))) ≫ pCloseTailGen eP tail) ⊗≫
          (cP ⊗ₘ 𝟙 (unitObj B)) ◁
            (((splitLeftGen cR cS eS M N (P ⊗ P')).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 (P ⊗ P')) ×ₘ (sLevelGen cR cS eS M N).hom) ≫
              (splitLeftGen' cR cS eS M N (P ⊗ P')).hom) ▷ pCloseTailGen eP tail) ⊗≫
          (blockInterchange cP (lunitInv (unitObj B))).inv ▷
            ((𝟙 (P ⊗ P') ⊗ₘ (cS ⊗ₘ cR)) ≫ ((𝟙 (P ⊗ P') ⊗ₘ ((N ⊗ₘ 𝟙 S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ assocInv (P ⊗ S') S R') ≫
              (𝟙 (P ⊗ P') ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R'))) ≫ pCloseTailGen eP tail) ⊗≫
          (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ ((blockUnitMerge cP (cS ⊗ₘ cR)).hom ▷
            (((𝟙 (P ⊗ P') ⊗ₘ ((N ⊗ₘ 𝟙 S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ assocInv (P ⊗ S') S R') ≫
              (𝟙 (P ⊗ P') ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R'))) ≫ pCloseTailGen eP tail)) ⊗≫
          (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ ((cP ⊗ₘ (cS ⊗ₘ cR)) ◁
            (((𝟙 (P ⊗ P') ⊗ₘ ((N ⊗ₘ 𝟙 S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ assocInv (P ⊗ S') S R') ≫
              (𝟙 (P ⊗ P') ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R'))) ◁ pTailMergeGen eP tail))) ⊗≫ 𝟙 _ := by
    simp only [slotMergeGen, slotOutGen, pTailMergeGen, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Category.id_comp, Category.comp_id, Category.assoc]
    bicategory
  rw [hR, lift_sLevelGen, ← slotFrame_eq_merged]
  simp only [coevSGen, boxNGen, liftAGen, liftB₂Gen, liftB₃Gen, liftB₄Gen, pTailMergeGen, mergedK5, mergedUBM, slotLift₂₂, slotLift₁₂,
    slotLift₂₁, slotLift₃₁, slotLift₁₃, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Category.id_comp, Category.comp_id, Category.assoc]
  bicategory

end Lift

end Cattrace.MonoidalBicategory
