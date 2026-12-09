import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoev

/-!
# Sorting the bottom opening: the generic `boxMoveQ` (`boxQGen`) and the level word W3 with free letters

DAG node `lem_three_block_openings_sort_bot_levels` (G2 hand bc; PLAN.md §7.2 (i)). On lv's base `SortBotLevelsCoevGen` (letters `cR cS cP eS eP M N`),
with `Q : P ⟶ R` explicit and `tail' : R ⊗ R' ⟶ V` for the rest after `Q` (so lv's `tail = (Q ⊗ₘ 𝟙 R') ≫ tail'`): `boxWordGen` = `Lower.boxWord` with free letters
and `boxQGen : boxNWordGen … ((Q ⊗ₘ 𝟙 R') ≫ tail') ≅ boxWordGen …` = `LowerLevels.boxMoveQ`'s text with the letters free — the `P`-closing split, `k9Gen Q R'`,
`k10Gen eP Q R'`, `k11Gen P' P Q R'`, `k12Gen P' P Q R'`, the two `blockInterchange`s past the slot's `S`-closing, the join `unitBlockMerge (Q⊗1) ((N⊗1)⊗(M⊗1))`,
the `P`-closing merged at `R`. The instance bridges `boxWord_eq_gen`, `boxMoveQ_eq_gen` are `rfl` (as lv's `boxMoveN_eq_gen`). Over `[MonoidalBicategoryWeak B]`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Gen

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]
variable {R R' S S' P P' V : B} (cR : unitObj B ⟶ R ⊗ R') (cS : unitObj B ⟶ S ⊗ S') (cP : unitObj B ⟶ P ⊗ P')
  (eS : S' ⊗ S ⟶ unitObj B) (eP : P' ⊗ P ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R) (tail' : R ⊗ R' ⟶ V)

/-- The level word W3 (`Lower.boxWord` = `levelPrefix ⊙ closingWord`) with free letters: the boxes joined, the `S`-closing in the slot `U_{Bx} ⊗ (−)` at `P`,
the `P`-closing at `R`, then `tail'` (`b_{R,R'} ⊙ E'_R` at the instance). -/
abbrev boxWordGen : unitObj B ⟶ V :=
  lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (cP ⊗ₘ (cS ⊗ₘ cR)) ≫
    ((Q ⊗ₘ 𝟙 P') ⊗ₘ ((N ⊗ₘ 𝟙 S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ (𝟙 (R ⊗ P') ⊗ₘ assocInv (P ⊗ S') S R') ≫
    (𝟙 (R ⊗ P') ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R')) ≫ assocInv (R ⊗ P') P R' ≫ (blockCloseGen eP R ⊗ₘ 𝟙 R') ≫ tail'

/-- `LowerLevels.boxMoveQ` with free letters (CELL_ORDER §2b): the `P`-closing split, `Q` past it and past `a•_{PP',P,R'}` (`k9Gen`–`k12Gen`), the passive block
`(Q ⊗ U_{P'}) ⊗ U` back past the two `S`-closing slot factors (`blockInterchange` ×2), the join, the `P`-closing merged at `R`. -/
def boxQGen : boxNWordGen cR cS cP eS eP M N ((Q ⊗ₘ 𝟙 R') ≫ tail') ≅ boxWordGen cR cS cP eS eP M N Q tail' :=
  Iso.refl _ ≪⊗≫
    
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((cP ⊗ₘ (cS ⊗ₘ cR))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ ((N ⊗ₘ 𝟙 S') ⊗ₘ (M ⊗ₘ 𝟙 R')))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ assocInv (P ⊗ S') S R')) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R'))) (whiskerLeftIso (assocInv (P ⊗ P') P R') (whiskerRightIso ((tensorRightComp₃ (assoc P P' P) (𝟙 P ⊗ₘ eP) (runit P) R').symm) ((Q ⊗ₘ 𝟙 R') ≫ tail')))))))) ≪⊗≫
    
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((cP ⊗ₘ (cS ⊗ₘ cR))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ ((N ⊗ₘ 𝟙 S') ⊗ₘ (M ⊗ₘ 𝟙 R')))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ assocInv (P ⊗ S') S R')) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R'))) (whiskerLeftIso (assocInv (P ⊗ P') P R') (whiskerLeftIso ((assoc P P' P ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R')) (whiskerRightIso (k9Gen Q R') (tail')))))))))) ≪⊗≫
    
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((cP ⊗ₘ (cS ⊗ₘ cR))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ ((N ⊗ₘ 𝟙 S') ⊗ₘ (M ⊗ₘ 𝟙 R')))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ assocInv (P ⊗ S') S R')) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R'))) (whiskerLeftIso (assocInv (P ⊗ P') P R') (whiskerLeftIso ((assoc P P' P ⊗ₘ 𝟙 R')) (whiskerRightIso (k10Gen eP Q R') ((runit R ⊗ₘ 𝟙 R') ≫ tail'))))))))) ≪⊗≫
    
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((cP ⊗ₘ (cS ⊗ₘ cR))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ ((N ⊗ₘ 𝟙 S') ⊗ₘ (M ⊗ₘ 𝟙 R')))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ assocInv (P ⊗ S') S R')) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R'))) (whiskerLeftIso (assocInv (P ⊗ P') P R') (whiskerRightIso (k11Gen P' P Q R') (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail')))))))) ≪⊗≫
    
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((cP ⊗ₘ (cS ⊗ₘ cR))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ ((N ⊗ₘ 𝟙 S') ⊗ₘ (M ⊗ₘ 𝟙 R')))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ assocInv (P ⊗ S') S R')) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R'))) (whiskerRightIso (k12Gen P' P Q R') ((assoc R P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail'))))))) ≪⊗≫
    
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((cP ⊗ₘ (cS ⊗ₘ cR))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ ((N ⊗ₘ 𝟙 S') ⊗ₘ (M ⊗ₘ 𝟙 R')))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ assocInv (P ⊗ S') S R')) (whiskerRightIso (blockInterchange (Q ⊗ₘ 𝟙 P') (blockCloseGen eS P ⊗ₘ 𝟙 R')) (assocInv (R ⊗ P') P R' ≫ (assoc R P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail')))))) ≪⊗≫
    
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((cP ⊗ₘ (cS ⊗ₘ cR))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ ((N ⊗ₘ 𝟙 S') ⊗ₘ (M ⊗ₘ 𝟙 R')))) (whiskerRightIso (blockInterchange (Q ⊗ₘ 𝟙 P') (assocInv (P ⊗ S') S R')) ((𝟙 (R ⊗ P') ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R')) ≫ assocInv (R ⊗ P') P R' ≫ (assoc R P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail'))))) ≪⊗≫
    
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((cP ⊗ₘ (cS ⊗ₘ cR))) (whiskerRightIso (unitBlockMerge (Q ⊗ₘ 𝟙 P') ((N ⊗ₘ 𝟙 S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ((𝟙 (R ⊗ P') ⊗ₘ assocInv (P ⊗ S') S R') ≫ (𝟙 (R ⊗ P') ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R')) ≫ assocInv (R ⊗ P') P R' ≫ (assoc R P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail')))) ≪⊗≫
    
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((cP ⊗ₘ (cS ⊗ₘ cR))) (whiskerLeftIso (((Q ⊗ₘ 𝟙 P') ⊗ₘ ((N ⊗ₘ 𝟙 S') ⊗ₘ (M ⊗ₘ 𝟙 R')))) (whiskerLeftIso ((𝟙 (R ⊗ P') ⊗ₘ assocInv (P ⊗ S') S R')) (whiskerLeftIso ((𝟙 (R ⊗ P') ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R'))) (whiskerLeftIso (assocInv (R ⊗ P') P R') (whiskerRightIso (tensorRightComp₃ (assoc R P' P) (𝟙 R ⊗ₘ eP) (runit R) R') (tail')))))))) ≪⊗≫
    Iso.refl _
end Gen

end Cattrace.MonoidalBicategory

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

theorem boxWord_eq_gen :
    boxWord dR dS dP M N Q = boxWordGen dR.coev dS.coev dP.coev dS.ev dP.ev M N Q (braid R dR.dual ≫ dR.ev) := rfl

theorem boxMoveQ_eq_gen :
    boxMoveQ dR dS dP M N Q = boxQGen dR.coev dS.coev dP.coev dS.ev dP.ev M N Q (braid R dR.dual ≫ dR.ev) := rfl

end Cattrace.ShadowDatum
