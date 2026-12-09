import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesTail

/-!
# The Boxes identity (H-C), part 8: hb's `qhalfGen` after (C2)

DAG node `lem_three_block_openings_sort_bot_levels_boxes` (G2 hand rj). `qhalfSuffixGen` (hb's `qhalfGen` with the four outer whiskers
stripped, `qhalfGen_eq`), and `qhalfSuffixGen_hom_eq`: its cells after `rowsToLetters` and `closingTail` — `Q` passes the `P`-closing at `R'`,
the merge at `R'`, the carried closing passes `(Q ⊗ 1) ⊗ 1` and then `blockCloseGen eP R`, then (γ₄).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section Gen

variable {R R' S S' P P' V : B} (cR : unitObj B ⟶ R ⊗ R') (cS : unitObj B ⟶ S ⊗ S') (cP : unitObj B ⟶ P ⊗ P')
  (eS : S' ⊗ S ⟶ unitObj B) (eP : P' ⊗ P ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R) (tail' : R ⊗ R' ⟶ V)

/-- `qhalfGen` with the four outer whiskers (`L•_I`, `L•_I ⊗ U`, `(cP ⊗ cS) ⊗ cR`, the left-nested box) stripped: the cells (α), (γ) and the
`f'` re-merge of BOXES_WORDS.md §1 as one isomorphism on the suffix after the box — `(a•_{PP',P,S'} ⊗ U_{Bz}) ⊙ carriedCloseGen ((P ⊗ P') ⊗ P) ⊙
a_P ⊙ (U ⊗ E'_P) ⊙ R_P ⊙ Q ⊙ tail' ≅ (((Q ⊗ 1_{P'}) ⊗ U_{By}) ⊗ U_{Bz}) ⊙ (a•_{Bx,P,S'} ⊗ U_{Bz}) ⊙ ((f' ⊗ 1_{S'}) ⊗ U_{Bz}) ⊙ carriedCloseGen R ⊙ tail'`
(the text of `SortBotLevelsQhalf.qhalfGen`, stripped; `qhalfGen_eq` identifies them). -/
def qhalfSuffixGen :
    (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫
        ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫
        (runit P ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R') ≫ tail' ≅
      (((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 (P ⊗ S')) ⊗ₘ 𝟙 (S ⊗ R')) ≫ (assocInv (R ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫
        ((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫
        (runit R ⊗ₘ 𝟙 R') ≫ tail' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R') (whiskerLeftIso ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R')) (whiskerRightIso (k9Gen (assoc P P' P) R') (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R') ≫ tail'))))) ≪⊗≫
    whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R') (whiskerLeftIso ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((((assoc P P' P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R')) (whiskerRightIso (k9Gen (𝟙 P ⊗ₘ eP) R') (((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R') ≫ tail')))))) ≪⊗≫
    whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R') (whiskerLeftIso ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((((assoc P P' P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R')) (whiskerRightIso (k9Gen (runit P) R') ((Q ⊗ₘ 𝟙 R') ≫ tail'))))))) ≪⊗≫
    whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R') (whiskerLeftIso ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((((assoc P P' P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((((runit P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R')) (whiskerRightIso (k9Gen (Q) R') (tail')))))))) ≪⊗≫
    whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R') (whiskerLeftIso ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (k10Gen eS (assoc P P' P) R') ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (((runit P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail')))) ≪⊗≫
    whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R') (whiskerLeftIso ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso ((((assoc P P' P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R')) (whiskerRightIso (k10Gen eS (𝟙 P ⊗ₘ eP) R') ((((runit P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail'))))) ≪⊗≫
    whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R') (whiskerLeftIso ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso ((((assoc P P' P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R')) (whiskerRightIso (k10Gen eS (runit P) R') (((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail')))))) ≪⊗≫
    whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R') (whiskerLeftIso ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso ((((assoc P P' P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((((runit P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R')) (whiskerRightIso (k10Gen eS (Q) R') ((runit R ⊗ₘ 𝟙 R') ≫ tail'))))))) ≪⊗≫
    whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R') (whiskerRightIso (k11Gen S' S (assoc P P' P) R') ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ≫ (((runit P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ≫ ((Q ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail'))) ≪⊗≫
    whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R') (whiskerLeftIso (((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerRightIso (k11Gen S' S (𝟙 P ⊗ₘ eP) R') ((((runit P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ≫ ((Q ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail')))) ≪⊗≫
    whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R') (whiskerLeftIso (((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerRightIso (k11Gen S' S (runit P) R') (((Q ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail'))))) ≪⊗≫
    whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R') (whiskerLeftIso (((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerRightIso (k11Gen S' S (Q) R') (((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail')))))) ≪⊗≫
    whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerRightIso (k12Gen S' S (assoc P P' P) R') (((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ ((((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail')) ≪⊗≫
    whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerRightIso (k12Gen S' S (𝟙 P ⊗ₘ eP) R') (((((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail'))) ≪⊗≫
    whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerRightIso (k12Gen S' S (runit P) R') ((((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail')))) ≪⊗≫
    whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso ((((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerRightIso (k12Gen S' S (Q) R') ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail'))))) ≪⊗≫
    whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerRightIso (tensorRightComp (runit P ⊗ₘ 𝟙 S') (Q ⊗ₘ 𝟙 S') (S ⊗ R') ≪≫ (tensorFun B).map₂Iso (Iso.prod (k9Gen Q S') (Iso.refl (𝟙 (S ⊗ R')))) ≪≫ (tensorRightComp ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 S') (runit R ⊗ₘ 𝟙 S') (S ⊗ R')).symm) (assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail')))) ≪⊗≫
    whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerRightIso (tensorRightComp ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 S') (S ⊗ R') ≪≫ (tensorFun B).map₂Iso (Iso.prod (k10Gen eP Q S') (Iso.refl (𝟙 (S ⊗ R')))) ≪≫ (tensorRightComp ((Q ⊗ₘ 𝟙 (P' ⊗ P)) ⊗ₘ 𝟙 S') ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') (S ⊗ R')).symm) (((runit R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail'))) ≪⊗≫
    whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerRightIso (tensorRightComp (assoc P P' P ⊗ₘ 𝟙 S') ((Q ⊗ₘ 𝟙 (P' ⊗ P)) ⊗ₘ 𝟙 S') (S ⊗ R') ≪≫ (tensorFun B).map₂Iso (Iso.prod (k11Gen P' P Q S') (Iso.refl (𝟙 (S ⊗ R')))) ≪≫ (tensorRightComp (((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') (assoc R P' P ⊗ₘ 𝟙 S') (S ⊗ R')).symm) ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((runit R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail')) ≪⊗≫
    whiskerRightIso (tensorRightComp (assocInv (P ⊗ P') P S') (((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') (S ⊗ R') ≪≫ (tensorFun B).map₂Iso (Iso.prod (k12Gen P' P Q S') (Iso.refl (𝟙 (S ⊗ R')))) ≪≫ (tensorRightComp ((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 (P ⊗ S')) (assocInv (R ⊗ P') P S') (S ⊗ R')).symm) (((assoc R P' P ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((runit R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail') ≪⊗≫
    whiskerLeftIso ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 (P ⊗ S')) ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso ((assocInv (R ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerRightIso (tensorRightComp₃ (assoc R P' P ⊗ₘ 𝟙 S') ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') (runit R ⊗ₘ 𝟙 S') (S ⊗ R') ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorRightComp₃ (assoc R P' P) (𝟙 R ⊗ₘ eP) (runit R) S') (Iso.refl (𝟙 (S ⊗ R'))))) (assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1600000 in
/-- `qhalfGen` is `qhalfSuffixGen` under the four outer whiskers, then the join `joinLeftNested (Q ⊗ 1) (N ⊗ 1) (M ⊗ 1)` ((δ), by definition). -/
theorem qhalfGen_eq :
    qhalfGen cR cS cP eS eP M N Q tail' =
      Iso.refl _ ≪⊗≫
        whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((cP ⊗ₘ cS) ⊗ₘ cR)
          (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R')) (qhalfSuffixGen eS eP Q tail')))) ≪⊗≫
        whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((cP ⊗ₘ cS) ⊗ₘ cR)
          (whiskerRightIso (joinLeftNested (Q ⊗ₘ 𝟙 P') (N ⊗ₘ 𝟙 S') (M ⊗ₘ 𝟙 R')) ((assocInv (R ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail')))) ≪⊗≫
        Iso.refl _ := by
  ext
  simp only [qhalfGen, qhalfSuffixGen, joinLeftNested, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp, Category.comp_id]
  bicategory
/-- `k12Gen` is `k6Gen` at the letter `f ⊗ U_{A'}` (by definition). -/
theorem k12Gen_eq_k6Gen (A' A : B) {X Y : B} (f : X ⟶ Y) (W : B) : k12Gen A' A f W = k6Gen (f ⊗ₘ 𝟙 A') A W := rfl

set_option maxHeartbeats 3200000 in
/-- `qhalfSuffixGen` in cells, with (C2) applied: hb's (α) cells row by row are `rowsToLetters`'s letterwise `closingPass`, (γ₁)–(γ₃) and the
merge then `closingTail`; (γ₄) (the lift of `k12Gen P' P Q S' = k6Gen (Q ⊗ 1) P S'`) passes the merge. The result: `Q` passes the `P`-closing
at `R'` (`k9Gen`–`k11Gen` as lifts), the merge at `R'`, the closing passes `(Q ⊗ 1) ⊗ 1` and then `blockCloseGen eP R`, then (γ₄). -/
theorem qhalfSuffixGen_hom_eq :
    (qhalfSuffixGen eS eP Q tail').hom =
    𝟙 ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R') ≫ tail') ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (runitNat Q).symm R').hom ▷ (tail'))))) ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (blockInterchange Q eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R') ≫ tail')))) ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ ((rightStrandLift (whiskerLeftIso (assoc P P' P) (tensorIdRight Q P' P).symm ≪≫ (assocNat Q (𝟙 P') (𝟙 P)).symm) R').hom ▷ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R') ≫ tail'))) ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ◁ ((tensorRightComp₃ ((assoc R P' P)) (𝟙 R ⊗ₘ eP) ((runit R)) R').hom ▷ (tail')))) ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS ((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) R').hom ▷ ((((assoc R P' P) ≫ (𝟙 R ⊗ₘ eP) ≫ (runit R)) ⊗ₘ 𝟙 R') ≫ tail')) ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ (((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (blockCloseGen eP R) R').hom ▷ (tail'))) ⊗≫
      (rightStrandLift (k6Gen (Q ⊗ₘ 𝟙 P') P S') (S ⊗ R')).hom ▷ (((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R' ≫ tail') ⊗≫
      𝟙 ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 (P ⊗ S')) ⊗ₘ 𝟙 (S ⊗ R')) ≫ (assocInv (R ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail') := by
  simp only [qhalfSuffixGen, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Category.id_comp, Category.comp_id]
  rw [← rightStrandLift_hom (k9Gen Q S') (S ⊗ R'), ← rightStrandLift_hom (k10Gen eP Q S') (S ⊗ R'),
    ← rightStrandLift_hom (k11Gen P' P Q S') (S ⊗ R'), ← rightStrandLift_hom (k12Gen P' P Q S') (S ⊗ R'),
    k9Gen_eq_lift Q S', k10Gen_eq_lift eP Q S', k11Gen_eq_lift P' P Q S', k12Gen_eq_k6Gen P' P Q S']
  calc _ = 𝟙 ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R') ≫ tail') ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((𝟙 (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ◁ ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ (((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ◁ ((k9Gen ((assoc P P' P)) R').hom ▷ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R'))))) ⊗≫
      assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ◁ ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ (((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ◁ ((((assoc P P' P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ◁ ((k9Gen ((𝟙 P ⊗ₘ eP)) R').hom ▷ (((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')))))) ⊗≫
      assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ◁ ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ (((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ◁ ((((assoc P P' P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ◁ ((k9Gen ((runit P)) R').hom ▷ ((Q ⊗ₘ 𝟙 R'))))))) ⊗≫
      assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ◁ ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ (((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ◁ ((((assoc P P' P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ◁ ((((runit P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ◁ ((k9Gen (Q) R').hom)))))) ⊗≫
      assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ◁ ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ ((k10Gen eS ((assoc P P' P)) R').hom ▷ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (((runit P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit (R) ⊗ₘ 𝟙 R')))) ⊗≫
      assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ◁ ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ ((((assoc P P' P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ◁ ((k10Gen eS ((𝟙 P ⊗ₘ eP)) R').hom ▷ ((((runit P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit (R) ⊗ₘ 𝟙 R'))))) ⊗≫
      assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ◁ ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ ((((assoc P P' P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ◁ ((k10Gen eS ((runit P)) R').hom ▷ (((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit (R) ⊗ₘ 𝟙 R')))))) ⊗≫
      assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ◁ ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ ((((assoc P P' P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ◁ ((((runit P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ◁ ((k10Gen eS (Q) R').hom ▷ ((runit (R) ⊗ₘ 𝟙 R'))))))) ⊗≫
      assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ◁ ((k11Gen S' S ((assoc P P' P)) R').hom ▷ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ≫ (((runit P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ≫ ((Q ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (R) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (R) ⊗ₘ 𝟙 R'))) ⊗≫
      assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ◁ (((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ ((k11Gen S' S ((𝟙 P ⊗ₘ eP)) R').hom ▷ ((((runit P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ≫ ((Q ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (R) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (R) ⊗ₘ 𝟙 R')))) ⊗≫
      assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ◁ (((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ (((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ ((k11Gen S' S ((runit P)) R').hom ▷ (((Q ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (R) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (R) ⊗ₘ 𝟙 R'))))) ⊗≫
      assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ◁ (((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ (((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ (((((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ ((k11Gen S' S (Q) R').hom ▷ (((𝟙 (R) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (R) ⊗ₘ 𝟙 R')))))) ⊗≫
      (k12Gen S' S ((assoc P P' P)) R').hom ▷ (((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ ((((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc (R) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (R) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (R) ⊗ₘ 𝟙 R')) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((k12Gen S' S ((𝟙 P ⊗ₘ eP)) R').hom ▷ (((((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc (R) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (R) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (R) ⊗ₘ 𝟙 R'))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((k12Gen S' S ((runit P)) R').hom ▷ ((((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc (R) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (R) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (R) ⊗ₘ 𝟙 R')))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((k12Gen S' S (Q) R').hom ▷ ((assoc (R) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (R) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (R) ⊗ₘ 𝟙 R'))))) ⊗≫
      𝟙 (((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) ≫ carriedCloseGen eS R R')) ▷ (tail')) ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((rightStrandLift (rightStrandLift (runitNat Q).symm S') (S ⊗ R')).hom ▷ (carriedCloseGen eS R R' ≫ tail')))) ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((rightStrandLift (rightStrandLift (blockInterchange Q eP) S') (S ⊗ R')).hom ▷ ((((runit R) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R' ≫ tail'))) ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((rightStrandLift (rightStrandLift (whiskerLeftIso (assoc P P' P) (tensorIdRight Q P' P).symm ≪≫ (assocNat Q (𝟙 P') (𝟙 P)).symm) S') (S ⊗ R')).hom ▷ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((runit R) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R' ≫ tail')) ⊗≫
      (rightStrandLift (k6Gen (Q ⊗ₘ 𝟙 P') P S') (S ⊗ R')).hom ▷ ((((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((runit R) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R' ≫ tail') ⊗≫
      (((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 (P ⊗ S')) ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((assocInv (R ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ (((tensorRightComp₃ (assoc R P' P ⊗ₘ 𝟙 S') ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') (runit R ⊗ₘ 𝟙 S') (S ⊗ R')).hom ≫ (tensorFun B).map₂ ((tensorRightComp₃ (assoc R P' P) (𝟙 R ⊗ₘ eP) (runit R) S').hom ×ₘ 𝟙 (𝟙 (S ⊗ R')))) ▷ (carriedCloseGen eS R R' ≫ tail'))) ⊗≫
      𝟙 ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 (P ⊗ S')) ⊗ₘ 𝟙 (S ⊗ R')) ≫ (assocInv (R ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail') := by
          bicategory
    _ = 𝟙 ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R') ≫ tail') ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((𝟙 (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      (closingPass eS (assoc P P' P) R').hom ▷ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (𝟙 P ⊗ₘ eP) R').hom ▷ (((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R'))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (runit P) R').hom ▷ ((Q ⊗ₘ 𝟙 R')))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS Q R').hom))) ⊗≫
      𝟙 (((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) ≫ carriedCloseGen eS R R')) ▷ (tail')) ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((rightStrandLift (rightStrandLift (runitNat Q).symm S') (S ⊗ R')).hom ▷ (carriedCloseGen eS R R' ≫ tail')))) ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((rightStrandLift (rightStrandLift (blockInterchange Q eP) S') (S ⊗ R')).hom ▷ ((((runit R) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R' ≫ tail'))) ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((rightStrandLift (rightStrandLift (whiskerLeftIso (assoc P P' P) (tensorIdRight Q P' P).symm ≪≫ (assocNat Q (𝟙 P') (𝟙 P)).symm) S') (S ⊗ R')).hom ▷ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((runit R) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R' ≫ tail')) ⊗≫
      (rightStrandLift (k6Gen (Q ⊗ₘ 𝟙 P') P S') (S ⊗ R')).hom ▷ ((((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((runit R) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R' ≫ tail') ⊗≫
      (((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 (P ⊗ S')) ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((assocInv (R ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ (((tensorRightComp₃ (assoc R P' P ⊗ₘ 𝟙 S') ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') (runit R ⊗ₘ 𝟙 S') (S ⊗ R')).hom ≫ (tensorFun B).map₂ ((tensorRightComp₃ (assoc R P' P) (𝟙 R ⊗ₘ eP) (runit R) S').hom ×ₘ 𝟙 (𝟙 (S ⊗ R')))) ▷ (carriedCloseGen eS R R' ≫ tail'))) ⊗≫
      𝟙 ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 (P ⊗ S')) ⊗ₘ 𝟙 (S ⊗ R')) ≫ (assocInv (R ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail') := by
          rw [rowsToLetters]
    _ = 𝟙 ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R') ≫ tail') ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (assoc P P' P) R').hom ▷ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R') ≫ tail')) ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (𝟙 P ⊗ₘ eP) R').hom ▷ (((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R') ≫ tail'))) ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (runit P) R').hom ▷ ((Q ⊗ₘ 𝟙 R') ≫ tail')))) ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS Q R').hom ▷ (tail'))))) ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((rightStrandLift (rightStrandLift (runitNat Q).symm S') (S ⊗ R')).hom ▷ (carriedCloseGen eS R R' ≫ tail')))) ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((rightStrandLift (rightStrandLift (blockInterchange Q eP) S') (S ⊗ R')).hom ▷ ((((runit R) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R' ≫ tail'))) ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((rightStrandLift (rightStrandLift (whiskerLeftIso (assoc P P' P) (tensorIdRight Q P' P).symm ≪≫ (assocNat Q (𝟙 P') (𝟙 P)).symm) S') (S ⊗ R')).hom ▷ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((runit R) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R' ≫ tail')) ⊗≫
      (rightStrandLift (k6Gen (Q ⊗ₘ 𝟙 P') P S') (S ⊗ R')).hom ▷ ((((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((runit R) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R' ≫ tail') ⊗≫
      (((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 (P ⊗ S')) ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((assocInv (R ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ (((tensorRightComp₃ (assoc R P' P ⊗ₘ 𝟙 S') ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') (runit R ⊗ₘ 𝟙 S') (S ⊗ R')).hom ≫ (tensorFun B).map₂ ((tensorRightComp₃ (assoc R P' P) (𝟙 R ⊗ₘ eP) (runit R) S').hom ×ₘ 𝟙 (𝟙 (S ⊗ R')))) ▷ (carriedCloseGen eS R R' ≫ tail'))) ⊗≫
      𝟙 ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 (P ⊗ S')) ⊗ₘ 𝟙 (S ⊗ R')) ≫ (assocInv (R ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail') := by
          bicategory
    _ = 𝟙 ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R') ≫ tail') ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (assoc P P' P) R').hom ▷ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R') ≫ tail')) ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (𝟙 P ⊗ₘ eP) R').hom ▷ (((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R') ≫ tail'))) ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (runit P) R').hom ▷ ((Q ⊗ₘ 𝟙 R') ≫ tail')))) ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS Q R').hom ▷ (tail'))))) ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((rightStrandLift (rightStrandLift (runitNat Q).symm S') (S ⊗ R')).hom ▷ (carriedCloseGen eS R R' ≫ tail')))) ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((rightStrandLift (rightStrandLift (blockInterchange Q eP) S') (S ⊗ R')).hom ▷ ((((runit R) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R' ≫ tail'))) ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((rightStrandLift (rightStrandLift (whiskerLeftIso (assoc P P' P) (tensorIdRight Q P' P).symm ≪≫ (assocNat Q (𝟙 P') (𝟙 P)).symm) S') (S ⊗ R')).hom ▷ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((runit R) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R' ≫ tail')) ⊗≫
      (((rightStrandLift (k6Gen (Q ⊗ₘ 𝟙 P') P S') (S ⊗ R')).hom) ▷ (((((assoc R P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((runit R) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) ≫ (carriedCloseGen eS R R' ≫ tail')) ≫ (((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 (P ⊗ S')) ⊗ₘ 𝟙 (S ⊗ R')) ≫ (assocInv (R ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')))) ◁ (((tensorRightComp₃ (assoc R P' P ⊗ₘ 𝟙 S') ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') (runit R ⊗ₘ 𝟙 S') (S ⊗ R')).hom ≫ (tensorFun B).map₂ ((tensorRightComp₃ (assoc R P' P) (𝟙 R ⊗ₘ eP) (runit R) S').hom ×ₘ 𝟙 (𝟙 (S ⊗ R')))) ▷ (carriedCloseGen eS R R' ≫ tail'))) ⊗≫
      𝟙 ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 (P ⊗ S')) ⊗ₘ 𝟙 (S ⊗ R')) ≫ (assocInv (R ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail') := by
          bicategory
    _ = 𝟙 ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R') ≫ tail') ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (assoc P P' P) R').hom ▷ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R') ≫ tail')) ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (𝟙 P ⊗ₘ eP) R').hom ▷ (((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R') ≫ tail'))) ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (runit P) R').hom ▷ ((Q ⊗ₘ 𝟙 R') ≫ tail')))) ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS Q R').hom ▷ (tail'))))) ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((rightStrandLift (rightStrandLift (runitNat Q).symm S') (S ⊗ R')).hom ▷ (carriedCloseGen eS R R' ≫ tail')))) ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((rightStrandLift (rightStrandLift (blockInterchange Q eP) S') (S ⊗ R')).hom ▷ ((((runit R) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R' ≫ tail'))) ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((rightStrandLift (rightStrandLift (whiskerLeftIso (assoc P P' P) (tensorIdRight Q P' P).symm ≪≫ (assocNat Q (𝟙 P') (𝟙 P)).symm) S') (S ⊗ R')).hom ▷ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((runit R) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R' ≫ tail')) ⊗≫
      ((((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')))) ◁ (((tensorRightComp₃ (assoc R P' P ⊗ₘ 𝟙 S') ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') (runit R ⊗ₘ 𝟙 S') (S ⊗ R')).hom ≫ (tensorFun B).map₂ ((tensorRightComp₃ (assoc R P' P) (𝟙 R ⊗ₘ eP) (runit R) S').hom ×ₘ 𝟙 (𝟙 (S ⊗ R')))) ▷ (carriedCloseGen eS R R' ≫ tail')) ≫ ((rightStrandLift (k6Gen (Q ⊗ₘ 𝟙 P') P S') (S ⊗ R')).hom) ▷ (((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (carriedCloseGen eS R R' ≫ tail'))) ⊗≫
      𝟙 ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 (P ⊗ S')) ⊗ₘ 𝟙 (S ⊗ R')) ≫ (assocInv (R ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail') := by
          rw [← whisker_exchange]
    _ = 𝟙 ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R') ≫ tail') ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((𝟙 (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      (closingPass eS (assoc P P' P) R').hom ▷ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (𝟙 P ⊗ₘ eP) R').hom ▷ (((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R'))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (runit P) R').hom ▷ ((Q ⊗ₘ 𝟙 R')))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS Q R').hom))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((rightStrandLift (rightStrandLift (runitNat Q).symm S') (S ⊗ R')).hom ▷ (carriedCloseGen eS R R'))) ⊗≫
      (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((rightStrandLift (rightStrandLift (blockInterchange Q eP) S') (S ⊗ R')).hom ▷ ((((runit R) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R')) ⊗≫
      (rightStrandLift (rightStrandLift (whiskerLeftIso (assoc P P' P) (tensorIdRight Q P' P).symm ≪≫ (assocNat Q (𝟙 P') (𝟙 P)).symm) S') (S ⊗ R')).hom ▷ ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((runit R) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R') ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (((tensorRightComp₃ (assoc R P' P ⊗ₘ 𝟙 S') ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') (runit R ⊗ₘ 𝟙 S') (S ⊗ R')).hom ≫ (tensorFun B).map₂ ((tensorRightComp₃ (assoc R P' P) (𝟙 R ⊗ₘ eP) (runit R) S').hom ×ₘ 𝟙 (𝟙 (S ⊗ R')))) ▷ (carriedCloseGen eS R R')) ⊗≫
      𝟙 (((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R')) ▷ (tail')) ⊗≫
      (rightStrandLift (k6Gen (Q ⊗ₘ 𝟙 P') P S') (S ⊗ R')).hom ▷ (((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R' ≫ tail') ⊗≫
      𝟙 ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 (P ⊗ S')) ⊗ₘ 𝟙 (S ⊗ R')) ≫ (assocInv (R ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail') := by
          bicategory
    _ = 𝟙 ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R') ≫ tail') ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((𝟙 (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R')) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ◁ (rightStrandLift (runitNat Q).symm R').hom)) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (blockInterchange Q eP) R').hom ▷ ((runit R) ⊗ₘ 𝟙 R'))) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ ((rightStrandLift (whiskerLeftIso (assoc P P' P) (tensorIdRight Q P' P).symm ≪≫ (assocNat Q (𝟙 P') (𝟙 P)).symm) R').hom ▷ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R'))) ⊗≫
      carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ◁ (tensorRightComp₃ ((assoc R P' P)) (𝟙 R ⊗ₘ eP) ((runit R)) R').hom) ⊗≫
      (closingPass eS ((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) R').hom ▷ (blockCloseGen eP R ⊗ₘ 𝟙 R') ⊗≫
      ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (closingPass eS (blockCloseGen eP R) R').hom ⊗≫
      𝟙 (((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R')) ▷ (tail')) ⊗≫
      (rightStrandLift (k6Gen (Q ⊗ₘ 𝟙 P') P S') (S ⊗ R')).hom ▷ (((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R' ≫ tail') ⊗≫
      𝟙 ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 (P ⊗ S')) ⊗ₘ 𝟙 (S ⊗ R')) ≫ (assocInv (R ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail') := by
          rw [closingTail]
    _ = 𝟙 ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R') ≫ tail') ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (runitNat Q).symm R').hom ▷ (tail'))))) ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (blockInterchange Q eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R') ≫ tail')))) ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ ((rightStrandLift (whiskerLeftIso (assoc P P' P) (tensorIdRight Q P' P).symm ≪≫ (assocNat Q (𝟙 P') (𝟙 P)).symm) R').hom ▷ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R') ≫ tail'))) ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ◁ ((tensorRightComp₃ ((assoc R P' P)) (𝟙 R ⊗ₘ eP) ((runit R)) R').hom ▷ (tail')))) ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS ((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) R').hom ▷ ((((assoc R P' P) ≫ (𝟙 R ⊗ₘ eP) ≫ (runit R)) ⊗ₘ 𝟙 R') ≫ tail')) ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ (((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (blockCloseGen eP R) R').hom ▷ (tail'))) ⊗≫
      (rightStrandLift (k6Gen (Q ⊗ₘ 𝟙 P') P S') (S ⊗ R')).hom ▷ (((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R' ≫ tail') ⊗≫
      𝟙 ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 (P ⊗ S')) ⊗ₘ 𝟙 (S ⊗ R')) ≫ (assocInv (R ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail') := by
          bicategory
    _ = 𝟙 ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ ((assoc P P' P) ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit P) ⊗ₘ 𝟙 R') ≫ (Q ⊗ₘ 𝟙 R') ≫ tail') ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (runitNat Q).symm R').hom ▷ (tail'))))) ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ (((assoc P P' P) ⊗ₘ 𝟙 R') ◁ ((rightStrandLift (blockInterchange Q eP) R').hom ▷ (((runit R) ⊗ₘ 𝟙 R') ≫ tail')))) ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ ((rightStrandLift (whiskerLeftIso (assoc P P' P) (tensorIdRight Q P' P).symm ≪≫ (assocNat Q (𝟙 P') (𝟙 P)).symm) R').hom ▷ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ ((runit R) ⊗ₘ 𝟙 R') ≫ tail'))) ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ (carriedCloseGen eS ((P ⊗ P') ⊗ P) R' ◁ ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ◁ ((tensorRightComp₃ ((assoc R P' P)) (𝟙 R ⊗ₘ eP) ((runit R)) R').hom ▷ (tail')))) ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS ((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) R').hom ▷ ((((assoc R P' P) ≫ (𝟙 R ⊗ₘ eP) ≫ (runit R)) ⊗ₘ 𝟙 R') ≫ tail')) ⊗≫
      (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ◁ (((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ ((closingPass eS (blockCloseGen eP R) R').hom ▷ (tail'))) ⊗≫
      (rightStrandLift (k6Gen (Q ⊗ₘ 𝟙 P') P S') (S ⊗ R')).hom ▷ (((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ carriedCloseGen eS R R' ≫ tail') ⊗≫
      𝟙 ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 (P ⊗ S')) ⊗ₘ 𝟙 (S ⊗ R')) ≫ (assocInv (R ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail') := by
          bicategory

end Gen

end Cattrace.MonoidalBicategory
