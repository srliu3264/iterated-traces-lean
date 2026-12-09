import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBottomCutFlat

/-!
# `bottom_eq_cut_qhalf`, part B (positions): the fronts without their suffixes, and the core identity

DAG node `lem_three_block_openings_sort_bot_levels_bottom_cut` (G2 hand hb; the docstring's step (2)). Three groups of cells act on the factors
before the carried closing and are here written without their suffix, so that the exchanges with the cells on the closing and the tail letters are single
`whisker_exchange`s:
* `cutFrontGen cR cS cP M N`: lv's cells (5)–(10) of `nestedCoevLHS` — the merge of the front three letters, the interchange with `M ⊗ 1`, the slot entry,
  `coevExtract` at `N`, the distribution, the interchange back and the join — as an iso of the prefix (`nestedCoevLHS_hom_split`);
* `openFront dR dS dP M N Q`: `omegaBotOpen`'s cells as an iso of the three factors before the closing (`omegaBotOpen_hom_front`);
* `qPassJoinFront cR cS cP eP M N Q`: `Qhalf`'s (γ)(δ) as an iso of the factors before the closing (`qPassJoinGen_hom_eq`); `Qhalf_hom`.
`boxCore` is the identity that remains once the letters (part A), (α) and (β) are in place: the bottom route's merge of the seven letters, `k13` and
`openFront` equal lv's `cutFrontGen` followed by `qPassJoinFront` — BOXES_WORDS §4, steps (3)–(5) of the proof.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Fronts

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]
variable {R R' S S' P P' V : B} (cR : unitObj B ⟶ R ⊗ R') (cS : unitObj B ⟶ S ⊗ S') (cP : unitObj B ⟶ P ⊗ P')
  (eS : S' ⊗ S ⟶ unitObj B) (eP : P' ⊗ P ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R) (tail : P ⊗ R' ⟶ V) (tail' : R ⊗ R' ⟶ V)

/-- lv's cells (5)–(10) of `nestedCoevLHS` on the prefix alone: `L•_I ⊙ (C'_S ⊗ C'_R) ⊙ (U ⊗ (M ⊗ 1)) ⊙ F3' ≅ L•_I ⊙ (L•_I ⊗ U) ⊙ ((C'_P ⊗ C'_S) ⊗ C'_R) ⊙
((U ⊗ (N ⊗ 1)) ⊗ (M ⊗ 1)) ⊙ (a•_{PP',P,S'} ⊗ U)`. -/
def cutFrontGen :
    lunitInv (unitObj B) ≫ (cS ⊗ₘ cR) ≫ (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ ((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((lunitInv P ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≅ lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((cP ⊗ₘ cS) ⊗ₘ cR) ≫ ((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cS ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso (((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (tensorRightComp (lunitInv P ⊗ₘ 𝟙 S') ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') (S ⊗ R'))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cS ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (tensorRightComp (N ⊗ₘ 𝟙 S') ((lunitInv P ⊗ₘ 𝟙 S') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S')) (S ⊗ R')))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cS ⊗ₘ cR)) (blockInterchange ((N ⊗ₘ 𝟙 S') ≫ (lunitInv P ⊗ₘ 𝟙 S') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S')) (M ⊗ₘ 𝟙 R'))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (compTensorRightId cR cS ((N ⊗ₘ 𝟙 S') ≫ (lunitInv P ⊗ₘ 𝟙 S') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S'))) ((𝟙 (((P ⊗ P') ⊗ P) ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (coevExtract cS cP N) (Iso.refl cR))) ((𝟙 (((P ⊗ P') ⊗ P) ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso ((tensorIdCompRight cR (lunitInv (unitObj B)) ((cP ⊗ₘ cS) ≫ (𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ≫ assocInv (P ⊗ P') P S')).symm) ((𝟙 (((P ⊗ P') ⊗ P) ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerRightIso ((compTensorRightId cR (cP ⊗ₘ cS) ((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ≫ assocInv (P ⊗ P') P S')).symm) ((𝟙 (((P ⊗ P') ⊗ P) ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerRightIso ((tensorRightComp (𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) (assocInv (P ⊗ P') P S') (R ⊗ R')).symm) ((𝟙 (((P ⊗ P') ⊗ P) ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerLeftIso (((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ((blockInterchange (assocInv (P ⊗ P') P S') (M ⊗ₘ 𝟙 R')).symm)))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerRightIso (blockUnitMerge (𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) (M ⊗ₘ 𝟙 R')) ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')))))) ≪⊗≫
    Iso.refl _

/-- `nestedCoevLHS` split: `coevExtract` at `M`, the twelve column cells, then `cutFrontGen` whiskered by the closing and the tail. -/
theorem nestedCoevLHS_hom_split :
    (nestedCoevLHS cR cS cP eS eP M N tail).hom =
      𝟙 _ ⊗≫
      (whiskerRightIso (coevExtract cR cS M) ((assoc S S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit S ⊗ₘ 𝟙 R') ≫ (N ⊗ₘ 𝟙 R') ≫ (lunitInv P ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)).hom ⊗≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cS ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso (assocInv (S ⊗ S') S R') (whiskerLeftIso ((assoc S S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) (whiskerRightIso (k9Gen N R') ((lunitInv P ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))))))).hom ⊗≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cS ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso (assocInv (S ⊗ S') S R') (whiskerLeftIso ((assoc S S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (k10Gen eS N R') ((runit P ⊗ₘ 𝟙 R') ≫ (lunitInv P ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))))))).hom ⊗≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cS ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso (assocInv (S ⊗ S') S R') (whiskerRightIso (k11Gen S' S N R') (((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ (lunitInv P ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))))).hom ⊗≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cS ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerRightIso (k12Gen S' S N R') ((assoc P S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ (lunitInv P ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))))).hom ⊗≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cS ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso (((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (assocInv (P ⊗ S') S R') (whiskerLeftIso ((assoc P S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) (whiskerRightIso (k9Gen (lunitInv P) R') (((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))))))))).hom ⊗≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cS ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso (((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (assocInv (P ⊗ S') S R') (whiskerLeftIso ((assoc P S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (k10Gen eS (lunitInv P) R') ((runit (unitObj B ⊗ P) ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))))))).hom ⊗≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cS ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso (((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (assocInv (P ⊗ S') S R') (whiskerRightIso (k11Gen S' S (lunitInv P) R') (((𝟙 (unitObj B ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (unitObj B ⊗ P) ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))))))).hom ⊗≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cS ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso (((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerRightIso (k12Gen S' S (lunitInv P) R') ((assoc (unitObj B ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (unitObj B ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (unitObj B ⊗ P) ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))))).hom ⊗≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cS ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso (((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (((lunitInv P ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (assocInv ((unitObj B ⊗ P) ⊗ S') S R') (whiskerLeftIso ((assoc (unitObj B ⊗ P) S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R')) (whiskerRightIso (k9Gen (cP ⊗ₘ 𝟙 P) R') ((assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))))))))).hom ⊗≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cS ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso (((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (((lunitInv P ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (assocInv ((unitObj B ⊗ P) ⊗ S') S R') (whiskerLeftIso ((assoc (unitObj B ⊗ P) S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (k10Gen eS (cP ⊗ₘ 𝟙 P) R') ((runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))))))))).hom ⊗≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cS ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso (((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (((lunitInv P ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (assocInv ((unitObj B ⊗ P) ⊗ S') S R') (whiskerRightIso (k11Gen S' S (cP ⊗ₘ 𝟙 P) R') (((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))))))).hom ⊗≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cS ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso (((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (((lunitInv P ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerRightIso (k12Gen S' S (cP ⊗ₘ 𝟙 P) R') ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))))))).hom ⊗≫
      (cutFrontGen cR cS cP M N).hom ▷ (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail) ⊗≫
      𝟙 _ := by
  simp only [nestedCoevLHS, cutFrontGen, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.symm_hom, Category.id_comp, Category.comp_id]
  bicategory

/-- `Qhalf`'s (γ)(δ) on the factors before the closing. -/
def qPassJoinFront :
    lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((cP ⊗ₘ cS) ⊗ₘ cR) ≫ ((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((runit P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((Q ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≅
      lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((cP ⊗ₘ cS) ⊗ₘ cR) ≫ (((Q ⊗ₘ 𝟙 P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ (assocInv (R ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerLeftIso (((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso ((((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (tensorRightComp (runit P ⊗ₘ 𝟙 S') (Q ⊗ₘ 𝟙 S') (S ⊗ R') ≪≫ (tensorFun B).map₂Iso (Iso.prod (k9Gen Q S') (Iso.refl (𝟙 (S ⊗ R')))) ≪≫ (tensorRightComp ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 S') (runit R ⊗ₘ 𝟙 S') (S ⊗ R')).symm))))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerLeftIso (((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso ((((assoc P P' P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerRightIso (tensorRightComp ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 S') ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 S') (S ⊗ R') ≪≫ (tensorFun B).map₂Iso (Iso.prod (k10Gen eP Q S') (Iso.refl (𝟙 (S ⊗ R')))) ≪≫ (tensorRightComp ((Q ⊗ₘ 𝟙 (P' ⊗ P)) ⊗ₘ 𝟙 S') ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') (S ⊗ R')).symm) (((runit R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))))))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerLeftIso (((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerRightIso (tensorRightComp (assoc P P' P ⊗ₘ 𝟙 S') ((Q ⊗ₘ 𝟙 (P' ⊗ P)) ⊗ₘ 𝟙 S') (S ⊗ R') ≪≫ (tensorFun B).map₂Iso (Iso.prod (k11Gen P' P Q S') (Iso.refl (𝟙 (S ⊗ R')))) ≪≫ (tensorRightComp (((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') (assoc R P' P ⊗ₘ 𝟙 S') (S ⊗ R')).symm) ((((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((runit R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')))))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerLeftIso (((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerRightIso (tensorRightComp (assocInv (P ⊗ P') P S') (((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') (S ⊗ R') ≪≫ (tensorFun B).map₂Iso (Iso.prod (k12Gen P' P Q S') (Iso.refl (𝟙 (S ⊗ R')))) ≪≫ (tensorRightComp ((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 (P ⊗ S')) (assocInv (R ⊗ P') P S') (S ⊗ R')).symm) (((assoc R P' P ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((runit R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerLeftIso (((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 (P ⊗ S')) ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso ((assocInv (R ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) (tensorRightComp₃ (assoc R P' P ⊗ₘ 𝟙 S') ((𝟙 R ⊗ₘ eP) ⊗ₘ 𝟙 S') (runit R ⊗ₘ 𝟙 S') (S ⊗ R') ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorRightComp₃ (assoc R P' P) (𝟙 R ⊗ₘ eP) (runit R) S') (Iso.refl (𝟙 (S ⊗ R')))))))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerRightIso (compTensorRightId (M ⊗ₘ 𝟙 R') (𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ((Q ⊗ₘ 𝟙 P') ⊗ₘ 𝟙 (P ⊗ S')) ≪≫ (tensorFun B).map₂Iso (Iso.prod (unitBlockMerge (Q ⊗ₘ 𝟙 P') (N ⊗ₘ 𝟙 S')) (Iso.refl (M ⊗ₘ 𝟙 R')))) ((assocInv (R ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ ((blockCloseGen eP R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')))))) ≪⊗≫
    Iso.refl _

/-- `qPassJoinGen` is `qPassJoinFront` whiskered by the closing. -/
theorem qPassJoinGen_hom_eq :
    (qPassJoinGen cR cS cP eS eP M N Q tail').hom =
      𝟙 _ ⊗≫ (qPassJoinFront cR cS cP eP M N Q).hom ▷ (assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ tail') ⊗≫ 𝟙 _ := by
  simp only [qPassJoinGen, qPassJoinFront, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.symm_hom, Category.id_comp, Category.comp_id]
  bicategory

end Fronts

end Cattrace.MonoidalBicategory

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- `Qhalf` is `qhalfGen` at the route's letters followed by (β). -/
theorem Qhalf_hom :
    (Qhalf dR dS dP M N Q).hom =
      𝟙 _ ⊗≫ (qhalfGen dR.coev dS.coev dP.coev dS.ev dP.ev M N Q (braid R dR.dual ≫ dR.ev)).hom ⊗≫
      lunitInv (unitObj B) ◁ ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ◁ ((((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (evalTailLower dR dS).hom))))) ⊗≫
      𝟙 _ := by
  simp only [Qhalf, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, Category.id_comp, Category.comp_id]

/-- The content of the slot `(−) ⊗ C'_R` in `omegaBotOpen`: `w1` splits the box at `S'`, `coevExtract` at `N`, the Q-pass `w9`–`w12`, the join
`unitBlockMerge (Q ⊗ 1) (N ⊗ 1)` and the merge of the three `P`-closing letters into `blockClose`. -/
def openSlot (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P) (N : S ⟶ P) (Q : P ⟶ R) :
    dS.coev ≫ ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) ≅
      lunitInv (unitObj B) ≫ (dP.coev ⊗ₘ dS.coev) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ≫ assocInv (R ⊗ dP.dual) P dS.dual ≫
        (blockClose dP R ⊗ₘ 𝟙 dS.dual) :=
  (Iso.refl (dS.coev ≫ ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual)) ≪⊗≫ whiskerLeftIso dS.coev (w1 dS dP N Q) ≪⊗≫ whiskerRightIso (coevExtract dS.coev dP.coev N) ((assoc P dP.dual P ⊗ₘ 𝟙 dS.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ≫ (runit P ⊗ₘ 𝟙 dS.dual) ≫ (Q ⊗ₘ 𝟙 dS.dual)) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dP.coev ⊗ₘ dS.coev) (whiskerLeftIso (𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (whiskerLeftIso (assocInv (P ⊗ dP.dual) P dS.dual) (whiskerLeftIso (assoc P dP.dual P ⊗ₘ 𝟙 dS.dual) (whiskerLeftIso ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) (w9 dS Q)))))) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dP.coev ⊗ₘ dS.coev) (whiskerLeftIso (𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (whiskerLeftIso (assocInv (P ⊗ dP.dual) P dS.dual) (whiskerLeftIso (assoc P dP.dual P ⊗ₘ 𝟙 dS.dual) (whiskerRightIso (w10 dS dP Q) (runit R ⊗ₘ 𝟙 dS.dual)))))) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dP.coev ⊗ₘ dS.coev) (whiskerLeftIso (𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (whiskerLeftIso (assocInv (P ⊗ dP.dual) P dS.dual) (whiskerRightIso (w11 dS dP Q) (((𝟙 R ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ≫ (runit R ⊗ₘ 𝟙 dS.dual)))))) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dP.coev ⊗ₘ dS.coev) (whiskerLeftIso (𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (whiskerRightIso (w12 dS dP Q) ((assoc R dP.dual P ⊗ₘ 𝟙 dS.dual) ≫ ((𝟙 R ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ≫ (runit R ⊗ₘ 𝟙 dS.dual))))) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dP.coev ⊗ₘ dS.coev) (whiskerRightIso (unitBlockMerge (Q ⊗ₘ 𝟙 dP.dual) (N ⊗ₘ 𝟙 dS.dual)) (assocInv (R ⊗ dP.dual) P dS.dual ≫ (assoc R dP.dual P ⊗ₘ 𝟙 dS.dual) ≫ ((𝟙 R ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ≫ (runit R ⊗ₘ 𝟙 dS.dual)))) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dP.coev ⊗ₘ dS.coev) (whiskerLeftIso ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (whiskerLeftIso (assocInv (R ⊗ dP.dual) P dS.dual) (tensorRightComp₃ (assoc R dP.dual P) (𝟙 R ⊗ₘ dP.ev) (runit R) dS.dual)))) ≪⊗≫ Iso.refl (lunitInv (unitObj B) ≫ (dP.coev ⊗ₘ dS.coev) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ≫ assocInv (R ⊗ dP.dual) P dS.dual ≫ (blockClose dP R ⊗ₘ 𝟙 dS.dual)))

/-- `omegaBotOpen`'s cells on the three factors before the closing: `L•_I ⊙ (C'_S ⊗ C'_R) ⊙ ((G ⊗ 1_{S'}) ⊗ (M ⊗ 1)) ≅ L•_I ⊙ (L•_I ⊗ U) ⊙ ((C'_P ⊗ C'_S) ⊗ C'_R) ⊙
(((Q ⊗ 1) ⊗ (N ⊗ 1)) ⊗ (M ⊗ 1)) ⊙ (a•_{Bx,P,S'} ⊗ U) ⊙ ((f' ⊗ 1_{S'}) ⊗ U)`. -/
def openFront :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≅
      lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ≫
        (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫
        ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) ((blockUnitMerge ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).symm)) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (compTensorRightId dR.coev dS.coev ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual)) ((𝟙 (R ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (openSlot dS dP N Q) (Iso.refl dR.coev))) ((𝟙 (R ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso ((tensorIdCompRight dR.coev (lunitInv (unitObj B)) ((dP.coev ⊗ₘ dS.coev) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ≫ assocInv (R ⊗ dP.dual) P dS.dual ≫ (blockClose dP R ⊗ₘ 𝟙 dS.dual))).symm) ((𝟙 (R ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerRightIso ((compTensorRightId dR.coev (dP.coev ⊗ₘ dS.coev) (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ≫ assocInv (R ⊗ dP.dual) P dS.dual ≫ (blockClose dP R ⊗ₘ 𝟙 dS.dual))).symm) ((𝟙 (R ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) (whiskerRightIso ((tensorRightComp ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (assocInv (R ⊗ dP.dual) P dS.dual ≫ (blockClose dP R ⊗ₘ 𝟙 dS.dual)) (R ⊗ dR.dual)).symm ≪≫ whiskerLeftIso (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ 𝟙 (R ⊗ dR.dual)) (tensorRightComp (assocInv (R ⊗ dP.dual) P dS.dual) (blockClose dP R ⊗ₘ 𝟙 dS.dual) (R ⊗ dR.dual)).symm) ((𝟙 (R ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) (whiskerLeftIso (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ 𝟙 (R ⊗ dR.dual)) (whiskerLeftIso (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (R ⊗ dR.dual)) ((blockInterchange (blockClose dP R ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).symm))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) (whiskerLeftIso (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ 𝟙 (R ⊗ dR.dual)) (whiskerRightIso ((blockInterchange (assocInv (R ⊗ dP.dual) P dS.dual) (M ⊗ₘ 𝟙 dR.dual)).symm) (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) (whiskerRightIso (blockUnitMerge ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (M ⊗ₘ 𝟙 dR.dual)) ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)))))) ≪⊗≫
    Iso.refl _

/-- `omegaBotOpen` is `openFront` whiskered by the evaluated closing. -/
theorem omegaBotOpen_hom_front :
    (omegaBotOpen dR dS dP M N Q).hom =
      𝟙 _ ⊗≫ (openFront dR dS dP M N Q).hom ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ⊗≫ 𝟙 _ := by
  rw [omegaBotOpen_hom]
  simp only [openFront, openSlot, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.symm_hom, Category.id_comp, Category.comp_id]
  bicategory

end Cattrace.ShadowDatum
