import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCells
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells

/-!
# The nested-coevaluation identity of the sort_bot levels lemma, generic form (G1; the statement)

DAG node `lem_three_block_openings_sort_bot_levels` (G2), the part "G1 — nested coevaluation extraction" of hand bc's plan
(`lean/.sandbox/G2/levels/sortbot_levels/PLAN.md` §2), in the cut bc fixed on 2026-11-14 (through the lead): **G1 = the coevaluation
level + N's box move**. The bottom route of the lower three-block opening extracts the coevaluation of the middle pair `S` first (at the
outer strand `R'`, `kappaLower`'s k2-k8 at `M`), moves the front `F3 = N ⊙ L•_P ⊙ (C'_P ⊗ U_P)` of the composite box past the `S`-closing
(`k9Gen`-`k12Gen` at its three factors), and extracts the coevaluation of the inner pair `P` INSIDE the slot `(−) ⊗ C'_R`, at the strand
`S'`, where `L•_P` is absorbed by `C'_S` (`innerOpen`'s k2-k8 at `N`); the canonical opening (`LowerLevels`) extracts `C'_P` first, at the
strand `R'`, where `L•_P` is absorbed by `C'_R` (`coevMoveP`), then `C'_S` inside `U_{P⊗P'} ⊗ (−)` (`coevMoveS`), then moves `N` past the
`S`-closing inside that slot (`boxMoveN`). The two agree up to the renesting of the prefix, the coevaluations and the boxes and the
slot→carried reading of the `S`-closing at `P ⊗ P'` (bc's `Conv`). Everything is stated here with FREE 1-cells over
`[MonoidalBicategoryWeak B]`: the shadow data enter only through their coevaluations `cR, cS, cP`, the evaluations `eS, eP`, and the tail
`tail = (Q ⊗ 1) ⊙ b_{R,R'} ⊙ E'_R` of the word, so the instance on the route's cells is by `rfl` (`k2 dR M = k2Gen dR.dual M`, …,
`blockClose dS S = blockCloseGen dS.ev S`, all definitional).

* `coevExtract cR cS M` — the generic coevaluation extraction, `kappaLower`'s k2-k8 (= `innerOpen`'s) with the data free: `C'_R ⊙ (M ⊗ 1) ⊙
  (L•_S ⊗ 1) ⊙ ((C'_S ⊗ U_S) ⊗ 1) ≅ L•_I ⊙ (C'_S ⊗ C'_R) ⊙ (U_{S⊗S'} ⊗ (M ⊗ 1)) ⊙ a•_{S⊗S',S,R'}`.
* `splitWordGen`, `coevWordGen`, `boxNWordGen`, `nestedCoevTarget` — the words W1, W2, W2a (`boxMoveN`'s target) and `T_G1` (both sides'
  target) with free letters.
* `nestedCoevLHS` — the left side: `coevExtract` at `M`, the twelve box-moving cells at `N`, `L•_P`, `C'_P ⊗ U_P` (column-major), the merge of the
  three carried factors, the interchange with the passive `M ⊗ 1` (k13 at `F3` and `blockUnitMerge⁻¹` in one cell), the slot entry,
  `coevExtract` at `N` inside `(−) ⊗ C'_R`, the distribution `tensorIdCompRight⁻¹`, `compTensorRightId⁻¹`, `tensorRightComp⁻¹` as in
  `omegaBotOpen`, `blockInterchange⁻¹` at `a•` and `blockUnitMerge` at the `N`-block (`omegaBotOpenRest` without `f'`).
* `coevPGen`, `coevSGen`, `boxNGen` — `coevMoveP`, `coevMoveS`, `boxMoveN` of `LowerLevels` (md5 daaac2d6) with the letters free, generated
  from the landed text by substitution (`gen/gen_rhs.py` in the sandbox), so `coevMoveP dR dS dP M N Q = coevPGen dR.coev dS.coev dP.coev
  dS.ev dP.ev M N ((Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)` by `rfl`.

The identity itself (`nestedCoevLHS = coevPGen ≪≫ coevSGen ≪≫ boxNGen ≪≫ Conv`) is stated in `SortBotLevelsCoev.lean` once bc's `Conv :
boxNWordGen ≅ nestedCoevTarget` exists. Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14 (`iterated_traces.tex` l. 1111);
by the coherence theorem for monoidal bicategories (Gurski) the two sides, parallel composites of constraint 2-cells on free 1-cells,
are equal; the proof here is by hand.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Struct

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- The naturality of `L•` at a 1-cell `c`, in the orientation of `kappaLower`'s (k5): `c ⊙ L•_{X'} ≅ L•_X ⊙ (U_I ⊗ c)`
(`Cattrace.ShadowDatum.k5 dR = lunitInvNaturalityWeak dR.coev` definitionally). `NecklaceMoves.lunitInvNaturality` is the same cell
bound to the quasistrict class; a `def`, so that `bicategory` treats its `hom` as an atom and `≪⊗≫` sees the stated boundary. -/
def lunitInvNaturalityWeak {X X' : B} (c : X ⟶ X') : c ≫ lunitInv X' ≅ lunitInv X ≫ (𝟙 (unitObj B) ⊗ₘ c) :=
  (lunitEquiv B).inv.naturality c

end Struct

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The closing word of an opened pair with the evaluation free: `a_{Z,A',A} ⊙ (U_Z ⊗ e) ⊙ R_Z : (Z ⊗ A') ⊗ A ⟶ Z`
(`Cattrace.ShadowDatum.blockClose dY Z = blockCloseGen dY.ev Z` definitionally). -/
abbrev blockCloseGen {A A' : B} (e : A' ⊗ A ⟶ unitObj B) (Z : B) : (Z ⊗ A') ⊗ A ⟶ Z :=
  assoc Z A' A ≫ (𝟙 Z ⊗ₘ e) ≫ runit Z

section Extract

variable {R R' S S' : B} (cR : unitObj B ⟶ R ⊗ R') (cS : unitObj B ⟶ S ⊗ S') (M : R ⟶ S)

/-- The generic coevaluation extraction: the cells k2-k8 of `Cattrace.ShadowDatum.kappaLower` (= those of `innerOpen`) with the data
free — `L•_S` past `M` (`k2Gen`), `C'_S ⊗ U` past `M` (`k3Gen`), `L•_R ⊗ 1 ≅ L•_{R⊗R'} ⊙ a•` (`lunitInvTensor`), `L•` past `C'_R` (the
naturality of `L•`, k5), `a•` past `C'_S ⊗ U` (`k6Gen`), the two coevaluations merged (`unitBlockMerge`), `a•` past `M` (`k8Gen`):
`C'_R ⊙ (M ⊗ 1) ⊙ (L•_S ⊗ 1) ⊙ ((C'_S ⊗ U_S) ⊗ 1) ≅ L•_I ⊙ (C'_S ⊗ C'_R) ⊙ (U_{S⊗S'} ⊗ (M ⊗ 1)) ⊙ a•_{S⊗S',S,R'}`, each cell under the
factors before it, glued by `≪⊗≫`. -/
def coevExtract :
    cR ≫ (M ⊗ₘ 𝟙 R') ≫ (lunitInv S ⊗ₘ 𝟙 R') ≫ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≅
      lunitInv (unitObj B) ≫ (cS ⊗ₘ cR) ≫ (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ assocInv (S ⊗ S') S R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso cR (whiskerRightIso (k2Gen R' M) ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ≪⊗≫
    whiskerLeftIso cR (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 R') (k3Gen cS M R')) ≪⊗≫
    whiskerLeftIso cR (whiskerRightIso (lunitInvTensor R R') (((cS ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ ((𝟙 (S ⊗ S') ⊗ₘ M) ⊗ₘ 𝟙 R'))) ≪⊗≫
    whiskerRightIso (lunitInvNaturalityWeak cR)
      (assocInv (unitObj B) R R' ≫ ((cS ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ ((𝟙 (S ⊗ S') ⊗ₘ M) ⊗ₘ 𝟙 R')) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ cR)
      (whiskerRightIso (k6Gen cS R R') ((𝟙 (S ⊗ S') ⊗ₘ M) ⊗ₘ 𝟙 R'))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B))
      (whiskerRightIso (unitBlockMerge cS cR) (assocInv (S ⊗ S') R R' ≫ ((𝟙 (S ⊗ S') ⊗ₘ M) ⊗ₘ 𝟙 R'))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (cS ⊗ₘ cR) (k8Gen (S ⊗ S') M R')) ≪⊗≫
    Iso.refl _

end Extract

section Words

variable {R R' S S' P P' V : B} (cR : unitObj B ⟶ R ⊗ R') (cS : unitObj B ⟶ S ⊗ S') (cP : unitObj B ⟶ P ⊗ P')
  (eS : S' ⊗ S ⟶ unitObj B) (eP : P' ⊗ P ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P) (tail : P ⊗ R' ⟶ V)

/-- The level word W1 (`Lower.splitWord`) with free letters: the fourteen whiskered factors at the strand `R'`. -/
abbrev splitWordGen : unitObj B ⟶ V :=
  cR ≫ (M ⊗ₘ 𝟙 R') ≫ (lunitInv S ⊗ₘ 𝟙 R') ≫ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫
    (runit S ⊗ₘ 𝟙 R') ≫ (N ⊗ₘ 𝟙 R') ≫ (lunitInv P ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫
    ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail

/-- The level word W2 (`Lower.coevWord`) with free letters. -/
abbrev coevWordGen : unitObj B ⟶ V :=
  lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (cP ⊗ₘ (cS ⊗ₘ cR)) ≫
    (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ assocInv (S ⊗ S') S R') ≫
    (𝟙 (P ⊗ P') ⊗ₘ (blockCloseGen eS S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 R')) ≫ assocInv (P ⊗ P') P R' ≫
    (blockCloseGen eP P ⊗ₘ 𝟙 R') ≫ tail

/-- The word W2a, the target of `boxMoveN` (the `N`-box joined, the `S`-closing at the carried `P` inside the slot), with free letters. -/
abbrev boxNWordGen : unitObj B ⟶ V :=
  lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (cP ⊗ₘ (cS ⊗ₘ cR)) ≫
    (𝟙 (P ⊗ P') ⊗ₘ ((N ⊗ₘ 𝟙 S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ assocInv (P ⊗ S') S R') ≫
    (𝟙 (P ⊗ P') ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R')) ≫ assocInv (P ⊗ P') P R' ≫ (blockCloseGen eP P ⊗ₘ 𝟙 R') ≫ tail

/-- The target `T_G1` of both sides of G1: the prefix `L•_I ⊙ (L•_I ⊗ U_I)`, the coevaluations `(C'_P ⊗ C'_S) ⊗ C'_R`, the boxes
`(U_{P⊗P'} ⊗ (N ⊗ 1_{S'})) ⊗ (M ⊗ 1_{R'})` (left-nested, as the bottom route creates them), `a•_{P⊗P',P,S'} ⊗ U_{S⊗R'}`, and the
`S`-closing in CARRIED form at `X = (P ⊗ P') ⊗ P` — `a•_{X⊗S',S,R'} ⊙ (a_{X,S',S} ⊗ 1) ⊙ ((U_X ⊗ E'_S) ⊗ 1) ⊙ (R_X ⊗ 1)` — then the
untouched `P`-closing `(a_P ⊗ 1) ⊙ ((U_P ⊗ E'_P) ⊗ 1) ⊙ (R_P ⊗ 1)` and the tail. -/
abbrev nestedCoevTarget : unitObj B ⟶ V :=
  lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((cP ⊗ₘ cS) ⊗ₘ cR) ≫
    ((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫
    assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫
    ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫
    (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail

/-- **The left side of G1** (bc's cut): `splitWordGen ≅ nestedCoevTarget` — `coevExtract` at `M` (the `S`-pair's coevaluation to the
front at the strand `R'`), the box-moving cells `k9Gen`, `k10Gen`, `k11Gen`, `k12Gen` at `N`, then at `L•_P`, then at `C'_P ⊗ U_P`
(the `S`-closing passes the front `F3 = N ⊙ L•_P ⊙ (C'_P ⊗ U_P)` of the composite box, one factor at a time), the three carried
factors merged (`tensorRightComp` twice, strand `S ⊗ R'`), the passive `M ⊗ 1` past `F3 ⊗ 1_{S'}` (`blockInterchange`: `kappaLower`'s k13
at `F3` followed by `omegaBotOpen`'s `blockUnitMerge⁻¹`), `C'_S ⊙ (F3 ⊗ 1_{S'})` isolated inside `(−) ⊗ C'_R` (`compTensorRightId`),
`coevExtract` at `N` inside the slot at the strand `S'` (`innerOpen`'s k2-k8), the opened word distributed (`tensorIdCompRight⁻¹`,
`compTensorRightId⁻¹`, `tensorRightComp⁻¹`, as `omegaBotOpen`), and the passive block back past `a•` and merged with the `N`-block
(`blockInterchange⁻¹`, `blockUnitMerge`, as `omegaBotOpenRest`). Every cell under the factors before it, glued by `≪⊗≫`. -/
def nestedCoevLHS : splitWordGen cR cS cP eS eP M N tail ≅ nestedCoevTarget cR cS cP eS eP M N tail :=
  Iso.refl _ ≪⊗≫
    -- (1) the S-pair's coevaluation to the front past M: kappaLower's k2-k8 at M
    whiskerRightIso (coevExtract cR cS M) ((assoc S S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit S ⊗ₘ 𝟙 R') ≫ (N ⊗ₘ 𝟙 R') ≫ (lunitInv P ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail) ≪⊗≫
    -- (2) N past R_S
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cS ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso (assocInv (S ⊗ S') S R') (whiskerLeftIso ((assoc S S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) (whiskerRightIso (k9Gen N R') ((lunitInv P ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))))))) ≪⊗≫
    -- N past U_S ⊗ E'_S
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cS ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso (assocInv (S ⊗ S') S R') (whiskerLeftIso ((assoc S S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (k10Gen eS N R') ((runit P ⊗ₘ 𝟙 R') ≫ (lunitInv P ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))))) ≪⊗≫
    -- N past a_S
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cS ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso (assocInv (S ⊗ S') S R') (whiskerRightIso (k11Gen S' S N R') (((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ (lunitInv P ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))))) ≪⊗≫
    -- N past a•
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cS ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerRightIso (k12Gen S' S N R') ((assoc P S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ (lunitInv P ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))) ≪⊗≫
    -- (3) L•_P past R_P
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cS ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso (((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (assocInv (P ⊗ S') S R') (whiskerLeftIso ((assoc P S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) (whiskerRightIso (k9Gen (lunitInv P) R') (((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))))))) ≪⊗≫
    -- L•_P past U_P ⊗ E'_S
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cS ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso (((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (assocInv (P ⊗ S') S R') (whiskerLeftIso ((assoc P S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (k10Gen eS (lunitInv P) R') ((runit (unitObj B ⊗ P) ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))))))) ≪⊗≫
    -- L•_P past a_P
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cS ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso (((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (assocInv (P ⊗ S') S R') (whiskerRightIso (k11Gen S' S (lunitInv P) R') (((𝟙 (unitObj B ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (unitObj B ⊗ P) ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))))) ≪⊗≫
    -- L•_P past a•
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cS ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso (((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerRightIso (k12Gen S' S (lunitInv P) R') ((assoc (unitObj B ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 (unitObj B ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (unitObj B ⊗ P) ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))))) ≪⊗≫
    -- (4) C'_P ⊗ U_P past R_{I⊗P}
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cS ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso (((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (((lunitInv P ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (assocInv ((unitObj B ⊗ P) ⊗ S') S R') (whiskerLeftIso ((assoc (unitObj B ⊗ P) S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R')) (whiskerRightIso (k9Gen (cP ⊗ₘ 𝟙 P) R') ((assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))))))))) ≪⊗≫
    -- C'_P ⊗ U_P past U ⊗ E'_S
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cS ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso (((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (((lunitInv P ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (assocInv ((unitObj B ⊗ P) ⊗ S') S R') (whiskerLeftIso ((assoc (unitObj B ⊗ P) S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (k10Gen eS (cP ⊗ₘ 𝟙 P) R') ((runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))))))) ≪⊗≫
    -- C'_P ⊗ U_P past a
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cS ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso (((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (((lunitInv P ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (assocInv ((unitObj B ⊗ P) ⊗ S') S R') (whiskerRightIso (k11Gen S' S (cP ⊗ₘ 𝟙 P) R') (((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))))))) ≪⊗≫
    -- C'_P ⊗ U_P past a•
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cS ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso (((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerLeftIso (((lunitInv P ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerRightIso (k12Gen S' S (cP ⊗ₘ 𝟙 P) R') ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))))) ≪⊗≫
    -- (5) the three carried factors merged at the strand S ⊗ R'
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cS ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso (((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerRightIso (tensorRightComp (lunitInv P ⊗ₘ 𝟙 S') ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') (S ⊗ R')) (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cS ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerRightIso (tensorRightComp (N ⊗ₘ 𝟙 S') ((lunitInv P ⊗ₘ 𝟙 S') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S')) (S ⊗ R')) (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))) ≪⊗≫
    -- (6) the passive M-block past the carried front F3 (k13 at F3 and blockUnitMerge⁻¹ in one)
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cS ⊗ₘ cR)) (whiskerRightIso (blockInterchange ((N ⊗ₘ 𝟙 S') ≫ (lunitInv P ⊗ₘ 𝟙 S') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S')) (M ⊗ₘ 𝟙 R')) (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) ≪⊗≫
    -- (7) C'_S ⊙ F3 isolated inside the slot (−) ⊗ C'_R
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (compTensorRightId cR cS ((N ⊗ₘ 𝟙 S') ≫ (lunitInv P ⊗ₘ 𝟙 S') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S'))) ((𝟙 (((P ⊗ P') ⊗ P) ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) ≪⊗≫
    -- (8) the P-pair's coevaluation to the front past N, inside the slot at the strand S' (innerOpen's k2-k8 at N)
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (coevExtract cS cP N) (Iso.refl cR))) ((𝟙 (((P ⊗ P') ⊗ P) ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) ≪⊗≫
    -- (9) the opened word distributed: L•_I out
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso ((tensorIdCompRight cR (lunitInv (unitObj B)) ((cP ⊗ₘ cS) ≫ (𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ≫ assocInv (P ⊗ P') P S')).symm) ((𝟙 (((P ⊗ P') ⊗ P) ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) ≪⊗≫
    -- C'_P ⊗ C'_S out
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerRightIso ((compTensorRightId cR (cP ⊗ₘ cS) ((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ≫ assocInv (P ⊗ P') P S')).symm) ((𝟙 (((P ⊗ P') ⊗ P) ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) ≪⊗≫
    -- the N-block and a• as separate factors
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerRightIso ((tensorRightComp (𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) (assocInv (P ⊗ P') P S') (R ⊗ R')).symm) ((𝟙 (((P ⊗ P') ⊗ P) ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))) ≪⊗≫
    -- (10) the passive M-block back past a• and merged with the N-block
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerLeftIso (((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) (whiskerRightIso ((blockInterchange (assocInv (P ⊗ P') P S') (M ⊗ₘ 𝟙 R')).symm) (assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cP ⊗ₘ cS) ⊗ₘ cR)) (whiskerRightIso (blockUnitMerge (𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 S')) (M ⊗ₘ 𝟙 R')) ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ≫ (assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))) ≪⊗≫
    Iso.refl _

/-- `coevMoveP` (`LowerLevels`) with free letters: CELL_ORDER §1a, the coevaluation of `P` to the front at the seven factors of
`F = M ⊙ T_S ⊙ N` (25 cells). Text generated from the landed definition; `coevMoveP dR dS dP M N Q` is its instance by `rfl`. -/
def coevPGen :
    splitWordGen cR cS cP eS eP M N tail ≅
      lunitInv (unitObj B) ≫ (cP ⊗ₘ cR) ≫ (𝟙 (P ⊗ P') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (lunitInv S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (assoc S S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (runit S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 R')) ≫ assocInv (P ⊗ P') P R' ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail :=
  Iso.refl _ ≪⊗≫
    -- k2Gen at f7 = N
    whiskerLeftIso (cR) (whiskerLeftIso ((M ⊗ₘ 𝟙 R')) (whiskerLeftIso ((lunitInv S ⊗ₘ 𝟙 R')) (whiskerLeftIso (((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((assoc S S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((runit S ⊗ₘ 𝟙 R')) (whiskerRightIso (k2Gen R' N) (((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))))))) ≪⊗≫
    -- k2Gen at f6 = runit S
    whiskerLeftIso (cR) (whiskerLeftIso ((M ⊗ₘ 𝟙 R')) (whiskerLeftIso ((lunitInv S ⊗ₘ 𝟙 R')) (whiskerLeftIso (((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((assoc S S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) (whiskerRightIso (k2Gen R' (runit S)) (((𝟙 (unitObj B) ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))))))) ≪⊗≫
    -- k2Gen at f5 = (𝟙 S ⊗ₘ eS)
    whiskerLeftIso (cR) (whiskerLeftIso ((M ⊗ₘ 𝟙 R')) (whiskerLeftIso ((lunitInv S ⊗ₘ 𝟙 R')) (whiskerLeftIso (((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((assoc S S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (k2Gen R' (𝟙 S ⊗ₘ eS)) (((𝟙 (unitObj B) ⊗ₘ runit S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (unitObj B) ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))))) ≪⊗≫
    -- k2Gen at f4 = assoc S S' S
    whiskerLeftIso (cR) (whiskerLeftIso ((M ⊗ₘ 𝟙 R')) (whiskerLeftIso ((lunitInv S ⊗ₘ 𝟙 R')) (whiskerLeftIso (((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerRightIso (k2Gen R' (assoc S S' S)) (((𝟙 (unitObj B) ⊗ₘ (𝟙 S ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (unitObj B) ⊗ₘ runit S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (unitObj B) ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))))) ≪⊗≫
    -- k2Gen at f3 = (cS ⊗ₘ 𝟙 S)
    whiskerLeftIso (cR) (whiskerLeftIso ((M ⊗ₘ 𝟙 R')) (whiskerLeftIso ((lunitInv S ⊗ₘ 𝟙 R')) (whiskerRightIso (k2Gen R' (cS ⊗ₘ 𝟙 S)) (((𝟙 (unitObj B) ⊗ₘ assoc S S' S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 S ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (unitObj B) ⊗ₘ runit S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (unitObj B) ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))) ≪⊗≫
    -- k2Gen at f2 = lunitInv S
    whiskerLeftIso (cR) (whiskerLeftIso ((M ⊗ₘ 𝟙 R')) (whiskerRightIso (k2Gen R' (lunitInv S)) (((𝟙 (unitObj B) ⊗ₘ (cS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (unitObj B) ⊗ₘ assoc S S' S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 S ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (unitObj B) ⊗ₘ runit S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (unitObj B) ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) ≪⊗≫
    -- k2Gen at f1 = M
    whiskerLeftIso (cR) (whiskerRightIso (k2Gen R' M) (((𝟙 (unitObj B) ⊗ₘ lunitInv S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (unitObj B) ⊗ₘ (cS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (unitObj B) ⊗ₘ assoc S S' S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 S ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (unitObj B) ⊗ₘ runit S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (unitObj B) ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) ≪⊗≫
    -- k3Gen at f7
    whiskerLeftIso (cR) (whiskerLeftIso ((lunitInv R ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ lunitInv S) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ (cS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ assoc S S' S) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ (𝟙 S ⊗ₘ eS)) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ runit S) ⊗ₘ 𝟙 R')) (whiskerRightIso (k3Gen cP N R') ((assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))))))))) ≪⊗≫
    -- k3Gen at f6
    whiskerLeftIso (cR) (whiskerLeftIso ((lunitInv R ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ lunitInv S) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ (cS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ assoc S S' S) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ (𝟙 S ⊗ₘ eS)) ⊗ₘ 𝟙 R')) (whiskerRightIso (k3Gen cP (runit S) R') (((𝟙 (P ⊗ P') ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))))))) ≪⊗≫
    -- k3Gen at f5
    whiskerLeftIso (cR) (whiskerLeftIso ((lunitInv R ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ lunitInv S) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ (cS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ assoc S S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (k3Gen cP (𝟙 S ⊗ₘ eS) R') (((𝟙 (P ⊗ P') ⊗ₘ runit S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))))))) ≪⊗≫
    -- k3Gen at f4
    whiskerLeftIso (cR) (whiskerLeftIso ((lunitInv R ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ lunitInv S) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ (cS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 R')) (whiskerRightIso (k3Gen cP (assoc S S' S) R') (((𝟙 (P ⊗ P') ⊗ₘ (𝟙 S ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ runit S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))))) ≪⊗≫
    -- k3Gen at f3
    whiskerLeftIso (cR) (whiskerLeftIso ((lunitInv R ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ lunitInv S) ⊗ₘ 𝟙 R')) (whiskerRightIso (k3Gen cP (cS ⊗ₘ 𝟙 S) R') (((𝟙 (P ⊗ P') ⊗ₘ assoc S S' S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 S ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ runit S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))))) ≪⊗≫
    -- k3Gen at f2
    whiskerLeftIso (cR) (whiskerLeftIso ((lunitInv R ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 R')) (whiskerRightIso (k3Gen cP (lunitInv S) R') (((𝟙 (P ⊗ P') ⊗ₘ (cS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ assoc S S' S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 S ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ runit S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))) ≪⊗≫
    -- k3Gen at f1
    whiskerLeftIso (cR) (whiskerLeftIso ((lunitInv R ⊗ₘ 𝟙 R')) (whiskerRightIso (k3Gen cP M R') (((𝟙 (P ⊗ P') ⊗ₘ lunitInv S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ (cS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ assoc S S' S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 S ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ runit S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) ≪⊗≫
    -- k4: lunitInvTensor
    whiskerLeftIso (cR) (whiskerRightIso (lunitInvTensor R R') (((cP ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ M) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ lunitInv S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ (cS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ assoc S S' S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 S ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ runit S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) ≪⊗≫
    -- k5
    whiskerRightIso (lunitInvNaturalityWeak cR) (assocInv (unitObj B) R R' ≫ ((cP ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ M) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ lunitInv S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ (cS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ assoc S S' S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 S ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ runit S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail) ≪⊗≫
    -- k6
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ cR)) (whiskerRightIso (k6Gen cP R R') (((𝟙 (P ⊗ P') ⊗ₘ M) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ lunitInv S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ (cS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ assoc S S' S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 S ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ runit S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) ≪⊗≫
    -- k7: unitBlockMerge
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (unitBlockMerge cP cR) (assocInv (P ⊗ P') R R' ≫ ((𝟙 (P ⊗ P') ⊗ₘ M) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ lunitInv S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ (cS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ assoc S S' S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 S ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ runit S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) ≪⊗≫
    -- k8Gen at f1
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cP ⊗ₘ cR)) (whiskerRightIso (k8Gen (P ⊗ P') M R') (((𝟙 (P ⊗ P') ⊗ₘ lunitInv S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ (cS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ assoc S S' S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 S ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ runit S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) ≪⊗≫
    -- k8Gen at f2
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cP ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerRightIso (k8Gen (P ⊗ P') (lunitInv S) R') (((𝟙 (P ⊗ P') ⊗ₘ (cS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ assoc S S' S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 S ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ runit S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))) ≪⊗≫
    -- k8Gen at f3
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cP ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (lunitInv S ⊗ₘ 𝟙 R'))) (whiskerRightIso (k8Gen (P ⊗ P') (cS ⊗ₘ 𝟙 S) R') (((𝟙 (P ⊗ P') ⊗ₘ assoc S S' S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 S ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ runit S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))))) ≪⊗≫
    -- k8Gen at f4
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cP ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (lunitInv S ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R'))) (whiskerRightIso (k8Gen (P ⊗ P') (assoc S S' S) R') (((𝟙 (P ⊗ P') ⊗ₘ (𝟙 S ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ runit S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))))) ≪⊗≫
    -- k8Gen at f5
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cP ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (lunitInv S ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (assoc S S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso (k8Gen (P ⊗ P') (𝟙 S ⊗ₘ eS) R') (((𝟙 (P ⊗ P') ⊗ₘ runit S) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))))))) ≪⊗≫
    -- k8Gen at f6
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cP ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (lunitInv S ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (assoc S S' S ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R'))) (whiskerRightIso (k8Gen (P ⊗ P') (runit S) R') (((𝟙 (P ⊗ P') ⊗ₘ N) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))))))) ≪⊗≫
    -- k8Gen at f7
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cP ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (lunitInv S ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (assoc S S' S ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (runit S ⊗ₘ 𝟙 R'))) (whiskerRightIso (k8Gen (P ⊗ P') N R') ((assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))))))))) ≪⊗≫
    Iso.refl _

/-- `coevMoveS` (`LowerLevels`) with free letters: the seven cells of `coevExtract` lifted into the slot `U_{P⊗P'} ⊗ (−)` and the two
merges. Text generated from the landed definition; `coevMoveS dR dS dP M N Q` is its instance by `rfl`. -/
def coevSGen :
    lunitInv (unitObj B) ≫ (cP ⊗ₘ cR) ≫ (𝟙 (P ⊗ P') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (lunitInv S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (assoc S S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (runit S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 R')) ≫ assocInv (P ⊗ P') P R' ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail ≅
      coevWordGen cR cS cP eS eP M N tail :=
  Iso.refl _ ≪⊗≫
    -- lift k2Gen R' M
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cP ⊗ₘ cR)) (whiskerRightIso (tensorLeftComp (P ⊗ P') ((M ⊗ₘ 𝟙 R')) ((lunitInv S ⊗ₘ 𝟙 R')) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (P ⊗ P'))) (k2Gen R' M)) ≪≫ (tensorLeftComp (P ⊗ P') ((lunitInv R ⊗ₘ 𝟙 R')) (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 R'))).symm) ((𝟙 (P ⊗ P') ⊗ₘ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (assoc S S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (runit S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 R')) ≫ assocInv (P ⊗ P') P R' ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) ≪⊗≫
    -- lift k3Gen cS M R'
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cP ⊗ₘ cR)) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (lunitInv R ⊗ₘ 𝟙 R'))) (whiskerRightIso (tensorLeftComp (P ⊗ P') (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 R')) (((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (P ⊗ P'))) (k3Gen cS M R')) ≪≫ (tensorLeftComp (P ⊗ P') (((cS ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R')) (((𝟙 (S ⊗ S') ⊗ₘ M) ⊗ₘ 𝟙 R'))).symm) ((𝟙 (P ⊗ P') ⊗ₘ (assoc S S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (runit S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 R')) ≫ assocInv (P ⊗ P') P R' ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))) ≪⊗≫
    -- lift lunitInvTensor R R'
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((cP ⊗ₘ cR)) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (P ⊗ P'))) (lunitInvTensor R R')) ≪≫ (tensorLeftComp (P ⊗ P') (lunitInv (R ⊗ R')) (assocInv (unitObj B) R R')).symm) ((𝟙 (P ⊗ P') ⊗ₘ ((cS ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((𝟙 (S ⊗ S') ⊗ₘ M) ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (assoc S S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (runit S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 R')) ≫ assocInv (P ⊗ P') P R' ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) ≪⊗≫
    -- k5 through C'_R
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (compTensorLeftId cP cR (lunitInv (R ⊗ R')) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl cP) (lunitInvNaturalityWeak cR)) ≪≫ (tensorIdCompLeft cP (lunitInv (unitObj B)) (𝟙 (unitObj B) ⊗ₘ cR)).symm) ((𝟙 (P ⊗ P') ⊗ₘ assocInv (unitObj B) R R') ≫ (𝟙 (P ⊗ P') ⊗ₘ ((cS ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((𝟙 (S ⊗ S') ⊗ₘ M) ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (assoc S S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (runit S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 R')) ≫ assocInv (P ⊗ P') P R' ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) ≪⊗≫
    -- lift k6Gen cS R R'
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((cP ⊗ₘ (𝟙 (unitObj B) ⊗ₘ cR))) (whiskerRightIso (tensorLeftComp (P ⊗ P') (assocInv (unitObj B) R R') (((cS ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R')) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (P ⊗ P'))) (k6Gen cS R R')) ≪≫ (tensorLeftComp (P ⊗ P') ((cS ⊗ₘ 𝟙 (R ⊗ R'))) (assocInv (S ⊗ S') R R')).symm) ((𝟙 (P ⊗ P') ⊗ₘ ((𝟙 (S ⊗ S') ⊗ₘ M) ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (assoc S S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (runit S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 R')) ≫ assocInv (P ⊗ P') P R' ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))) ≪⊗≫
    -- unitBlockMerge C'_S C'_R through C'_R
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerRightIso (compTensorLeftId cP (𝟙 (unitObj B) ⊗ₘ cR) (cS ⊗ₘ 𝟙 (R ⊗ R')) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl cP) (unitBlockMerge cS cR))) ((𝟙 (P ⊗ P') ⊗ₘ assocInv (S ⊗ S') R R') ≫ (𝟙 (P ⊗ P') ⊗ₘ ((𝟙 (S ⊗ S') ⊗ₘ M) ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (assoc S S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (runit S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 R')) ≫ assocInv (P ⊗ P') P R' ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) ≪⊗≫
    -- lift k8Gen (S ⊗ S') M R'
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((cP ⊗ₘ (cS ⊗ₘ cR))) (whiskerRightIso (tensorLeftComp (P ⊗ P') (assocInv (S ⊗ S') R R') (((𝟙 (S ⊗ S') ⊗ₘ M) ⊗ₘ 𝟙 R')) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (P ⊗ P'))) (k8Gen (S ⊗ S') M R')) ≪≫ (tensorLeftComp (P ⊗ P') ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (assocInv (S ⊗ S') S R')).symm) ((𝟙 (P ⊗ P') ⊗ₘ (assoc S S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (runit S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 R')) ≫ assocInv (P ⊗ P') P R' ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))) ≪⊗≫
    -- merge: the S-closing word
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((cP ⊗ₘ (cS ⊗ₘ cR))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ assocInv (S ⊗ S') S R')) (whiskerRightIso (tensorLeftComp₃ (P ⊗ P') (assoc S S' S ⊗ₘ 𝟙 R') ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R') (runit S ⊗ₘ 𝟙 R') ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (P ⊗ P'))) (tensorRightComp₃ (assoc S S' S) (𝟙 S ⊗ₘ eS) (runit S) R'))) ((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 R')) ≫ assocInv (P ⊗ P') P R' ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))))) ≪⊗≫
    -- merge: the P-closing word
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((cP ⊗ₘ (cS ⊗ₘ cR))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ assocInv (S ⊗ S') S R')) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (blockCloseGen eS S ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 R'))) (whiskerLeftIso (assocInv (P ⊗ P') P R') (whiskerRightIso (tensorRightComp₃ (assoc P P' P) (𝟙 P ⊗ₘ eP) (runit P) R') (tail))))))))) ≪⊗≫
    Iso.refl _

/-- `boxMoveN` (`LowerLevels`) with free letters: the `S`-closing split in the slot, `k9Gen`-`k12Gen` at `N` lifted, the join
`unitBlockMerge (N ⊗ U_{S'}) (M ⊗ U_{R'})` lifted, the `S`-closing re-merged at the carried `P`. Text generated from the landed
definition; `boxMoveN dR dS dP M N Q` is its instance by `rfl`. -/
def boxNGen :
    coevWordGen cR cS cP eS eP M N tail ≅
      lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (cP ⊗ₘ (cS ⊗ₘ cR)) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((N ⊗ₘ 𝟙 S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ assocInv (P ⊗ S') S R') ≫ (𝟙 (P ⊗ P') ⊗ₘ (blockCloseGen eS P ⊗ₘ 𝟙 R')) ≫ assocInv (P ⊗ P') P R' ≫ (blockCloseGen eP P ⊗ₘ 𝟙 R') ≫ tail :=
  Iso.refl _ ≪⊗≫
    -- the S-closing word split in the slot
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((cP ⊗ₘ (cS ⊗ₘ cR))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ assocInv (S ⊗ S') S R')) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (P ⊗ P'))) (tensorRightComp₃ (assoc S S' S) (𝟙 S ⊗ₘ eS) (runit S) R').symm) ≪≫ (tensorLeftComp₃ (P ⊗ P') (assoc S S' S ⊗ₘ 𝟙 R') ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R') (runit S ⊗ₘ 𝟙 R')).symm) ((𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 R')) ≫ assocInv (P ⊗ P') P R' ≫ (blockCloseGen eP P ⊗ₘ 𝟙 R') ≫ tail)))))) ≪⊗≫
    -- lift k9Gen N R'
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((cP ⊗ₘ (cS ⊗ₘ cR))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ assocInv (S ⊗ S') S R')) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (assoc S S' S ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R'))) (whiskerRightIso (tensorLeftComp (P ⊗ P') ((runit S ⊗ₘ 𝟙 R')) ((N ⊗ₘ 𝟙 R')) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (P ⊗ P'))) (k9Gen N R')) ≪≫ (tensorLeftComp (P ⊗ P') (((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R')) ((runit P ⊗ₘ 𝟙 R'))).symm) (assocInv (P ⊗ P') P R' ≫ (blockCloseGen eP P ⊗ₘ 𝟙 R') ≫ tail)))))))) ≪⊗≫
    -- lift k10Gen E'_S N R'
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((cP ⊗ₘ (cS ⊗ₘ cR))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ assocInv (S ⊗ S') S R')) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (assoc S S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso (tensorLeftComp (P ⊗ P') (((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) (((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R')) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (P ⊗ P'))) (k10Gen eS N R')) ≪≫ (tensorLeftComp (P ⊗ P') (((N ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R')) (((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R'))).symm) ((𝟙 (P ⊗ P') ⊗ₘ (runit P ⊗ₘ 𝟙 R')) ≫ assocInv (P ⊗ P') P R' ≫ (blockCloseGen eP P ⊗ₘ 𝟙 R') ≫ tail))))))) ≪⊗≫
    -- lift k11Gen S' S N R'
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((cP ⊗ₘ (cS ⊗ₘ cR))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ assocInv (S ⊗ S') S R')) (whiskerRightIso (tensorLeftComp (P ⊗ P') ((assoc S S' S ⊗ₘ 𝟙 R')) (((N ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R')) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (P ⊗ P'))) (k11Gen S' S N R')) ≪≫ (tensorLeftComp (P ⊗ P') ((((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ((assoc P S' S ⊗ₘ 𝟙 R'))).symm) ((𝟙 (P ⊗ P') ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (runit P ⊗ₘ 𝟙 R')) ≫ assocInv (P ⊗ P') P R' ≫ (blockCloseGen eP P ⊗ₘ 𝟙 R') ≫ tail)))))) ≪⊗≫
    -- lift k12Gen S' S N R'
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((cP ⊗ₘ (cS ⊗ₘ cR))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')))) (whiskerRightIso (tensorLeftComp (P ⊗ P') (assocInv (S ⊗ S') S R') ((((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (P ⊗ P'))) (k12Gen S' S N R')) ≪≫ (tensorLeftComp (P ⊗ P') (((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) (assocInv (P ⊗ S') S R')).symm) ((𝟙 (P ⊗ P') ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (runit P ⊗ₘ 𝟙 R')) ≫ assocInv (P ⊗ P') P R' ≫ (blockCloseGen eP P ⊗ₘ 𝟙 R') ≫ tail))))) ≪⊗≫
    -- lift unitBlockMerge (N ⊗ U_{S'}) (M ⊗ U_{R'})
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((cP ⊗ₘ (cS ⊗ₘ cR))) (whiskerRightIso (tensorLeftComp (P ⊗ P') ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (P ⊗ P'))) (unitBlockMerge (N ⊗ₘ 𝟙 S') (M ⊗ₘ 𝟙 R')))) ((𝟙 (P ⊗ P') ⊗ₘ assocInv (P ⊗ S') S R') ≫ (𝟙 (P ⊗ P') ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (runit P ⊗ₘ 𝟙 R')) ≫ assocInv (P ⊗ P') P R' ≫ (blockCloseGen eP P ⊗ₘ 𝟙 R') ≫ tail)))) ≪⊗≫
    -- merge: the S-closing word at the carried P
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((cP ⊗ₘ (cS ⊗ₘ cR))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ ((N ⊗ₘ 𝟙 S') ⊗ₘ (M ⊗ₘ 𝟙 R')))) (whiskerLeftIso ((𝟙 (P ⊗ P') ⊗ₘ assocInv (P ⊗ S') S R')) (whiskerRightIso (tensorLeftComp₃ (P ⊗ P') (assoc P S' S ⊗ₘ 𝟙 R') ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') (runit P ⊗ₘ 𝟙 R') ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (P ⊗ P'))) (tensorRightComp₃ (assoc P S' S) (𝟙 P ⊗ₘ eS) (runit P) R'))) (assocInv (P ⊗ P') P R' ≫ (blockCloseGen eP P ⊗ₘ 𝟙 R') ≫ tail)))))) ≪⊗≫
    Iso.refl _

end Words

end Cattrace.MonoidalBicategory
