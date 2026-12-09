import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCells2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper

/-!
# The nested-coevaluation identity of the sort_bot levels lemma, generic form — the UPPER side (G1°; the statement)

DAG node `lem_three_block_openings_sort_bot_upper_levels` (G2 hand su), the part "G1° — nested coevaluation extraction": the mirror, under
the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5: the dual on the LEFT, `a ↔ a•`, `L ↔ R`, the slot `(−) ⊗ U_{P'⊗P}` for
`U_{P⊗P'} ⊗ (−)`, every landed cell ↔ its `…Mirror`, `k6Gen ↔ k16Gen`), of lv's `SortBotLevelsCoevGen` (a58ed237: bc's cut of 2026-11-14,
**G1 = the coevaluation level + N's box move**), generated from the LANDED text by `lean/.sandbox/G2/sort_upper/gen/gen_all.py` — a token-level
mirror of lv's text for the hand-written isomorphisms, letter substitution on `UpperLevels` (5aed4ff3) for the generated ones, the two
cross-checked where both exist. The bottom route of the upper three-block opening extracts the coevaluation of the middle pair `S` first (at
the outer strand `R'`, `kappaMirror`'s k2°-k8° at `M`), moves the front `F3° = N ⊙ R•_P ⊙ (U_P ⊗ C'_P)` of the composite box past the
`S`-closing (`k9MirrorGen`-`k12MirrorGen` at its three factors), and extracts the coevaluation of the inner pair `P` INSIDE the slot
`C'_R ⊗ (−)`, at the strand `S'`, where `R•_P` is absorbed by `C'_S` (`innerOpenMirror`'s k2°-k8° at `N`); the canonical opening
(`UpperLevels`) extracts `C'_P` first, at the strand `R'`, where `R•_P` is absorbed by `C'_R` (`coevMovePMirror`), then `C'_S` inside
`(−) ⊗ U_{P'⊗P}` (`coevMoveSMirror`), then moves `N` past the `S`-closing inside that slot (`boxMoveNMirror`). The two agree up to the
renesting of the prefix, the coevaluations and the boxes and the slot→carried reading of the `S`-closing at `P' ⊗ P` (`nestedCoevConvMirror`,
`SortBotLevelsConvMirror`). Everything is stated here with FREE 1-cells over `[MonoidalBicategoryWeak B]`: the shadow data enter only through
their coevaluations `cR, cS, cP`, the evaluations `eS, eP`, and the tail `tail = (1 ⊗ Q) ⊙ b_{R',R} ⊙ E'_R` of the word, so the instance on
the route's cells is by `rfl` (`k3Mirror dR dS M = k3MirrorGen dR.dual dS.coev M`, `k5Mirror dR = runitInvNaturalityWeak dR.coev`,
`k6Mirror dR dS = k16Gen dR.dual R dS.coev`, `k8Mirror dR dS M = k8MirrorGen dR.dual M (dS.dual ⊗ S)`, `blockCloseMirror dS S =
blockCloseMirrorGen dS.ev S`, all definitional) except at (k2°), where rightB's `k2MirrorGen` is a `postcompNaturality` cell and the bridge
is the landed `k2Mirror_eq_k2MirrorGen` (`SortBotLevelsCoevMirror`).

* `coevExtractMirror cR cS M` — the generic coevaluation extraction, `kappaMirror`'s k2°-k8° (= `innerOpenMirror`'s) with the data free:
  `C'_R ⊙ (1 ⊗ M) ⊙ (1 ⊗ R•_S) ⊙ (1 ⊗ (U_S ⊗ C'_S)) ≅ R•_I ⊙ (C'_R ⊗ C'_S) ⊙ ((1 ⊗ M) ⊗ U_{S'⊗S}) ⊙ a_{R',S,S'⊗S}`.
* `splitWordGenMirror`, `coevWordGenMirror`, `boxNWordGenMirror`, `nestedCoevTargetMirror` — the words W1°, W2°, W2a° (`boxMoveNMirror`'s target)
  and `T_G1°` (both sides' target) with free letters.
* `nestedCoevLHSMirror` — the left side: `coevExtractMirror` at `M`, the twelve box-moving cells at `N`, `R•_P`, `U_P ⊗ C'_P` (column-major), the
  merge of the three carried factors, the interchange with the passive `1 ⊗ M` (k13° at `F3°` and `unitBlockMerge⁻¹` in one cell), the slot entry,
  `coevExtractMirror` at `N` inside `C'_R ⊗ (−)`, the distribution `tensorIdCompLeft⁻¹`, `compTensorLeftId⁻¹`, `tensorLeftComp⁻¹` as in
  `omegaBotOpenMirror`, `blockInterchange` at `a` and `unitBlockMerge` at the `N`-block (`omegaBotOpenRestMirror` without `f'°`).
* `coevPGenMirror`, `coevSGenMirror`, `boxNGenMirror` — `coevMovePMirror`, `coevMoveSMirror`, `boxMoveNMirror` of `UpperLevels` (5aed4ff3) with the
  letters free, generated from the landed text by substitution, so `coevMovePMirror dR dS dP M N Q = coevPGenMirror dR.coev dS.coev dP.coev
  dS.ev dP.ev M N ((𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)` by `rfl`.

The identity itself (`nestedCoevLHSMirror = coevPGenMirror ≪≫ coevSGenMirror ≪≫ boxNGenMirror ≪≫ nestedCoevConvMirror`) is stated in
`SortBotLevelsCoevEqMirror` (node `lem_three_block_openings_sort_bot_upper_levels_coev`). Source: Campbell–Ponto, proof of Proposition 6.11,
Figure 6.14 (`iterated_traces.tex` l. 1111), read for the upper side (the second shadow of Theorem 6.18, l. 1244); by the coherence theorem
for monoidal bicategories (Gurski) the two sides, parallel composites of constraint 2-cells on free 1-cells, are equal; the proof is by hand.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Struct

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- The naturality of `R•` at a 1-cell `c`, in the orientation of `kappaMirror`'s (k5°): `c ⊙ R•_{X'} ≅ R•_X ⊙ (c ⊗ U_I)`
(`Cattrace.ShadowDatum.k5Mirror dR = runitInvNaturalityWeak dR.coev` definitionally). Mirror of lv's `lunitInvNaturalityWeak`; a `def`, so
that `bicategory` treats its `hom` as an atom and `≪⊗≫` sees the stated boundary. -/
def runitInvNaturalityWeak {X X' : B} (c : X ⟶ X') : c ≫ runitInv X' ≅ runitInv X ≫ (c ⊗ₘ 𝟙 (unitObj B)) :=
  (runitEquiv B).inv.naturality c

end Struct

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The closing word of an opened pair with the evaluation free, upper side: `a•_{A,A',Z} ⊙ (e ⊗ U_Z) ⊙ L_Z : A ⊗ (A' ⊗ Z) ⟶ Z`
(`Cattrace.ShadowDatum.blockCloseMirror dY Z = blockCloseMirrorGen dY.ev Z` definitionally). Mirror of lv's `blockCloseGen`. -/
abbrev blockCloseMirrorGen {A A' : B} (e : A ⊗ A' ⟶ unitObj B) (Z : B) : A ⊗ (A' ⊗ Z) ⟶ Z :=
  assocInv A A' Z ≫ (e ⊗ₘ 𝟙 Z) ≫ lunit Z

section Extract

variable {R R' S S' : B} (cR : unitObj B ⟶ R' ⊗ R) (cS : unitObj B ⟶ S' ⊗ S) (M : R ⟶ S)

/-- The generic coevaluation extraction, upper side: the cells k2°-k8° of `Cattrace.ShadowDatum.kappaMirror` (= those of `innerOpenMirror`)
with the data free — `R•_S` past `M` (`k2MirrorGen`), `U ⊗ C'_S` past `M` (`k3MirrorGen`), `1 ⊗ R•_R ≅ R•_{R'⊗R} ⊙ a` (`runitInvTensor`),
`R•` past `C'_R` (the naturality of `R•`, k5°), `a` past `U ⊗ C'_S` (`k16Gen`, the mirror of `k6Gen`), the two coevaluations merged
(`blockUnitMerge`), `a` past `M` (`k8MirrorGen`): `C'_R ⊙ (1 ⊗ M) ⊙ (1 ⊗ R•_S) ⊙ (1 ⊗ (U_S ⊗ C'_S)) ≅ R•_I ⊙ (C'_R ⊗ C'_S) ⊙
((1 ⊗ M) ⊗ U_{S'⊗S}) ⊙ a_{R',S,S'⊗S}`, each cell under the factors before it, glued by `≪⊗≫`. Mirror of lv's `coevExtract`. -/
def coevExtractMirror :
    cR ≫ (𝟙 R' ⊗ₘ M) ≫ (𝟙 R' ⊗ₘ runitInv S) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS)) ≅
      runitInv (unitObj B) ≫ (cR ⊗ₘ cS) ≫ ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R' S (S' ⊗ S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso cR (whiskerRightIso (k2MirrorGen R' M) (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS))) ≪⊗≫
    whiskerLeftIso cR (whiskerLeftIso (𝟙 R' ⊗ₘ runitInv R) (k3MirrorGen R' cS M)) ≪⊗≫
    whiskerLeftIso cR (whiskerRightIso (runitInvTensor R' R) ((𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ cS)) ≫ (𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (S' ⊗ S))))) ≪⊗≫
    whiskerRightIso (runitInvNaturalityWeak cR) (assoc R' R (unitObj B) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ cS)) ≫ (𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (S' ⊗ S)))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ 𝟙 (unitObj B)) (whiskerRightIso (k16Gen R' R cS) (𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (S' ⊗ S))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (blockUnitMerge cR cS) (assoc R' R (S' ⊗ S) ≫ (𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (S' ⊗ S))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (k8MirrorGen R' M (S' ⊗ S))) ≪⊗≫
    Iso.refl _

end Extract

section Words

variable {R R' S S' P P' V : B} (cR : unitObj B ⟶ R' ⊗ R) (cS : unitObj B ⟶ S' ⊗ S) (cP : unitObj B ⟶ P' ⊗ P)
  (eS : S ⊗ S' ⟶ unitObj B) (eP : P ⊗ P' ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P) (tail : R' ⊗ P ⟶ V)

/-- The level word W1° (`Upper.splitWordMirror`) with free letters: the fourteen whiskered factors at the strand `R'`. -/
abbrev splitWordGenMirror : unitObj B ⟶ V :=
    cR ≫ (𝟙 R' ⊗ₘ M) ≫ (𝟙 R' ⊗ₘ runitInv S) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS)) ≫
    (𝟙 R' ⊗ₘ assocInv S S' S) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ lunit S) ≫
    (𝟙 R' ⊗ₘ N) ≫ (𝟙 R' ⊗ₘ runitInv P) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫
    (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫
    tail

/-- The level word W2° (`Upper.coevWordMirror`) with free letters. -/
abbrev coevWordGenMirror : unitObj B ⟶ V :=
    runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((cR ⊗ₘ cS) ⊗ₘ cP) ≫
    (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫
    (assoc R' S (S' ⊗ S) ⊗ₘ 𝟙 (P' ⊗ P)) ≫
    ((𝟙 R' ⊗ₘ blockCloseMirrorGen eS S) ⊗ₘ 𝟙 (P' ⊗ P)) ≫
    ((𝟙 R' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc R' P (P' ⊗ P) ≫
    (𝟙 R' ⊗ₘ blockCloseMirrorGen eP P) ≫ tail

/-- The word W2a°, the target of `boxMoveNMirror` (the `N`-box joined, the `S`-closing at the carried `P` inside the slot), with free letters. -/
abbrev boxNWordGenMirror : unitObj B ⟶ V :=
  runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((cR ⊗ₘ cS) ⊗ₘ cP) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc R' P (P' ⊗ P) ≫ (𝟙 R' ⊗ₘ blockCloseMirrorGen eP P) ≫ tail

/-- The target `T_G1°` of both sides of G1°: the prefix `R•_I ⊙ (U_I ⊗ R•_I)`, the coevaluations `C'_R ⊗ (C'_S ⊗ C'_P)`, the boxes
`(1_{R'} ⊗ M) ⊗ ((1_{S'} ⊗ N) ⊗ U_{P'⊗P})` (right-nested, as the bottom route creates them), `U_{R'⊗S} ⊗ a_{S',P,P'⊗P}`, and the
`S`-closing in CARRIED form at `X° = P ⊗ (P' ⊗ P)` — `a_{R',S,S'⊗X°} ⊙ (1 ⊗ a•_{S,S',X°}) ⊙ (1 ⊗ (E'_S ⊗ U_{X°})) ⊙ (1 ⊗ L_{X°})` —
then the untouched `P`-closing `(1 ⊗ a•_P) ⊙ (1 ⊗ (E'_P ⊗ U_P)) ⊙ (1 ⊗ L_P)` and the tail. Mirror of lv's `nestedCoevTarget`. -/
abbrev nestedCoevTargetMirror : unitObj B ⟶ V :=
  runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (cR ⊗ₘ (cS ⊗ₘ cP)) ≫ ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail

/-- **The left side of G1°** (the mirror of bc's cut): `splitWordGenMirror ≅ nestedCoevTargetMirror` — `coevExtractMirror` at `M` (the
`S`-pair's coevaluation to the front at the strand `R'`), the box-moving cells `k9MirrorGen`, `k10MirrorGen`, `k11MirrorGen`, `k12MirrorGen`
at `N`, then at `R•_P`, then at `U_P ⊗ C'_P` (the `S`-closing passes the front `F3° = N ⊙ R•_P ⊙ (U_P ⊗ C'_P)` of the composite box, one factor
at a time), the three carried factors merged (`tensorLeftComp` twice, strand `R' ⊗ S`), the passive `1 ⊗ M` past `1_{S'} ⊗ F3°`
(`blockInterchange⁻¹`: `kappaMirror`'s k13° at `F3°` followed by `omegaBotOpenMirror`'s `unitBlockMerge⁻¹`), `C'_S ⊙ (1_{S'} ⊗ F3°)` isolated
inside `C'_R ⊗ (−)` (`compTensorLeftId`), `coevExtractMirror` at `N` inside the slot at the strand `S'` (`innerOpenMirror`'s k2°-k8°), the
opened word distributed (`tensorIdCompLeft⁻¹`, `compTensorLeftId⁻¹`, `tensorLeftComp⁻¹`, as `omegaBotOpenMirror`), and the passive block
back past `a` and merged with the `N`-block (`blockInterchange`, `unitBlockMerge`, as `omegaBotOpenRestMirror`). Every cell under the
factors before it, glued by `≪⊗≫`. Token-level mirror of lv's `nestedCoevLHS` (`gen/gen_all.py`). -/
def nestedCoevLHSMirror : splitWordGenMirror cR cS cP eS eP M N tail ≅ nestedCoevTargetMirror cR cS cP eS eP M N tail :=
  Iso.refl _ ≪⊗≫
    -- (1) the S-pair's coevaluation to the front past M: kappaMirror's k2°-k8° at M
    whiskerRightIso (coevExtractMirror cR cS M) ((𝟙 R' ⊗ₘ assocInv S S' S) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ lunit S) ≫ (𝟙 R' ⊗ₘ N) ≫ (𝟙 R' ⊗ₘ runitInv P) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail) ≪⊗≫
    -- (2) N past L_S
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (whiskerLeftIso (assoc R' S (S' ⊗ S)) (whiskerLeftIso (𝟙 R' ⊗ₘ assocInv S S' S) (whiskerLeftIso (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)) (whiskerRightIso (k9MirrorGen R' N) ((𝟙 R' ⊗ₘ runitInv P) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))))))) ≪⊗≫
    -- N past E'_S ⊗ U_S
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (whiskerLeftIso (assoc R' S (S' ⊗ S)) (whiskerLeftIso (𝟙 R' ⊗ₘ assocInv S S' S) (whiskerRightIso (k10MirrorGen R' eS N) ((𝟙 R' ⊗ₘ lunit P) ≫ (𝟙 R' ⊗ₘ runitInv P) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)))))) ≪⊗≫
    -- N past a•_S
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (whiskerLeftIso (assoc R' S (S' ⊗ S)) (whiskerRightIso (k11MirrorGen R' S S' N) ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ (𝟙 R' ⊗ₘ runitInv P) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))))) ≪⊗≫
    -- N past a
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (whiskerRightIso (k12MirrorGen R' S S' N) ((𝟙 R' ⊗ₘ assocInv S S' P) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ (𝟙 R' ⊗ₘ runitInv P) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)))) ≪⊗≫
    -- (3) R•_P past L_P
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) (whiskerLeftIso (assoc R' S (S' ⊗ P)) (whiskerLeftIso (𝟙 R' ⊗ₘ assocInv S S' P) (whiskerLeftIso (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) (whiskerRightIso (k9MirrorGen R' (runitInv P)) ((𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)))))))) ≪⊗≫
    -- R•_P past E'_S ⊗ U_P
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) (whiskerLeftIso (assoc R' S (S' ⊗ P)) (whiskerLeftIso (𝟙 R' ⊗ₘ assocInv S S' P) (whiskerRightIso (k10MirrorGen R' eS (runitInv P)) ((𝟙 R' ⊗ₘ lunit (P ⊗ unitObj B)) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))))))) ≪⊗≫
    -- R•_P past a•_P
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) (whiskerLeftIso (assoc R' S (S' ⊗ P)) (whiskerRightIso (k11MirrorGen R' S S' (runitInv P)) ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ unitObj B))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ unitObj B)) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)))))) ≪⊗≫
    -- R•_P past a
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) (whiskerRightIso (k12MirrorGen R' S S' (runitInv P)) ((𝟙 R' ⊗ₘ assocInv S S' (P ⊗ unitObj B)) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ unitObj B))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ unitObj B)) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))))) ≪⊗≫
    -- (4) U_P ⊗ C'_P past L_{P⊗I}
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ runitInv P)) (whiskerLeftIso (assoc R' S (S' ⊗ (P ⊗ unitObj B))) (whiskerLeftIso (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ unitObj B)) (whiskerLeftIso (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ unitObj B))) (whiskerRightIso (k9MirrorGen R' (𝟙 P ⊗ₘ cP)) ((𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))))))))) ≪⊗≫
    -- U_P ⊗ C'_P past E'_S ⊗ U
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ runitInv P)) (whiskerLeftIso (assoc R' S (S' ⊗ (P ⊗ unitObj B))) (whiskerLeftIso (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ unitObj B)) (whiskerRightIso (k10MirrorGen R' eS (𝟙 P ⊗ₘ cP)) ((𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)))))))) ≪⊗≫
    -- U_P ⊗ C'_P past a•
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ runitInv P)) (whiskerLeftIso (assoc R' S (S' ⊗ (P ⊗ unitObj B))) (whiskerRightIso (k11MirrorGen R' S S' (𝟙 P ⊗ₘ cP)) ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))))))) ≪⊗≫
    -- U_P ⊗ C'_P past a
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ runitInv P)) (whiskerRightIso (k12MirrorGen R' S S' (𝟙 P ⊗ₘ cP)) ((𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)))))) ≪⊗≫
    -- (5) the three carried factors merged at the strand S ⊗ R'
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) (whiskerRightIso (tensorLeftComp (R' ⊗ S) (𝟙 S' ⊗ₘ runitInv P) (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ cP))) (assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (whiskerRightIso (tensorLeftComp (R' ⊗ S) (𝟙 S' ⊗ₘ N) ((𝟙 S' ⊗ₘ runitInv P) ≫ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ cP)))) (assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)))) ≪⊗≫
    -- (6) the passive M-block past the carried front F3 (k13 at F3 and unitBlockMerge⁻¹ in one)
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerRightIso (blockInterchange (𝟙 R' ⊗ₘ M) ((𝟙 S' ⊗ₘ N) ≫ (𝟙 S' ⊗ₘ runitInv P) ≫ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ cP)))).symm (assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))) ≪⊗≫
    -- (7) C'_S ⊙ F3 isolated inside the slot C'_R ⊗ (−)
    whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (compTensorLeftId cR cS ((𝟙 S' ⊗ₘ N) ≫ (𝟙 S' ⊗ₘ runitInv P) ≫ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ cP)))) (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ (P ⊗ (P' ⊗ P)))) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)) ≪⊗≫
    -- (8) the P-pair's coevaluation to the front past N, inside the slot at the strand S' (innerOpenMirror's k2°-k8° at N)
    whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl cR) (coevExtractMirror cS cP N))) (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ (P ⊗ (P' ⊗ P)))) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)) ≪⊗≫
    -- (9) the opened word distributed: R•_I out
    whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (tensorIdCompLeft cR (runitInv (unitObj B)) ((cS ⊗ₘ cP) ≫ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc S' P (P' ⊗ P))).symm (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ (P ⊗ (P' ⊗ P)))) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)) ≪⊗≫
    -- C'_S ⊗ C'_P out
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerRightIso (compTensorLeftId cR (cS ⊗ₘ cP) (((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc S' P (P' ⊗ P))).symm (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ (P ⊗ (P' ⊗ P)))) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))) ≪⊗≫
    -- the N-block and a as separate factors
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ (cS ⊗ₘ cP)) (whiskerRightIso (tensorLeftComp (R' ⊗ R) ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P)) (assoc S' P (P' ⊗ P))).symm (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ (P ⊗ (P' ⊗ P)))) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)))) ≪⊗≫
    -- (10) the passive M-block back past a and merged with the N-block
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ (cS ⊗ₘ cP)) (whiskerLeftIso (𝟙 (R' ⊗ R) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerRightIso (blockInterchange (𝟙 R' ⊗ₘ M) (assoc S' P (P' ⊗ P))) (assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ (cS ⊗ₘ cP)) (whiskerRightIso (unitBlockMerge (𝟙 R' ⊗ₘ M) ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) ((𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)))) ≪⊗≫
    Iso.refl _

/-- `coevMovePMirror` (`UpperLevels`) with free letters, generated from the landed text by letter substitution (`gen/gen_all.py` in this hand's sandbox),
so that `coevMovePMirror dR dS dP M N Q = coevPGenMirror dR.coev dS.coev dP.coev dS.ev dP.ev M N (upperTail dR Q)` is an instance by `rfl`
(`SortBotLevelsCoevMirror`). CELL_ORDER §1a mirrored: the coevaluation of `P` to the front at the seven factors of `F°` (25 cells): `k2MirrorGen` at f₇ … f₁, `k3MirrorGen cP`
at f₇ … f₁, `runitInvTensor R' R`, `runitInvNaturalityWeak cR`, `k16Gen R' R cP`, `blockUnitMerge C'_R C'_P`, `k8MirrorGen (−) (P' ⊗ P)` at f₁ … f₇ (first factor
first, as adjacency forces). Mirror of `coevMoveP`. -/
def coevPGenMirror :
    splitWordGenMirror cR cS cP eS eP M N tail ≅
      runitInv (unitObj B) ≫ (cR ⊗ₘ cP) ≫ ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ runitInv S) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ assocInv S S' S) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit S) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc R' P (P' ⊗ P) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail :=
  Iso.refl _ ≪⊗≫
    -- k2MirrorGen at f°7
    whiskerLeftIso (cR) (whiskerLeftIso ((𝟙 R' ⊗ₘ M)) (whiskerLeftIso ((𝟙 R' ⊗ₘ runitInv S)) (whiskerLeftIso ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS))) (whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv S S' S)) (whiskerLeftIso ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S))) (whiskerLeftIso ((𝟙 R' ⊗ₘ lunit S)) (whiskerRightIso (k2MirrorGen R' N) ((𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)))))))) ≪⊗≫
    -- k2MirrorGen at f°6
    whiskerLeftIso (cR) (whiskerLeftIso ((𝟙 R' ⊗ₘ M)) (whiskerLeftIso ((𝟙 R' ⊗ₘ runitInv S)) (whiskerLeftIso ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS))) (whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv S S' S)) (whiskerLeftIso ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S))) (whiskerRightIso (k2MirrorGen R' (lunit S)) ((𝟙 R' ⊗ₘ (N ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))))))) ≪⊗≫
    -- k2MirrorGen at f°5
    whiskerLeftIso (cR) (whiskerLeftIso ((𝟙 R' ⊗ₘ M)) (whiskerLeftIso ((𝟙 R' ⊗ₘ runitInv S)) (whiskerLeftIso ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS))) (whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv S S' S)) (whiskerRightIso (k2MirrorGen R' (eS ⊗ₘ 𝟙 S)) ((𝟙 R' ⊗ₘ (lunit S ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 R' ⊗ₘ (N ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)))))) ≪⊗≫
    -- k2MirrorGen at f°4
    whiskerLeftIso (cR) (whiskerLeftIso ((𝟙 R' ⊗ₘ M)) (whiskerLeftIso ((𝟙 R' ⊗ₘ runitInv S)) (whiskerLeftIso ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS))) (whiskerRightIso (k2MirrorGen R' (assocInv S S' S)) ((𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 R' ⊗ₘ (lunit S ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 R' ⊗ₘ (N ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))))) ≪⊗≫
    -- k2MirrorGen at f°3
    whiskerLeftIso (cR) (whiskerLeftIso ((𝟙 R' ⊗ₘ M)) (whiskerLeftIso ((𝟙 R' ⊗ₘ runitInv S)) (whiskerRightIso (k2MirrorGen R' (𝟙 S ⊗ₘ cS)) ((𝟙 R' ⊗ₘ (assocInv S S' S ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 R' ⊗ₘ (lunit S ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 R' ⊗ₘ (N ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)))) ≪⊗≫
    -- k2MirrorGen at f°2
    whiskerLeftIso (cR) (whiskerLeftIso ((𝟙 R' ⊗ₘ M)) (whiskerRightIso (k2MirrorGen R' (runitInv S)) ((𝟙 R' ⊗ₘ ((𝟙 S ⊗ₘ cS) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 R' ⊗ₘ (assocInv S S' S ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 R' ⊗ₘ (lunit S ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 R' ⊗ₘ (N ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))) ≪⊗≫
    -- k2MirrorGen at f°1
    whiskerLeftIso (cR) (whiskerRightIso (k2MirrorGen R' M) ((𝟙 R' ⊗ₘ (runitInv S ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 R' ⊗ₘ ((𝟙 S ⊗ₘ cS) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 R' ⊗ₘ (assocInv S S' S ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 R' ⊗ₘ (lunit S ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 R' ⊗ₘ (N ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)) ≪⊗≫
    -- k3MirrorGen at f°7
    whiskerLeftIso (cR) (whiskerLeftIso ((𝟙 R' ⊗ₘ runitInv R)) (whiskerLeftIso ((𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (unitObj B)))) (whiskerLeftIso ((𝟙 R' ⊗ₘ (runitInv S ⊗ₘ 𝟙 (unitObj B)))) (whiskerLeftIso ((𝟙 R' ⊗ₘ ((𝟙 S ⊗ₘ cS) ⊗ₘ 𝟙 (unitObj B)))) (whiskerLeftIso ((𝟙 R' ⊗ₘ (assocInv S S' S ⊗ₘ 𝟙 (unitObj B)))) (whiskerLeftIso ((𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 (unitObj B)))) (whiskerLeftIso ((𝟙 R' ⊗ₘ (lunit S ⊗ₘ 𝟙 (unitObj B)))) (whiskerRightIso (k3MirrorGen R' cP N) ((𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))))))))) ≪⊗≫
    -- k3MirrorGen at f°6
    whiskerLeftIso (cR) (whiskerLeftIso ((𝟙 R' ⊗ₘ runitInv R)) (whiskerLeftIso ((𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (unitObj B)))) (whiskerLeftIso ((𝟙 R' ⊗ₘ (runitInv S ⊗ₘ 𝟙 (unitObj B)))) (whiskerLeftIso ((𝟙 R' ⊗ₘ ((𝟙 S ⊗ₘ cS) ⊗ₘ 𝟙 (unitObj B)))) (whiskerLeftIso ((𝟙 R' ⊗ₘ (assocInv S S' S ⊗ₘ 𝟙 (unitObj B)))) (whiskerLeftIso ((𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 (unitObj B)))) (whiskerRightIso (k3MirrorGen R' cP (lunit S)) ((𝟙 R' ⊗ₘ (N ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)))))))) ≪⊗≫
    -- k3MirrorGen at f°5
    whiskerLeftIso (cR) (whiskerLeftIso ((𝟙 R' ⊗ₘ runitInv R)) (whiskerLeftIso ((𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (unitObj B)))) (whiskerLeftIso ((𝟙 R' ⊗ₘ (runitInv S ⊗ₘ 𝟙 (unitObj B)))) (whiskerLeftIso ((𝟙 R' ⊗ₘ ((𝟙 S ⊗ₘ cS) ⊗ₘ 𝟙 (unitObj B)))) (whiskerLeftIso ((𝟙 R' ⊗ₘ (assocInv S S' S ⊗ₘ 𝟙 (unitObj B)))) (whiskerRightIso (k3MirrorGen R' cP (eS ⊗ₘ 𝟙 S)) ((𝟙 R' ⊗ₘ (lunit S ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (N ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))))))) ≪⊗≫
    -- k3MirrorGen at f°4
    whiskerLeftIso (cR) (whiskerLeftIso ((𝟙 R' ⊗ₘ runitInv R)) (whiskerLeftIso ((𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (unitObj B)))) (whiskerLeftIso ((𝟙 R' ⊗ₘ (runitInv S ⊗ₘ 𝟙 (unitObj B)))) (whiskerLeftIso ((𝟙 R' ⊗ₘ ((𝟙 S ⊗ₘ cS) ⊗ₘ 𝟙 (unitObj B)))) (whiskerRightIso (k3MirrorGen R' cP (assocInv S S' S)) ((𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (lunit S ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (N ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)))))) ≪⊗≫
    -- k3MirrorGen at f°3
    whiskerLeftIso (cR) (whiskerLeftIso ((𝟙 R' ⊗ₘ runitInv R)) (whiskerLeftIso ((𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (unitObj B)))) (whiskerLeftIso ((𝟙 R' ⊗ₘ (runitInv S ⊗ₘ 𝟙 (unitObj B)))) (whiskerRightIso (k3MirrorGen R' cP (𝟙 S ⊗ₘ cS)) ((𝟙 R' ⊗ₘ (assocInv S S' S ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (lunit S ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (N ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))))) ≪⊗≫
    -- k3MirrorGen at f°2
    whiskerLeftIso (cR) (whiskerLeftIso ((𝟙 R' ⊗ₘ runitInv R)) (whiskerLeftIso ((𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (unitObj B)))) (whiskerRightIso (k3MirrorGen R' cP (runitInv S)) ((𝟙 R' ⊗ₘ ((𝟙 S ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (assocInv S S' S ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (lunit S ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (N ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)))) ≪⊗≫
    -- k3MirrorGen at f°1
    whiskerLeftIso (cR) (whiskerLeftIso ((𝟙 R' ⊗ₘ runitInv R)) (whiskerRightIso (k3MirrorGen R' cP M) ((𝟙 R' ⊗ₘ (runitInv S ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ ((𝟙 S ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (assocInv S S' S ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (lunit S ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (N ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))) ≪⊗≫
    -- k4°: runitInvTensor
    whiskerLeftIso (cR) (whiskerRightIso (runitInvTensor R' R) ((𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (runitInv S ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ ((𝟙 S ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (assocInv S S' S ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (lunit S ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (N ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)) ≪⊗≫
    -- k5°
    whiskerRightIso (runitInvNaturalityWeak cR) (assoc R' R (unitObj B) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (runitInv S ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ ((𝟙 S ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (assocInv S S' S ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (lunit S ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (N ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail) ≪⊗≫
    -- k6°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((cR ⊗ₘ 𝟙 (unitObj B))) (whiskerRightIso (k16Gen R' R cP) ((𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (runitInv S ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ ((𝟙 S ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (assocInv S S' S ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (lunit S ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (N ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))) ≪⊗≫
    -- k7°: blockUnitMerge
    whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (blockUnitMerge cR cP) (assoc R' R (P' ⊗ P) ≫ (𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (runitInv S ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ ((𝟙 S ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (assocInv S S' S ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (lunit S ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (N ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)) ≪⊗≫
    -- k8MirrorGen at f°1
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((cR ⊗ₘ cP)) (whiskerRightIso (k8MirrorGen R' M (P' ⊗ P)) ((𝟙 R' ⊗ₘ (runitInv S ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ ((𝟙 S ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (assocInv S S' S ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (lunit S ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (N ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))) ≪⊗≫
    -- k8MirrorGen at f°2
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((cR ⊗ₘ cP)) (whiskerLeftIso (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerRightIso (k8MirrorGen R' (runitInv S) (P' ⊗ P)) ((𝟙 R' ⊗ₘ ((𝟙 S ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (assocInv S S' S ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (lunit S ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (N ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)))) ≪⊗≫
    -- k8MirrorGen at f°3
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((cR ⊗ₘ cP)) (whiskerLeftIso (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (((𝟙 R' ⊗ₘ runitInv S) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerRightIso (k8MirrorGen R' (𝟙 S ⊗ₘ cS) (P' ⊗ P)) ((𝟙 R' ⊗ₘ (assocInv S S' S ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (lunit S ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (N ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))))) ≪⊗≫
    -- k8MirrorGen at f°4
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((cR ⊗ₘ cP)) (whiskerLeftIso (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (((𝟙 R' ⊗ₘ runitInv S) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS)) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerRightIso (k8MirrorGen R' (assocInv S S' S) (P' ⊗ P)) ((𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (lunit S ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (N ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)))))) ≪⊗≫
    -- k8MirrorGen at f°5
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((cR ⊗ₘ cP)) (whiskerLeftIso (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (((𝟙 R' ⊗ₘ runitInv S) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS)) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (((𝟙 R' ⊗ₘ assocInv S S' S) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerRightIso (k8MirrorGen R' (eS ⊗ₘ 𝟙 S) (P' ⊗ P)) ((𝟙 R' ⊗ₘ (lunit S ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (N ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))))))) ≪⊗≫
    -- k8MirrorGen at f°6
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((cR ⊗ₘ cP)) (whiskerLeftIso (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (((𝟙 R' ⊗ₘ runitInv S) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS)) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (((𝟙 R' ⊗ₘ assocInv S S' S) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerRightIso (k8MirrorGen R' (lunit S) (P' ⊗ P)) ((𝟙 R' ⊗ₘ (N ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)))))))) ≪⊗≫
    -- k8MirrorGen at f°7
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((cR ⊗ₘ cP)) (whiskerLeftIso (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (((𝟙 R' ⊗ₘ runitInv S) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS)) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (((𝟙 R' ⊗ₘ assocInv S S' S) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (((𝟙 R' ⊗ₘ lunit S) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerRightIso (k8MirrorGen R' N (P' ⊗ P)) ((𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))))))))) ≪⊗≫
    Iso.refl _

/-- `coevMoveSMirror` (`UpperLevels`) with free letters, generated from the landed text by letter substitution (`gen/gen_all.py` in this hand's sandbox),
so that `coevMoveSMirror dR dS dP M N Q = coevSGenMirror dR.coev dS.coev dP.coev dS.ev dP.ev M N (upperTail dR Q)` is an instance by `rfl`
(`SortBotLevelsCoevMirror`). CELL_ORDER §1b mirrored: the coevaluation of `S` to the front inside the RIGHT slot `(−) ⊗ U_{P'⊗P}` — `innerOpenMirror`'s cells after (w1°) lifted
(`tensorRightComp ≪≫ map₂Iso (c ×ₘ refl) ≪≫ tensorRightComp⁻¹`; `k5°` and `blockUnitMerge C'_R C'_S` through `C'_P` by `compTensorRightId`/`tensorIdCompRight`),
then the two merges `coevWordMirror` asks for. Mirror of `coevMoveS`. -/
def coevSGenMirror :
    runitInv (unitObj B) ≫ (cR ⊗ₘ cP) ≫ ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ runitInv S) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ assocInv S S' S) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit S) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc R' P (P' ⊗ P) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail ≅
      coevWordGenMirror cR cS cP eS eP M N tail :=
  Iso.refl _ ≪⊗≫
    -- lift k2MirrorGen R' M
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((cR ⊗ₘ cP)) (whiskerRightIso (tensorRightComp ((𝟙 R' ⊗ₘ M)) ((𝟙 R' ⊗ₘ runitInv S)) (P' ⊗ P) ≪≫ (tensorFun B).map₂Iso (Iso.prod (k2MirrorGen R' M) (Iso.refl (𝟙 (P' ⊗ P)))) ≪≫ (tensorRightComp ((𝟙 R' ⊗ₘ runitInv R)) ((𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (unitObj B)))) (P' ⊗ P)).symm) (((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ assocInv S S' S) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit S) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc R' P (P' ⊗ P) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))) ≪⊗≫
    -- lift k3MirrorGen R' cS M
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((cR ⊗ₘ cP)) (whiskerLeftIso (((𝟙 R' ⊗ₘ runitInv R) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerRightIso (tensorRightComp ((𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (unitObj B)))) ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS))) (P' ⊗ P) ≪≫ (tensorFun B).map₂Iso (Iso.prod (k3MirrorGen R' cS M) (Iso.refl (𝟙 (P' ⊗ P)))) ≪≫ (tensorRightComp ((𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ cS))) ((𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (S' ⊗ S)))) (P' ⊗ P)).symm) (((𝟙 R' ⊗ₘ assocInv S S' S) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit S) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc R' P (P' ⊗ P) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)))) ≪⊗≫
    -- lift runitInvTensor R' R
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((cR ⊗ₘ cP)) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (runitInvTensor R' R) (Iso.refl (𝟙 (P' ⊗ P)))) ≪≫ (tensorRightComp (runitInv (R' ⊗ R)) (assoc R' R (unitObj B)) (P' ⊗ P)).symm) (((𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ cS)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (S' ⊗ S))) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ assocInv S S' S) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit S) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc R' P (P' ⊗ P) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))) ≪⊗≫
    -- k5° through C'_R
    whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (compTensorRightId cP cR (runitInv (R' ⊗ R)) ≪≫ (tensorFun B).map₂Iso (Iso.prod (runitInvNaturalityWeak cR) (Iso.refl cP)) ≪≫ (tensorIdCompRight cP (runitInv (unitObj B)) (cR ⊗ₘ 𝟙 (unitObj B))).symm) ((assoc R' R (unitObj B) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ cS)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (S' ⊗ S))) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ assocInv S S' S) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit S) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc R' P (P' ⊗ P) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)) ≪⊗≫
    -- lift k16Gen R' R cS
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cR ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ cP)) (whiskerRightIso (tensorRightComp (assoc R' R (unitObj B)) ((𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ cS))) (P' ⊗ P) ≪≫ (tensorFun B).map₂Iso (Iso.prod (k16Gen R' R cS) (Iso.refl (𝟙 (P' ⊗ P)))) ≪≫ (tensorRightComp ((𝟙 (R' ⊗ R) ⊗ₘ cS)) (assoc R' R (S' ⊗ S)) (P' ⊗ P)).symm) (((𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (S' ⊗ S))) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ assocInv S S' S) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit S) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc R' P (P' ⊗ P) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)))) ≪⊗≫
    -- blockUnitMerge C'_R C'_S through C'_P
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerRightIso (compTensorRightId cP (cR ⊗ₘ 𝟙 (unitObj B)) (𝟙 (R' ⊗ R) ⊗ₘ cS) ≪≫ (tensorFun B).map₂Iso (Iso.prod (blockUnitMerge cR cS) (Iso.refl cP))) ((assoc R' R (S' ⊗ S) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (S' ⊗ S))) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ assocInv S S' S) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit S) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc R' P (P' ⊗ P) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))) ≪⊗≫
    -- lift k8MirrorGen R' M (S' ⊗ S)
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cR ⊗ₘ cS) ⊗ₘ cP)) (whiskerRightIso (tensorRightComp (assoc R' R (S' ⊗ S)) ((𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (S' ⊗ S)))) (P' ⊗ P) ≪≫ (tensorFun B).map₂Iso (Iso.prod (k8MirrorGen R' M (S' ⊗ S)) (Iso.refl (𝟙 (P' ⊗ P)))) ≪≫ (tensorRightComp (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S))) (assoc R' S (S' ⊗ S)) (P' ⊗ P)).symm) (((𝟙 R' ⊗ₘ assocInv S S' S) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit S) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc R' P (P' ⊗ P) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)))) ≪⊗≫
    -- merge: the S-closing word in the slot
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cR ⊗ₘ cS) ⊗ₘ cP)) (whiskerLeftIso ((((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso ((assoc R' S (S' ⊗ S) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerRightIso (tensorRightComp₃ (𝟙 R' ⊗ₘ assocInv S S' S) (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)) (𝟙 R' ⊗ₘ lunit S) (P' ⊗ P) ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorLeftComp₃ R' (assocInv S S' S) (eS ⊗ₘ 𝟙 S) (lunit S)) (Iso.refl (𝟙 (P' ⊗ P))))) (((𝟙 R' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc R' P (P' ⊗ P) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)))))) ≪⊗≫
    -- merge: the P-closing word
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cR ⊗ₘ cS) ⊗ₘ cP)) (whiskerLeftIso ((((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso ((assoc R' S (S' ⊗ S) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (((𝟙 R' ⊗ₘ blockCloseMirrorGen eS S) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (((𝟙 R' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (assoc R' P (P' ⊗ P)) (whiskerRightIso (tensorLeftComp₃ R' (assocInv P P' P) (eP ⊗ₘ 𝟙 P) (lunit P)) (tail))))))))) ≪⊗≫
    Iso.refl _

/-- `boxMoveNMirror` (`UpperLevels`) with free letters, generated from the landed text by letter substitution (`gen/gen_all.py` in this hand's sandbox),
so that `boxMoveNMirror dR dS dP M N Q = boxNGenMirror dR.coev dS.coev dP.coev dS.ev dP.ev M N (upperTail dR Q)` is an instance by `rfl`
(`SortBotLevelsCoevMirror`). CELL_ORDER §2a mirrored: the box `N` before the closing word of `S`, inside the right slot — the `S`-closing split back, the lifted
`k9MirrorGen`, `k10MirrorGen E'_S`, `k11MirrorGen S S'`, `k12MirrorGen S S'` at `N`, the lifted join `blockUnitMerge (U_{R'} ⊗ M) (U_{S'} ⊗ N)`, the
`S`-closing re-merged at the carried `P`. Mirror of `boxMoveN`. -/
def boxNGenMirror :
    coevWordGenMirror cR cS cP eS eP M N tail ≅
      runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((cR ⊗ₘ cS) ⊗ₘ cP) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc R' P (P' ⊗ P) ≫ (𝟙 R' ⊗ₘ blockCloseMirrorGen eP P) ≫ tail :=
  Iso.refl _ ≪⊗≫
    -- the S-closing word split in the slot
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cR ⊗ₘ cS) ⊗ₘ cP)) (whiskerLeftIso ((((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso ((assoc R' S (S' ⊗ S) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (tensorLeftComp₃ R' (assocInv S S' S) (eS ⊗ₘ 𝟙 S) (lunit S)).symm (Iso.refl (𝟙 (P' ⊗ P)))) ≪≫ (tensorRightComp₃ (𝟙 R' ⊗ₘ assocInv S S' S) (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)) (𝟙 R' ⊗ₘ lunit S) (P' ⊗ P)).symm) (((𝟙 R' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc R' P (P' ⊗ P) ≫ (𝟙 R' ⊗ₘ blockCloseMirrorGen eP P) ≫ tail)))))) ≪⊗≫
    -- lift k9MirrorGen N
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cR ⊗ₘ cS) ⊗ₘ cP)) (whiskerLeftIso ((((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso ((assoc R' S (S' ⊗ S) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (((𝟙 R' ⊗ₘ assocInv S S' S) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerRightIso (tensorRightComp ((𝟙 R' ⊗ₘ lunit S)) ((𝟙 R' ⊗ₘ N)) (P' ⊗ P) ≪≫ (tensorFun B).map₂Iso (Iso.prod (k9MirrorGen R' N) (Iso.refl (𝟙 (P' ⊗ P)))) ≪≫ (tensorRightComp ((𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ N))) ((𝟙 R' ⊗ₘ lunit P)) (P' ⊗ P)).symm) (assoc R' P (P' ⊗ P) ≫ (𝟙 R' ⊗ₘ blockCloseMirrorGen eP P) ≫ tail)))))))) ≪⊗≫
    -- lift k10MirrorGen E'_S N
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cR ⊗ₘ cS) ⊗ₘ cP)) (whiskerLeftIso ((((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso ((assoc R' S (S' ⊗ S) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (((𝟙 R' ⊗ₘ assocInv S S' S) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerRightIso (tensorRightComp ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S))) ((𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ N))) (P' ⊗ P) ≪≫ (tensorFun B).map₂Iso (Iso.prod (k10MirrorGen R' eS N) (Iso.refl (𝟙 (P' ⊗ P)))) ≪≫ (tensorRightComp ((𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ N))) ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P))) (P' ⊗ P)).symm) (((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc R' P (P' ⊗ P) ≫ (𝟙 R' ⊗ₘ blockCloseMirrorGen eP P) ≫ tail))))))) ≪⊗≫
    -- lift k11MirrorGen S S' N
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cR ⊗ₘ cS) ⊗ₘ cP)) (whiskerLeftIso ((((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso ((assoc R' S (S' ⊗ S) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerRightIso (tensorRightComp ((𝟙 R' ⊗ₘ assocInv S S' S)) ((𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ N))) (P' ⊗ P) ≪≫ (tensorFun B).map₂Iso (Iso.prod (k11MirrorGen R' S S' N) (Iso.refl (𝟙 (P' ⊗ P)))) ≪≫ (tensorRightComp ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ N)))) ((𝟙 R' ⊗ₘ assocInv S S' P)) (P' ⊗ P)).symm) (((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc R' P (P' ⊗ P) ≫ (𝟙 R' ⊗ₘ blockCloseMirrorGen eP P) ≫ tail)))))) ≪⊗≫
    -- lift k12MirrorGen S S' N
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cR ⊗ₘ cS) ⊗ₘ cP)) (whiskerLeftIso ((((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerRightIso (tensorRightComp (assoc R' S (S' ⊗ S)) ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ N)))) (P' ⊗ P) ≪≫ (tensorFun B).map₂Iso (Iso.prod (k12MirrorGen R' S S' N) (Iso.refl (𝟙 (P' ⊗ P)))) ≪≫ (tensorRightComp ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N))) (assoc R' S (S' ⊗ P)) (P' ⊗ P)).symm) (((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc R' P (P' ⊗ P) ≫ (𝟙 R' ⊗ₘ blockCloseMirrorGen eP P) ≫ tail))))) ≪⊗≫
    -- lift blockUnitMerge (U_{R'} ⊗ M) (U_{S'} ⊗ N)
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cR ⊗ₘ cS) ⊗ₘ cP)) (whiskerRightIso (tensorRightComp ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) (P' ⊗ P) ≪≫ (tensorFun B).map₂Iso (Iso.prod (blockUnitMerge (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ N)) (Iso.refl (𝟙 (P' ⊗ P))))) ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc R' P (P' ⊗ P) ≫ (𝟙 R' ⊗ₘ blockCloseMirrorGen eP P) ≫ tail)))) ≪⊗≫
    -- merge: the S-closing word at the carried P
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cR ⊗ₘ cS) ⊗ₘ cP)) (whiskerLeftIso ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerRightIso (tensorRightComp₃ (𝟙 R' ⊗ₘ assocInv S S' P) (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) (𝟙 R' ⊗ₘ lunit P) (P' ⊗ P) ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorLeftComp₃ R' (assocInv S S' P) (eS ⊗ₘ 𝟙 P) (lunit P)) (Iso.refl (𝟙 (P' ⊗ P))))) (assoc R' P (P' ⊗ P) ≫ (𝟙 R' ⊗ₘ blockCloseMirrorGen eP P) ≫ tail)))))) ≪⊗≫
    Iso.refl _

end Words

end Cattrace.MonoidalBicategory
