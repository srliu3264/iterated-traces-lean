import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevRHSMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevWalkMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevSplit

/-!
# MIRROR — The left side of G1 split at the `S`-level core (G1, step (D))

DAG node `lem_three_block_openings_sort_bot_upper_levels_coev` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of lv's
`SortBotLevelsCoevSplit` (7bdf8bfd), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror; the left side of G1° split at the `S`-level core).
The Lean text is authoritative; the paragraph below is lv's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). Prepared in su's sandbox (lean/.sandbox/G2/sort_upper) to land right behind the lower module.

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv). `sLevelGenMirror` is the core `sLevelCoreGen` (`coevExtractMirror` at `M`,
`k9MirrorGen`–`k12MirrorGen` at `N`) followed by `sLevelJoinGen` (the join of the two boxes, the merge of the `S`-closing word at the carried `P`) —
its merge and split of the `S`-closing word at `S` cancel (`sLevelGen_eq`). The left side `nestedCoevLHSMirror` is the core, with the suffix `Ψ`
behind, followed by `remainderGen`, its cells (3)–(10) verbatim (`nestedCoevLHS_split`, coherence: the same cells in the same order). What
remains for the node is the core identity (E): `remainderGen = sLevelJoinGen ▷ Ψ ; pextMirror sPrefixGenMirror' C'_P ▷ … ; slotOutGenMirror ; Conv`
(`nestedCoevRHS_eq` gives the right side in that form).
Source: Campbell–Ponto, proof of Proposition 6.11.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section Core

variable {R R' S S' P P' : B} (cR : unitObj B ⟶ R' ⊗ R) (cS : unitObj B ⟶ S' ⊗ S) (eS : S ⊗ S' ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P)

/-- Mirror of `sPrefixGen₀` (`SortBotLevelsCoevSplit`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The prefix after the core of the `S`-level moves (`coevExtractMirror` at `M`, `k9MirrorGen`–`k12MirrorGen` at `N`): the two boxes not yet joined, the
`S`-closing word split at the carried `P`. -/
abbrev sPrefixGen₀Mirror :
    unitObj B ⟶
      R' ⊗ P :=
  runitInv (unitObj B) ≫ (cR ⊗ₘ cS) ≫ ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) ≫ assoc R' S (S' ⊗ P) ≫ (𝟙 R' ⊗ₘ assocInv S S' P) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P)

/-- Mirror of `sLevelCoreGen` (`SortBotLevelsCoevSplit`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The core of `sLevelGenMirror`: `coevExtractMirror` at `M`, then `k9MirrorGen`–`k12MirrorGen` at `N` (`sLevelGenMirror` without the merge/split of the `S`-closing word
at `S`, the join and the merge at the carried `P`); the cells of `nestedCoevLHSMirror` (1)–(2) on the prefix. -/
def sLevelCoreGenMirror :
    sPrefixGenMirror cR cS eS M N ≅
      sPrefixGen₀Mirror cR cS eS M N :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (coevExtractMirror cR cS M) ((𝟙 R' ⊗ₘ assocInv S S' S) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ lunit S) ≫ (𝟙 R' ⊗ₘ N)) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (whiskerLeftIso (assoc R' S (S' ⊗ S)) (whiskerLeftIso (𝟙 R' ⊗ₘ assocInv S S' S) (whiskerLeftIso (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)) (k9MirrorGen R' N)))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (whiskerLeftIso (assoc R' S (S' ⊗ S)) (whiskerLeftIso (𝟙 R' ⊗ₘ assocInv S S' S) (whiskerRightIso (k10MirrorGen R' eS N) (𝟙 R' ⊗ₘ lunit P)))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (whiskerLeftIso (assoc R' S (S' ⊗ S)) (whiskerRightIso (k11MirrorGen R' S S' N) ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P)))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (whiskerRightIso (k12MirrorGen R' S S' N) ((𝟙 R' ⊗ₘ assocInv S S' P) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P))))) ≪⊗≫
    Iso.refl _

/-- Mirror of `sLevelJoinGen` (`SortBotLevelsCoevSplit`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The join of the two boxes and the merge of the `S`-closing word at the carried `P`: `sLevelGenMirror`'s last two cells. -/
def sLevelJoinGenMirror :
    sPrefixGen₀Mirror cR cS eS M N ≅
      sPrefixGenMirror' cR cS eS M N :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerRightIso (blockUnitMerge (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ N)) (assoc R' S (S' ⊗ P) ≫ (𝟙 R' ⊗ₘ assocInv S S' P) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P)))) ≪⊗≫
    -- the S-closing word merged at the carried P
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerLeftIso ((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) (whiskerLeftIso (assoc R' S (S' ⊗ P)) (tensorLeftComp₃ R' (assocInv S S' P) (eS ⊗ₘ 𝟙 P) (lunit P))))) ≪⊗≫
    Iso.refl _

/-- Mirror of `sLevelGen_eq` (`SortBotLevelsCoevSplit`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `sLevelGenMirror` is its core followed by the join and the merge: the merge and the split of the `S`-closing word at `S` cancel. -/
theorem sLevelGenMirror_eq :
    sLevelGenMirror cR cS eS M N =
      sLevelCoreGenMirror cR cS eS M N ≪≫ sLevelJoinGenMirror cR cS eS M N := by
  ext
  rw [Iso.trans_hom, sLevelGenMirror_hom]
  have e : runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ◁ (assoc R' S (S' ⊗ S) ◁ ((tensorLeftComp₃ R' (assocInv S S' S) (eS ⊗ₘ 𝟙 S) (lunit S)).hom ▷ (𝟙 R' ⊗ₘ N))))) ≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ◁ (assoc R' S (S' ⊗ S) ◁ ((tensorLeftComp₃ R' (assocInv S S' S) (eS ⊗ₘ 𝟙 S) (lunit S)).inv ▷ (𝟙 R' ⊗ₘ N))))) = 𝟙 _ := by
    simp only [← whiskerLeft_comp, hom_inv_whiskerRight, whiskerLeft_id]
  rw [reassoc_of% e]
  simp only [sLevelCoreGenMirror, sLevelJoinGenMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp, Category.comp_id, Category.assoc]
  bicategory

end Core

section Remainder

variable {R R' S S' P P' V : B} (cR : unitObj B ⟶ R' ⊗ R) (cS : unitObj B ⟶ S' ⊗ S) (cP : unitObj B ⟶ P' ⊗ P) (eS : S ⊗ S' ⟶ unitObj B)
  (eP : P ⊗ P' ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P) (tail : R' ⊗ P ⟶ V)

/-- Mirror of `remainderGen` (`SortBotLevelsCoevSplit`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The remainder of the left side after the core**: `nestedCoevLHSMirror`'s cells (3)–(10) verbatim — `R•_P` and `U_P ⊗ C'_P` past the split
`S`-closing word and `a` (`k9MirrorGen`–`k12MirrorGen`), the three carried factors merged, the passive `M`-block past the carried front, `C'_S ⊙ F3`
isolated inside `C'_R ⊗ (−)`, `coevExtractMirror` at `N` in the slot, the opened word distributed, the passive block back past `a` and merged with
the `N`-block. -/
def remainderGenMirror :
    sPrefixGen₀Mirror cR cS eS M N ≫ pSuffixGenMirror cP eP tail ≅
      nestedCoevTargetMirror cR cS cP eS eP M N tail :=
  Iso.refl _ ≪⊗≫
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
    -- (6) the passive M-block past the carried front F3 (k13 at F3 and blockUnitMerge⁻¹ in one)
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cS) (whiskerRightIso (blockInterchange (𝟙 R' ⊗ₘ M) ((𝟙 S' ⊗ₘ N) ≫ (𝟙 S' ⊗ₘ runitInv P) ≫ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ cP)))).symm (assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))) ≪⊗≫
    -- (7) C'_S ⊙ F3 isolated inside the slot C'_R ⊗ (−)
    whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (compTensorLeftId cR cS ((𝟙 S' ⊗ₘ N) ≫ (𝟙 S' ⊗ₘ runitInv P) ≫ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ cP)))) (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ (P ⊗ (P' ⊗ P)))) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)) ≪⊗≫
    -- (8) the P-pair's coevaluation to the front past N, inside the slot at the strand S' (innerOpenMirror's k2Mirror°-k8Mirror° at N)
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

/-- Mirror of `nestedCoevLHS_split` (`SortBotLevelsCoevSplit`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **(D) The left side of G1 is the core on the prefix followed by the remainder** (the same twenty-three cells in the same order). -/
theorem nestedCoevLHSMirror_split :
    nestedCoevLHSMirror cR cS cP eS eP M N tail =
      Iso.refl _ ≪⊗≫
      whiskerRightIso (sLevelCoreGenMirror cR cS eS M N) (pSuffixGenMirror cP eP tail) ≪⊗≫
      remainderGenMirror cR cS cP eS eP M N tail := by
  ext
  simp only [nestedCoevLHSMirror, sLevelCoreGenMirror, remainderGenMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.id_comp, Category.comp_id]
  bicategory

end Remainder

end Cattrace.MonoidalBicategory
