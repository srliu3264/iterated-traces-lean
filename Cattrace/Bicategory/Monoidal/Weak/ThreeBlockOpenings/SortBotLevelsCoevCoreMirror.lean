import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevCoreGlue2Mirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevCoreGlue3Mirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevCoreGlue4Mirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevCoreGlue5Mirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevCoreGlue6Mirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevCore

/-!
# MIRROR — The core identity of G1 (step (E))

DAG node `lem_three_block_openings_sort_bot_upper_levels_coev` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of lv's
`SortBotLevelsCoevCore` (8e5d2e92), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror; (E) the core glue of `leftComposite_closed_core`'s coev half, part `Core`, on the upper side).
The Lean text is authoritative; the paragraph below is lv's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). Prepared in su's sandbox (lean/.sandbox/G2/sort_upper) to land right behind the lower module.

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv). After (C) (`nestedCoevRHS_eq`) and (D) (`nestedCoevLHS_split`,
`sLevelGen_eq`) the node reduces to the **core**: the remainder of the left side (`remainderGen`: `R•_P` and `U_P ⊗ C'_P` past the split
`S`-closing word and `a`, the carried factors merged, the passive `M`-block past the carried front, `C'_S ⊙ F3` isolated in `C'_R ⊗ (−)`,
`coevExtractMirror` at `N` in the slot, the opened word distributed, the passive block back) equals the join and the merge at the carried `P`
(`sLevelJoinGen`), `pextMirror` at the moved prefix, `slotOutGenMirror` and `Conv`. Both ends are fixed (`sPrefixGen₀ ⊙ Ψ` and `nestedCoevTargetMirror`);
every cell is named.

Proof. (E0) `core_rhs_eq` (`SortBotLevelsCoevFrame`) writes the right side as ten cells, `core_rhs_hom` at the hom level. (G1)
`core_front_rebracket` (`SortBotLevelsCoevCoreGlue`): `pextMirror` at `sPrefixGen₀` is `pextMirror` at the rebracketed prefix
`(sPrefixGen₂ ⊙ a) ⊙ (a ⊙ e ⊙ r)` (`pextMirror_natural` along `rconsIso`), and the split of the rebracketed word is `map₂_rconsIso_wordSplitIso`.
(B1) `pext_closing` (`SortBotLevelsCoevClosing`) and (B2) `pextF₂_assocInv` (`SortBotLevelsCoevPeelAssoc`) expand `pextMirror` at that prefix into
`k9MirrorGen`–`k12MirrorGen` at `R•_P` and at `U_P ⊗ C'_P`, `pextF₁` at `sPrefixGen₂` and the tensorators of the closing (`core_glue_1`–`core_glue_7`,
`SortBotLevelsCoevCoreGlue2`). The tensorators cancel against G1's inverse ones after `whisker_exchange` on disjoint letters, and
`slotToCarriedGenMirror`, `prefixRegroupNoFMirror` of E0 against their inverses from B1, B2 (`core_glue_8`–`core_glue_22`, `SortBotLevelsCoevCoreGlue3`–`5`).
What remains after `k9MirrorGen`–`k12MirrorGen` is the left side of (B345) `pextF₁_box` (`SortBotLevelsCoevBoxCut`), whose right side is `remainderGen`'s
cells (5)–(10); `k12MirrorGen (R•_P)` is exchanged before `k9MirrorGen`–`k11MirrorGen (U_P ⊗ C'_P)` (`core_glue_23`, `core_glue_24`) and `remainderGen_hom`
closes by coherence (`SortBotLevelsCoevCoreGlue6`).
Source: Campbell–Ponto, proof of Proposition 6.11.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

variable {R R' S S' P P' V : B} (cR : unitObj B ⟶ R' ⊗ R) (cS : unitObj B ⟶ S' ⊗ S) (cP : unitObj B ⟶ P' ⊗ P) (eS : S ⊗ S' ⟶ unitObj B)
  (eP : P ⊗ P' ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P) (tail : R' ⊗ P ⟶ V)

/-- Mirror of `remainderGen_eq_core` (`SortBotLevelsCoevCore`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **(E) The core identity of G1**: the remainder of the left side equals the join and the merge at the carried `P`, `pextMirror` at the moved
prefix, `slotOutGenMirror` and `Conv`. Proof: `core_rhs_eq_mirror`, `ext`, then `remainderGenMirror_hom`, `core_glue_1_mirror`–`core_glue_24_mirror` and
`core_rhs_hom_mirror`. -/
theorem remainderGenMirror_eq_core :
    remainderGenMirror cR cS cP eS eP M N tail =
      Iso.refl _ ≪⊗≫
      whiskerRightIso (sLevelJoinGenMirror cR cS eS M N) (pSuffixGenMirror cP eP tail) ≪⊗≫
      whiskerRightIso (pextMirror (sPrefixGenMirror' cR cS eS M N) cP) (pClosingTailGenMirror eP tail) ≪⊗≫
      slotOutGenMirror cR cS cP eS eP M N tail ≪⊗≫
      nestedCoevConvMirror cR cS cP eS eP M N tail := by
  rw [core_rhs_eq_mirror]
  ext
  exact (remainderGenMirror_hom cR cS cP eS eP M N tail).trans (((core_glue_1_mirror cR cS cP eS eP M N tail).trans ((core_glue_2_mirror cR cS cP eS eP M N tail).trans ((core_glue_3_mirror cR cS cP eS eP M N tail).trans ((core_glue_4_mirror cR cS cP eS eP M N tail).trans ((core_glue_5_mirror cR cS cP eS eP M N tail).trans ((core_glue_6_mirror cR cS cP eS eP M N tail).trans ((core_glue_7_mirror cR cS cP eS eP M N tail).trans ((core_glue_8_mirror cR cS cP eS eP M N tail).trans ((core_glue_9_mirror cR cS cP eS eP M N tail).trans ((core_glue_10_mirror cR cS cP eS eP M N tail).trans ((core_glue_11_mirror cR cS cP eS eP M N tail).trans ((core_glue_12_mirror cR cS cP eS eP M N tail).trans ((core_glue_13_mirror cR cS cP eS eP M N tail).trans ((core_glue_14_mirror cR cS cP eS eP M N tail).trans ((core_glue_15_mirror cR cS cP eS eP M N tail).trans ((core_glue_16_mirror cR cS cP eS eP M N tail).trans ((core_glue_17_mirror cR cS cP eS eP M N tail).trans ((core_glue_18_mirror cR cS cP eS eP M N tail).trans ((core_glue_19_mirror cR cS cP eS eP M N tail).trans ((core_glue_20_mirror cR cS cP eS eP M N tail).trans ((core_glue_21_mirror cR cS cP eS eP M N tail).trans ((core_glue_22_mirror cR cS cP eS eP M N tail).trans ((core_glue_23_mirror cR cS cP eS eP M N tail).trans (core_glue_24_mirror cR cS cP eS eP M N tail)))))))))))))))))))))))).symm.trans (core_rhs_hom_mirror cR cS cP eS eP M N tail).symm)

end Cattrace.MonoidalBicategory
