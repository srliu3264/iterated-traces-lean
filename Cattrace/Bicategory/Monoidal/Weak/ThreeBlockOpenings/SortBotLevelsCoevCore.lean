import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevCoreGlue2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevCoreGlue3
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevCoreGlue4
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevCoreGlue5
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevCoreGlue6

/-!
# The core identity of G1 (step (E))

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv). After (C) (`nestedCoevRHS_eq`) and (D) (`nestedCoevLHS_split`,
`sLevelGen_eq`) the node reduces to the **core**: the remainder of the left side (`remainderGen`: `L•_P` and `C'_P ⊗ U_P` past the split
`S`-closing word and `a•`, the carried factors merged, the passive `M`-block past the carried front, `C'_S ⊙ F3` isolated in `(−) ⊗ C'_R`,
`coevExtract` at `N` in the slot, the opened word distributed, the passive block back) equals the join and the merge at the carried `P`
(`sLevelJoinGen`), `pext` at the moved prefix, `slotOutGen` and `Conv`. Both ends are fixed (`sPrefixGen₀ ⊙ Ψ` and `nestedCoevTarget`);
every cell is named.

Proof. (E0) `core_rhs_eq` (`SortBotLevelsCoevFrame`) writes the right side as ten cells, `core_rhs_hom` at the hom level. (G1)
`core_front_rebracket` (`SortBotLevelsCoevCoreGlue`): `pext` at `sPrefixGen₀` is `pext` at the rebracketed prefix
`(sPrefixGen₂ ⊙ a•) ⊙ (a ⊙ e ⊙ r)` (`pext_natural` along `rconsIso`), and the split of the rebracketed word is `map₂_rconsIso_wordSplitIso`.
(B1) `pext_closing` (`SortBotLevelsCoevClosing`) and (B2) `pextF₂_assocInv` (`SortBotLevelsCoevPeelAssoc`) expand `pext` at that prefix into
`k9Gen`–`k12Gen` at `L•_P` and at `C'_P ⊗ U_P`, `pextF₁` at `sPrefixGen₂` and the tensorators of the closing (`core_glue_1`–`core_glue_7`,
`SortBotLevelsCoevCoreGlue2`). The tensorators cancel against G1's inverse ones after `whisker_exchange` on disjoint letters, and
`slotToCarriedGen`, `prefixRegroupNoF` of E0 against their inverses from B1, B2 (`core_glue_8`–`core_glue_22`, `SortBotLevelsCoevCoreGlue3`–`5`).
What remains after `k9Gen`–`k12Gen` is the left side of (B345) `pextF₁_box` (`SortBotLevelsCoevBoxCut`), whose right side is `remainderGen`'s
cells (5)–(10); `k12Gen (L•_P)` is exchanged before `k9Gen`–`k11Gen (C'_P ⊗ U_P)` (`core_glue_23`, `core_glue_24`) and `remainderGen_hom`
closes by coherence (`SortBotLevelsCoevCoreGlue6`).
Source: Campbell–Ponto, proof of Proposition 6.11.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

variable {R R' S S' P P' V : B} (cR : unitObj B ⟶ R ⊗ R') (cS : unitObj B ⟶ S ⊗ S') (cP : unitObj B ⟶ P ⊗ P')
  (eS : S' ⊗ S ⟶ unitObj B) (eP : P' ⊗ P ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P) (tail : P ⊗ R' ⟶ V)

/-- **(E) The core identity of G1**: the remainder of the left side equals the join and the merge at the carried `P`, `pext` at the moved
prefix, `slotOutGen` and `Conv`. Proof: `core_rhs_eq`, `ext`, then `remainderGen_hom`, `core_glue_1`–`core_glue_24` and
`core_rhs_hom`. -/
theorem remainderGen_eq_core :
    remainderGen cR cS cP eS eP M N tail =
      Iso.refl _ ≪⊗≫ whiskerRightIso (sLevelJoinGen cR cS eS M N) (pSuffixGen cP eP tail) ≪⊗≫
        whiskerRightIso (pext (sPrefixGen' cR cS eS M N) cP) (pClosingTailGen eP tail) ≪⊗≫
        slotOutGen cR cS cP eS eP M N tail ≪⊗≫ nestedCoevConv cR cS cP eS eP M N tail := by
  rw [core_rhs_eq]
  ext
  exact (remainderGen_hom cR cS cP eS eP M N tail).trans
    (((core_glue_1 cR cS cP eS eP M N tail).trans
        ((core_glue_2 cR cS cP eS eP M N tail).trans
        ((core_glue_3 cR cS cP eS eP M N tail).trans
        ((core_glue_4 cR cS cP eS eP M N tail).trans
        ((core_glue_5 cR cS cP eS eP M N tail).trans
        ((core_glue_6 cR cS cP eS eP M N tail).trans
        ((core_glue_7 cR cS cP eS eP M N tail).trans
        ((core_glue_8 cR cS cP eS eP M N tail).trans
        ((core_glue_9 cR cS cP eS eP M N tail).trans
        ((core_glue_10 cR cS cP eS eP M N tail).trans
        ((core_glue_11 cR cS cP eS eP M N tail).trans
        ((core_glue_12 cR cS cP eS eP M N tail).trans
        ((core_glue_13 cR cS cP eS eP M N tail).trans
        ((core_glue_14 cR cS cP eS eP M N tail).trans
        ((core_glue_15 cR cS cP eS eP M N tail).trans
        ((core_glue_16 cR cS cP eS eP M N tail).trans
        ((core_glue_17 cR cS cP eS eP M N tail).trans
        ((core_glue_18 cR cS cP eS eP M N tail).trans
        ((core_glue_19 cR cS cP eS eP M N tail).trans
        ((core_glue_20 cR cS cP eS eP M N tail).trans
        ((core_glue_21 cR cS cP eS eP M N tail).trans
        ((core_glue_22 cR cS cP eS eP M N tail).trans
        ((core_glue_23 cR cS cP eS eP M N tail).trans
        (core_glue_24 cR cS cP eS eP M N tail)))))))))))))))))))))))).symm.trans (core_rhs_hom cR cS cP eS eP M N tail).symm)

end Cattrace.MonoidalBicategory
