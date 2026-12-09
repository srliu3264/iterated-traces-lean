import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevRHS
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevWalk

/-!
# The left side of G1 split at the `S`-level core (G1, step (D))

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv). `sLevelGen` is the core `sLevelCoreGen` (`coevExtract` at `M`,
`k9Gen`–`k12Gen` at `N`) followed by `sLevelJoinGen` (the join of the two boxes, the merge of the `S`-closing word at the carried `P`) —
its merge and split of the `S`-closing word at `S` cancel (`sLevelGen_eq`). The left side `nestedCoevLHS` is the core, with the suffix `Ψ`
behind, followed by `remainderGen`, its cells (3)–(10) verbatim (`nestedCoevLHS_split`, coherence: the same cells in the same order). What
remains for the node is the core identity (E): `remainderGen = sLevelJoinGen ▷ Ψ ; pext sPrefixGen' C'_P ▷ … ; slotOutGen ; Conv`
(`nestedCoevRHS_eq` gives the right side in that form).
Source: Campbell–Ponto, proof of Proposition 6.11.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section Core

variable {R R' S S' P P' : B} (cR : unitObj B ⟶ R ⊗ R') (cS : unitObj B ⟶ S ⊗ S') (eS : S' ⊗ S ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P)

/-- The prefix after the core of the `S`-level moves (`coevExtract` at `M`, `k9Gen`–`k12Gen` at `N`): the two boxes not yet joined, the
`S`-closing word split at the carried `P`. -/
abbrev sPrefixGen₀ : unitObj B ⟶ P ⊗ R' :=
  lunitInv (unitObj B) ≫ (cS ⊗ₘ cR) ≫ (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ ((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (P ⊗ S') S R' ≫
    (assoc P S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R')

/-- The core of `sLevelGen`: `coevExtract` at `M`, then `k9Gen`–`k12Gen` at `N` (`sLevelGen` without the merge/split of the `S`-closing word
at `S`, the join and the merge at the carried `P`); the cells of `nestedCoevLHS` (1)–(2) on the prefix. -/
def sLevelCoreGen : sPrefixGen cR cS eS M N ≅ sPrefixGen₀ cR cS eS M N :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (coevExtract cR cS M)
      ((assoc S S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit S ⊗ₘ 𝟙 R') ≫ (N ⊗ₘ 𝟙 R')) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (cS ⊗ₘ cR) (whiskerLeftIso (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))
      (whiskerLeftIso (assocInv (S ⊗ S') S R') (whiskerLeftIso (assoc S S' S ⊗ₘ 𝟙 R')
        (whiskerLeftIso ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R') (k9Gen N R')))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (cS ⊗ₘ cR) (whiskerLeftIso (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))
      (whiskerLeftIso (assocInv (S ⊗ S') S R') (whiskerLeftIso (assoc S S' S ⊗ₘ 𝟙 R')
        (whiskerRightIso (k10Gen eS N R') (runit P ⊗ₘ 𝟙 R')))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (cS ⊗ₘ cR) (whiskerLeftIso (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))
      (whiskerLeftIso (assocInv (S ⊗ S') S R')
        (whiskerRightIso (k11Gen S' S N R') (((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R')))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (cS ⊗ₘ cR) (whiskerLeftIso (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))
      (whiskerRightIso (k12Gen S' S N R')
        ((assoc P S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R'))))) ≪⊗≫
    Iso.refl _

/-- The join of the two boxes and the merge of the `S`-closing word at the carried `P`: `sLevelGen`'s last two cells. -/
def sLevelJoinGen : sPrefixGen₀ cR cS eS M N ≅ sPrefixGen' cR cS eS M N :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (cS ⊗ₘ cR)
      (whiskerRightIso (unitBlockMerge (N ⊗ₘ 𝟙 S') (M ⊗ₘ 𝟙 R'))
        (assocInv (P ⊗ S') S R' ≫ (assoc P S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R')))) ≪⊗≫
    -- the S-closing word merged at the carried P
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (cS ⊗ₘ cR) (whiskerLeftIso ((N ⊗ₘ 𝟙 S') ⊗ₘ (M ⊗ₘ 𝟙 R'))
      (whiskerLeftIso (assocInv (P ⊗ S') S R')
        (tensorRightComp₃ (assoc P S' S) (𝟙 P ⊗ₘ eS) (runit P) R')))) ≪⊗≫
    Iso.refl _

/-- `sLevelGen` is its core followed by the join and the merge: the merge and the split of the `S`-closing word at `S` cancel. -/
theorem sLevelGen_eq : sLevelGen cR cS eS M N = sLevelCoreGen cR cS eS M N ≪≫ sLevelJoinGen cR cS eS M N := by
  ext
  rw [Iso.trans_hom, sLevelGen_hom]
  have e : lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ◁ (assocInv (S ⊗ S') S R' ◁
          ((tensorRightComp₃ (assoc S S' S) (𝟙 S ⊗ₘ eS) (runit S) R').hom ▷ (N ⊗ₘ 𝟙 R'))))) ≫
        lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ◁ (assocInv (S ⊗ S') S R' ◁
          ((tensorRightComp₃ (assoc S S' S) (𝟙 S ⊗ₘ eS) (runit S) R').inv ▷ (N ⊗ₘ 𝟙 R'))))) = 𝟙 _ := by
    simp only [← whiskerLeft_comp, hom_inv_whiskerRight, whiskerLeft_id]
  rw [reassoc_of% e]
  simp only [sLevelCoreGen, sLevelJoinGen, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.id_comp, Category.comp_id, Category.assoc]
  bicategory

end Core

section Remainder

variable {R R' S S' P P' V : B} (cR : unitObj B ⟶ R ⊗ R') (cS : unitObj B ⟶ S ⊗ S') (cP : unitObj B ⟶ P ⊗ P')
  (eS : S' ⊗ S ⟶ unitObj B) (eP : P' ⊗ P ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P) (tail : P ⊗ R' ⟶ V)

/-- **The remainder of the left side after the core**: `nestedCoevLHS`'s cells (3)–(10) verbatim — `L•_P` and `C'_P ⊗ U_P` past the split
`S`-closing word and `a•` (`k9Gen`–`k12Gen`), the three carried factors merged, the passive `M`-block past the carried front, `C'_S ⊙ F3`
isolated inside `(−) ⊗ C'_R`, `coevExtract` at `N` in the slot, the opened word distributed, the passive block back past `a•` and merged with
the `N`-block. -/
def remainderGen : sPrefixGen₀ cR cS eS M N ≫ pSuffixGen cP eP tail ≅ nestedCoevTarget cR cS cP eS eP M N tail :=
  Iso.refl _ ≪⊗≫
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

/-- **(D) The left side of G1 is the core on the prefix followed by the remainder** (the same twenty-three cells in the same order). -/
theorem nestedCoevLHS_split :
    nestedCoevLHS cR cS cP eS eP M N tail =
      Iso.refl _ ≪⊗≫ whiskerRightIso (sLevelCoreGen cR cS eS M N) (pSuffixGen cP eP tail) ≪⊗≫ remainderGen cR cS cP eS eP M N tail := by
  ext
  simp only [nestedCoevLHS, sLevelCoreGen, remainderGen, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom, Category.id_comp, Category.comp_id]
  bicategory

end Remainder

end Cattrace.MonoidalBicategory
