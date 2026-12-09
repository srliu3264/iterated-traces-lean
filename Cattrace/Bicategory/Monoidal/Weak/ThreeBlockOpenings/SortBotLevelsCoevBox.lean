import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPeel
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevSplit

/-!
# The box brick of the core identity (G1, step (E), statement B345)

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv). After the letters of the `S`-closing word and `a•` (B1, B2) the two
front pieces `(L•_P ⊗ U_{S'}) ⊗ U` and `((C'_P ⊗ U_P) ⊗ U_{S'}) ⊗ U` stand behind the prefix `L•_I ⊙ (C'_S ⊗ C'_R) ⊙ (U ⊗ (M ⊗ U)) ⊙ ((N ⊗ U) ⊗ U)`.
`nestedCoevLHS` merges them with the `N`-box (`tensorRightComp` ×2), passes `M ⊗ U` (`blockInterchange`), isolates `C'_S ⊙ F3` in the slot
`(−) ⊗ C'_R` (`compTensorRightId`), opens with `coevExtract C'_S C'_P N`, distributes and joins (cells (9)–(18)); the right side is `pextF₁` at
that prefix, the slot split, `blockInterchange⁻¹`, `blockUnitMerge`, the slot join, the two `assocInvNat` and `lunitInvUnitSplit⁻¹` of `Conv`.
TO BE PROVED (mine).
Source: Campbell–Ponto, proof of Proposition 6.11.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section Words

variable {R R' S S' P P' : B} (cR : unitObj B ⟶ R ⊗ R') (cS : unitObj B ⟶ S ⊗ S') (M : R ⟶ S) (N : S ⟶ P)

/-- The prefix before the front after the `S`-closing letters and `a•` have been passed: `L•_I ⊙ (C'_S ⊗ C'_R) ⊙ (U ⊗ (M ⊗ U)) ⊙ ((N ⊗ U) ⊗ U)`. -/
abbrev sPrefixGen₂ : unitObj B ⟶ (P ⊗ S') ⊗ (S ⊗ R') :=
  lunitInv (unitObj B) ≫ (cS ⊗ₘ cR) ≫ (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ ((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))

/-- `sPrefixGen₂` as a right-nested word of its four letters. -/
def sPrefixWordGen₂ : Word (unitObj B) ((P ⊗ S') ⊗ (S ⊗ R')) :=
  .comp (.of (lunitInv (unitObj B))) (.comp (.of (cS ⊗ₘ cR)) (.comp (.of (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) (.of ((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')))))

theorem sPrefixWordGen₂_eval : (sPrefixWordGen₂ cR cS M N).eval = sPrefixGen₂ cR cS M N := rfl

variable (Z : B)

/-- The tensorators of `U_Z ⊗ (−)` collected along `sPrefixWordGen₂`. -/
def splitLeftGen₂ :
    (𝟙 Z ⊗ₘ sPrefixGen₂ cR cS M N) ≅
      (𝟙 Z ⊗ₘ lunitInv (unitObj B)) ≫ (𝟙 Z ⊗ₘ (cS ⊗ₘ cR)) ≫ (𝟙 Z ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ (𝟙 Z ⊗ₘ ((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) :=
  wordSplitIso (tensorLeft Z) (sPrefixWordGen₂ cR cS M N)

set_option backward.isDefEq.respectTransparency false in
/-- `splitLeftGen₂` is the three inverse tensorators of the right-nested word. -/
theorem splitLeftGen₂_hom :
    (splitLeftGen₂ cR cS M N Z).hom =
      (tensorLeftComp Z (lunitInv (unitObj B))
          ((cS ⊗ₘ cR) ≫ (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ ((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')))).inv ≫
        (𝟙 Z ⊗ₘ lunitInv (unitObj B)) ◁
          ((tensorLeftComp Z (cS ⊗ₘ cR) ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ ((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')))).inv ≫
            (𝟙 Z ⊗ₘ (cS ⊗ₘ cR)) ◁ (tensorLeftComp Z (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))).inv) := by
  dsimp only [splitLeftGen₂, sPrefixWordGen₂, wordSplitIso_comp, wordSplitIso_of, Word.eval_comp, Word.eval_of, wordSplit_comp,
    wordSplit_of, tensorLeft_map, tensorLeft_obj]
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom, id_whiskerRight, Category.id_comp, whiskerLeft_id,
    Category.comp_id, tensorLeft_mapComp_eq, Iso.symm_hom, whiskerLeft_comp, Category.assoc]

end Words

end Cattrace.MonoidalBicategory
