import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPeelMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevSplitMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevBox

/-!
# MIRROR — The box brick of the core identity (G1, step (E), statement B345)

DAG node `lem_three_block_openings_sort_bot_upper_levels_coev` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of lv's
`SortBotLevelsCoevBox` (d3d95f19), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror; the box identity (B345°), statement).
The Lean text is authoritative; the paragraph below is lv's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). Prepared in su's sandbox (lean/.sandbox/G2/sort_upper) to land right behind the lower module.

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv). After the letters of the `S`-closing word and `a` (B1, B2) the two
front pieces `(R•_P ⊗ U_{S'}) ⊗ U` and `((U_P ⊗ C'_P) ⊗ U_{S'}) ⊗ U` stand behind the prefix `R•_I ⊙ (C'_S ⊗ C'_R) ⊙ (U ⊗ (M ⊗ U)) ⊙ ((N ⊗ U) ⊗ U)`.
`nestedCoevLHSMirror` merges them with the `N`-box (`tensorLeftComp` ×2), passes `M ⊗ U` (`blockInterchange`), isolates `C'_S ⊙ F3` in the slot
`C'_R ⊗ (−)` (`compTensorLeftId`), opens with `coevExtractMirror C'_S C'_P N`, distributes and joins (cells (9)–(18)); the right side is `pextF₁` at
that prefix, the slot split, `blockInterchange⁻¹`, `unitBlockMerge`, the slot join, the two `assocNat` and `runitInvUnitSplit⁻¹` of `Conv`.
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

variable {R R' S S' P P' : B} (cR : unitObj B ⟶ R' ⊗ R) (cS : unitObj B ⟶ S' ⊗ S) (M : R ⟶ S) (N : S ⟶ P)

/-- Mirror of `sPrefixGen₂` (`SortBotLevelsCoevBox`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The prefix before the front after the `S`-closing letters and `a` have been passed: `R•_I ⊙ (C'_S ⊗ C'_R) ⊙ (U ⊗ (M ⊗ U)) ⊙ ((N ⊗ U) ⊗ U)`. -/
abbrev sPrefixGen₂Mirror :
    unitObj B ⟶
      (R' ⊗ S) ⊗ (S' ⊗ P) :=
  runitInv (unitObj B) ≫ (cR ⊗ₘ cS) ≫ ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N))

/-- Mirror of `sPrefixWordGen₂` (`SortBotLevelsCoevBox`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `sPrefixGen₂Mirror` as a right-nested word of its four letters. -/
def sPrefixWordGen₂Mirror :
    Word (unitObj B) ((R' ⊗ S) ⊗ (S' ⊗ P)) :=
  .comp (.of (runitInv (unitObj B))) (.comp (.of (cR ⊗ₘ cS)) (.comp (.of ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S))) (.of (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)))))

theorem sPrefixWordGen₂Mirror_eval :
    (sPrefixWordGen₂Mirror cR cS M N).eval =
      sPrefixGen₂Mirror cR cS M N :=
  rfl

variable (Z : B)

/-- Mirror of `splitLeftGen₂` (`SortBotLevelsCoevBox`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The tensorators of `U_Z ⊗ (−)` collected along `sPrefixWordGen₂Mirror`. -/
def splitLeftGen₂Mirror :
    (sPrefixGen₂Mirror cR cS M N ⊗ₘ 𝟙 Z) ≅
      (runitInv (unitObj B) ⊗ₘ 𝟙 Z) ≫ ((cR ⊗ₘ cS) ⊗ₘ 𝟙 Z) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 Z) ≫ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 Z) :=
  wordSplitIso (tensorRight Z) (sPrefixWordGen₂Mirror cR cS M N)

set_option backward.isDefEq.respectTransparency false in
/-- Mirror of `splitLeftGen₂_hom` (`SortBotLevelsCoevBox`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `splitLeftGen₂Mirror` is the three inverse tensorators of the right-nested word. -/
theorem splitLeftGen₂Mirror_hom :
    (splitLeftGen₂Mirror cR cS M N Z).hom =
      (tensorRightComp (runitInv (unitObj B)) ((cR ⊗ₘ cS) ≫ ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N))) Z).inv ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 Z) ◁ ((tensorRightComp (cR ⊗ₘ cS) (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N))) Z).inv ≫ ((cR ⊗ₘ cS) ⊗ₘ 𝟙 Z) ◁ (tensorRightComp ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) Z).inv) := by
  dsimp only [splitLeftGen₂Mirror, sPrefixWordGen₂Mirror, wordSplitIso_comp, wordSplitIso_of, Word.eval_comp, Word.eval_of, wordSplit_comp, wordSplit_of, tensorRight_map, tensorRight_obj]
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom, id_whiskerRight, Category.id_comp, whiskerLeft_id, Category.comp_id, tensorRight_mapComp_eq, Iso.symm_hom, whiskerLeft_comp]

end Words

end Cattrace.MonoidalBicategory
