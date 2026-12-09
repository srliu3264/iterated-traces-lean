import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevFlatMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevLiftMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotLift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevSlotBox

/-!
# MIRROR — The box split in the slot, and `coevPGenMirror` through `coevExtractMirror` at the composite box (G1, step (C), part 1)

DAG node `lem_three_block_openings_sort_bot_upper_levels_coev` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of lv's
`SortBotLevelsCoevSlotBox` (1defa39e), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror; the box split in the slot, `coevPGenMirror` through `coevExtractMirror` at the composite box).
The Lean text is authoritative; the paragraph below is lv's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). Prepared in su's sandbox (lean/.sandbox/G2/sort_upper) to land right behind the lower module.

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv). Two bookkeeping facts for step (C). `mergeSlotGen_inv_eq`: MS's merge
of the seven slot factors into `U_{P⊗P'} ⊗ (F ⊗ U)` (`mergeSlotGenMirror`, built from `splitLeftRight` and a re-association) is `U_{P⊗P'} ⊗ boxSplitGenMirror`
followed by the collected tensorators `wordSplitIso (tensorRight _)` of the right-nested slot word — the constraints of the composite
pseudofunctor `(− ⊗ U) ⋙ (U ⊗ −)` are `U ⊗ (constraints of − ⊗ U)` then the constraints of `U ⊗ −` (`wordSplitIso_comp_pseudofunctor`), and the
re-association of the tree passes the constraints (`map₂_rconsIso_wordSplitIso`, `wordSplitIso_whiskerLeft`). `slot_boxSplit_eq` is its form
under `U ⊗ C'_R`: `tensorLeftComp⁻¹ ; (U ⊗ C'_R) ◁ mergeSlotGenMirror⁻¹ ; splitRightGenMirror⁻¹ = U ⊗ (C'_R ◁ boxSplitGenMirror)`. `coevPGen_hom_eq` solves
`extract_eq_coevPGenMirror` for `coevPGenMirror`: `coevPGenMirror = C'_R ◁ boxSplitGenMirror⁻¹ ; coevExtractMirror C'_R C'_P F ▷ … ; R•_I ◁ (C'_P ⊗ C'_R) ◁ mergeSlotGenMirror⁻¹`.
Source: Campbell–Ponto, proof of Proposition 6.11.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans Cattrace.Pseudofunctor.StrongTrans.Word

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section Box

variable {R R' S S' P P' : B} (cR : unitObj B ⟶ R' ⊗ R) (cS : unitObj B ⟶ S' ⊗ S) (eS : S ⊗ S' ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P)

/-- Mirror of `sBoxWordGen` (`SortBotLevelsCoevSlotBox`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The seven letters of the split box `(M ⊙ T_S ⊙ N) ⊗ U_{R'}` as a right-nested word (`sPrefixWordGenMirror` without its first letter `C'_R`). -/
def sBoxWordGenMirror :
    Word (R' ⊗ R) (R' ⊗ P) :=
  .comp (.of (𝟙 R' ⊗ₘ M)) (.comp (.of (𝟙 R' ⊗ₘ runitInv S)) (.comp (.of (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS))) (.comp (.of (𝟙 R' ⊗ₘ assocInv S S' S)) (.comp (.of (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S))) (.comp (.of (𝟙 R' ⊗ₘ lunit S)) (.of (𝟙 R' ⊗ₘ N)))))))

theorem sPrefixWordGenMirror_eq :
    sPrefixWordGenMirror cR cS eS M N =
      .comp (.of cR) (sBoxWordGenMirror cS eS M N) :=
  rfl

/-- Mirror of `sBoxWordGen_eq` (`SortBotLevelsCoevSlotBox`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `sBoxWordGenMirror` is the right-nested re-association of the pair word mapped by `− ⊗ U_{R'}`. -/
theorem sBoxWordGenMirror_eq :
    sBoxWordGenMirror cS eS M N =
      .comp (.of (𝟙 R' ⊗ₘ M)) (rcons ((triangleWordGenMirror cS eS).map (tensorLeft R')) (.of (𝟙 R' ⊗ₘ N))) :=
  rfl

/-- Mirror of `boxSplitGen_hom_eq` (`SortBotLevelsCoevSlotBox`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `boxSplitGenMirror` is the split of the pair word followed by the re-association `M ⊗ U ◁ rconsIso` of the triangle's tree. -/
theorem boxSplitGenMirror_hom_eq :
    (boxSplitGenMirror cS eS M N).hom =
      (splitLeft R' (pairWordGenMirror cS eS M N)).hom ≫ (𝟙 R' ⊗ₘ M) ◁ (rconsIso ((triangleWordGenMirror cS eS).map (tensorLeft R')) (.of (𝟙 R' ⊗ₘ N))).hom := by
  dsimp only [boxSplitGenMirror]
  erw [Iso.trans_hom]
  congr 1
  dsimp only [rconsIso, rcons, triangleWordGenMirror, Word.map, Word.eval, tensorLeft_map, tensorLeft_obj]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.refl_hom, whiskerLeft_id, Category.comp_id]
  bicategory

set_option backward.isDefEq.respectTransparency false in
/-- Mirror of `mergeSlotGen_inv_eq` (`SortBotLevelsCoevSlotBox`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **`mergeSlotGenMirror⁻¹` is the slot image of `boxSplitGenMirror` followed by the collected tensorators of the right-nested slot word.** -/
theorem mergeSlotGenMirror_inv_eq :
    (mergeSlotGenMirror (R' := R') (P' := P') cS eS M N).inv =
      (tensorFun B).map₂ ((boxSplitGenMirror (R' := R') cS eS M N).hom ×ₘ 𝟙 (𝟙 (P' ⊗ P))) ≫ (wordSplitIso (tensorRight (P' ⊗ P)) (sBoxWordGenMirror cS eS M N)).hom := by
  rw [← tensorRight_map₂, boxSplitGenMirror_hom_eq, PrelaxFunctor.map₂_comp, Category.assoc]
  have hw : (tensorRight (P' ⊗ P)).map₂ ((𝟙 R' ⊗ₘ M) ◁ (rconsIso ((triangleWordGenMirror cS eS).map (tensorLeft R')) (.of (𝟙 R' ⊗ₘ N))).hom) ≫ (wordSplitIso (tensorRight (P' ⊗ P)) (.comp (.of (𝟙 R' ⊗ₘ M)) (rcons ((triangleWordGenMirror cS eS).map (tensorLeft R')) (.of (𝟙 R' ⊗ₘ N))))).hom = (wordSplitIso (tensorRight (P' ⊗ P)) (.comp (.of (𝟙 R' ⊗ₘ M)) (.comp ((triangleWordGenMirror cS eS).map (tensorLeft R')) (.of (𝟙 R' ⊗ₘ N))))).hom ≫ wordSplit (tensorRight (P' ⊗ P)) (.of (𝟙 R' ⊗ₘ M)) ◁ (wordSplitRcons (tensorRight (P' ⊗ P)) ((triangleWordGenMirror cS eS).map (tensorLeft R')) (.of (𝟙 R' ⊗ₘ N))).hom :=
      wordSplitIso_whiskerLeft (tensorRight (P' ⊗ P)) (.of (𝟙 R' ⊗ₘ M)) (w₂ := .comp ((triangleWordGenMirror cS eS).map (tensorLeft R')) (.of (𝟙 R' ⊗ₘ N))) (w₂' := rcons ((triangleWordGenMirror cS eS).map (tensorLeft R')) (.of (𝟙 R' ⊗ₘ N))) (rconsIso ((triangleWordGenMirror cS eS).map (tensorLeft R')) (.of (𝟙 R' ⊗ₘ N))).hom (wordSplitRcons (tensorRight (P' ⊗ P)) ((triangleWordGenMirror cS eS).map (tensorLeft R')) (.of (𝟙 R' ⊗ₘ N))).hom (map₂_rconsIso_wordSplitIso _ _ _)
  dsimp only [sBoxWordGenMirror_eq]
  rw [hw]
  simp only [mergeSlotGenMirror, Iso.trans_inv, Iso.symm_inv, splitLeftRight, wordSplitIso_comp_pseudofunctor, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.symm_hom, Category.assoc]
  dsimp only [splitLeft, pairWordGenMirror, Word.map_comp, Word.map_of, tensorLeft_map]
  congr 2
  dsimp only [triangleWordGenMirror, wordSplitComp, Word.map, wordSplitRcons, rcons, wordSplit, Word.eval, tensorLeft_map, tensorRight_map, tensorLeft_obj, tensorRight_obj, Cattrace.Pseudofunctor.comp_map, Cattrace.Pseudofunctor.comp_obj]
  simp only [Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Iso.refl_inv, Iso.trans_hom, whiskerLeftIso_hom, Iso.refl_hom, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
  bicategory

set_option backward.isDefEq.respectTransparency false in
/-- Mirror of `slot_boxSplit_eq` (`SortBotLevelsCoevSlotBox`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The box split in the slot under `U ⊗ C'_R`**: `tensorLeftComp⁻¹ ; (U ⊗ C'_R) ◁ mergeSlotGenMirror⁻¹ ; splitRightGenMirror⁻¹ = U ⊗ (C'_R ◁ boxSplitGenMirror)`. -/
theorem slot_boxSplit_eq_mirror :
    (tensorRightComp cR (𝟙 R' ⊗ₘ (M ≫ (triangleOneCellDual cS eS ≫ N))) (P' ⊗ P)).inv ≫ (cR ⊗ₘ 𝟙 (P' ⊗ P)) ◁ (mergeSlotGenMirror (R' := R') (P' := P') cS eS M N).inv ≫ (splitRightGenMirror cR cS eS M N (P' ⊗ P)).inv =
      (tensorFun B).map₂ ((cR ◁ (boxSplitGenMirror (R' := R') cS eS M N).hom) ×ₘ 𝟙 (𝟙 (P' ⊗ P))) := by
  rw [tensorRight_map₂_whiskerLeft_weak, mergeSlotGenMirror_inv_eq, whiskerLeft_comp, Category.assoc]
  congr 2
  dsimp only [splitRightGenMirror, sPrefixWordGenMirror_eq, wordSplitIso_comp, Word.eval_comp, Word.eval_of]
  dsimp only [sBoxWordGenMirror, Word.eval]
  simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, wordSplitIso_of, Iso.refl_inv, id_whiskerRight, Category.id_comp, tensorRight_mapComp_eq, Iso.symm_inv, tensorRight_map, wordSplit_of, Category.assoc, whiskerLeft_hom_inv_assoc]

end Box

section CoevP

variable {R R' S S' P P' V : B} (cR : unitObj B ⟶ R' ⊗ R) (cS : unitObj B ⟶ S' ⊗ S) (cP : unitObj B ⟶ P' ⊗ P) (eS : S ⊗ S' ⟶ unitObj B)
  (eP : P ⊗ P' ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P) (tail : R' ⊗ P ⟶ V)

/-- Mirror of `pSuffixGen` (`SortBotLevelsCoevSlotBox`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The suffix `Ψ` of `splitWordGenMirror` after the prefix `sPrefixGenMirror`: `R•_P ⊗ U`, `(U_P ⊗ C'_P) ⊗ U`, the closing of `P`, the tail. -/
abbrev pSuffixGenMirror :
    R' ⊗ P ⟶
      V :=
  (𝟙 R' ⊗ₘ runitInv P) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail

/-- Mirror of `coevPGen_hom_eq` (`SortBotLevelsCoevSlotBox`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **`coevPGenMirror` through `coevExtractMirror` at the composite box** (`extract_eq_coevPGenMirror` solved for `coevPGenMirror`): `C'_R ◁ boxSplitGenMirror⁻¹`,
`coevExtractMirror C'_R C'_P (M ⊙ T_S ⊙ N)` with the closing of `P` and the tail behind, `R•_I ◁ (C'_P ⊗ C'_R) ◁ mergeSlotGenMirror⁻¹`. -/
theorem coevPGenMirror_hom_eq :
    (coevPGenMirror cR cS cP eS eP M N tail).hom =
      𝟙 _ ⊗≫
      cR ◁ ((boxSplitGenMirror cS eS M N).inv ▷ pSuffixGenMirror cP eP tail) ⊗≫
      (coevExtractMirror cR cP (M ≫ (triangleOneCellDual cS eS ≫ N))).hom ▷ ((𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail) ⊗≫
      runitInv (unitObj B) ◁ ((cR ⊗ₘ cP) ◁ ((mergeSlotGenMirror cS eS M N).inv ▷ pCloseTailGenMirror eP tail)) ⊗≫
      𝟙 _ := by
  have h := congrArg Iso.hom (extract_eq_coevPGenMirror cR cS cP eS eP M N tail)
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp, Category.comp_id] at h
  have h3 :=
      congrArg (fun x : (cR ≫ (((𝟙 R' ⊗ₘ (M ≫ (triangleOneCellDual cS eS ≫ N))) ≫ (𝟙 R' ⊗ₘ runitInv P)) ≫ ((𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)) ⟶ runitInv (unitObj B) ≫ ((cR ⊗ₘ cP) ≫ ((((𝟙 R' ⊗ₘ (M ≫ (triangleOneCellDual cS eS ≫ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc R' P (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)))) => (𝟙 _ ⊗≫ cR ◁ ((boxSplitGenMirror cS eS M N).inv ▷ pSuffixGenMirror cP eP tail) ⊗≫ x ⊗≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ cP) ◁ ((mergeSlotGenMirror cS eS M N).inv ▷ pCloseTailGenMirror eP tail)) ⊗≫ 𝟙 _ : splitWordGenMirror cR cS cP eS eP M N tail ⟶ runitInv (unitObj B) ≫ (cR ⊗ₘ cP) ≫ ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ runitInv S) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ assocInv S S' S) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit S) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ pCloseTailGenMirror eP tail)) h
  have e₁ : cR ◁ ((boxSplitGenMirror cS eS M N).inv ▷ pSuffixGenMirror cP eP tail) ≫ cR ◁ ((boxSplitGenMirror cS eS M N).hom ▷ pSuffixGenMirror cP eP tail) = 𝟙 _ := by
    rw [← whiskerLeft_comp, inv_hom_whiskerRight, whiskerLeft_id]
  have e₂ : runitInv (unitObj B) ◁ ((cR ⊗ₘ cP) ◁ ((mergeSlotGenMirror cS eS M N).hom ▷ pCloseTailGenMirror eP tail)) ≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ cP) ◁ ((mergeSlotGenMirror cS eS M N).inv ▷ pCloseTailGenMirror eP tail)) = 𝟙 _ := by
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, hom_inv_whiskerRight, whiskerLeft_id, whiskerLeft_id]
  refine Eq.trans ?_ (h3.symm.trans ?_)
  · symm
    calc _ = 𝟙 _ ⊗≫
          (cR ◁ ((boxSplitGenMirror cS eS M N).inv ▷ pSuffixGenMirror cP eP tail) ≫ cR ◁ ((boxSplitGenMirror cS eS M N).hom ▷ pSuffixGenMirror cP eP tail)) ⊗≫
          (coevPGenMirror cR cS cP eS eP M N tail).hom ⊗≫
          (runitInv (unitObj B) ◁ ((cR ⊗ₘ cP) ◁ ((mergeSlotGenMirror cS eS M N).hom ▷ pCloseTailGenMirror eP tail)) ≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ cP) ◁ ((mergeSlotGenMirror cS eS M N).inv ▷ pCloseTailGenMirror eP tail))) ⊗≫
          𝟙 _ := by
          bicategory
      _ = _ := by rw [e₁, e₂]; bicategory
  · simp only [coevExtractMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp, Category.comp_id]
    bicategory

end CoevP

end Cattrace.MonoidalBicategory
