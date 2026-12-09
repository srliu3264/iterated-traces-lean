import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevSplitMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevFrame

/-!
# MIRROR — The frame of the core identity (G1, step (E0))

DAG node `lem_three_block_openings_sort_bot_upper_levels_coev` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of lv's
`SortBotLevelsCoevFrame` (6218541c), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror; the frame of the core identity).
The Lean text is authoritative; the paragraph below is lv's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). Prepared in su's sandbox (lean/.sandbox/G2/sort_upper) to land right behind the lower module.

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv). The right side of the core identity, rewritten so that the join and
the merge at the carried `P` act in the slot and the cancelling pairs are gone: `sLevelJoinGen ▷ Ψ ; pextMirror Φ' C'_P` is `pextMirror Φ₀ C'_P ;
U_{P⊗P'} ⊗ sLevelJoinGen` (`pextMirror_natural`), the slot image of the two cells splits into the slot join and the slot merge
(`WordSplitRightNested`), the slot merge cancels `Conv`'s `slotCloseSplitGenMirror`, `slotOutGenMirror`'s merge of the `P`-closing word cancels `Conv`'s
(i), and the slot join passes `blockInterchange⁻¹`, `unitBlockMerge` (`whisker_exchange`) to sit before `assocNat` at the box.
Source: Campbell–Ponto, proof of Proposition 6.11.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans Cattrace.Pseudofunctor.StrongTrans.Word

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section Words

variable {R R' S S' P P' : B} (cR : unitObj B ⟶ R' ⊗ R) (cS : unitObj B ⟶ S' ⊗ S) (eS : S ⊗ S' ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P)

/-- Mirror of `sPrefixWordGen₀` (`SortBotLevelsCoevFrame`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `sPrefixGen₀Mirror` as a right-nested word of its eight letters; `.eval = sPrefixGen₀Mirror` by `rfl`. -/
def sPrefixWordGen₀Mirror :
    Word (unitObj B) (R' ⊗ P) :=
  .comp (.of (runitInv (unitObj B))) (.comp (.of (cR ⊗ₘ cS)) (.comp (.of ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S))) (.comp (.of (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N))) (.comp (.of (assoc R' S (S' ⊗ P))) (.comp (.of (𝟙 R' ⊗ₘ assocInv S S' P)) (.comp (.of (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P))) (.of (𝟙 R' ⊗ₘ lunit P))))))))

theorem sPrefixWordGen₀Mirror_eval :
    (sPrefixWordGen₀Mirror cR cS eS M N).eval =
      sPrefixGen₀Mirror cR cS eS M N :=
  rfl

variable (Z : B)

/-- Mirror of `sSlotGen₀` (`SortBotLevelsCoevFrame`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The eight slot factors of `sPrefixGen₀Mirror`, right-nested. -/
abbrev sSlotGen₀Mirror :
    unitObj B ⊗ Z ⟶
      (R' ⊗ P) ⊗ Z :=
  (runitInv (unitObj B) ⊗ₘ 𝟙 Z) ≫ ((cR ⊗ₘ cS) ⊗ₘ 𝟙 Z) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 Z) ≫ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 Z) ≫ (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 Z)

/-- Mirror of `splitLeftGen₀` (`SortBotLevelsCoevFrame`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The tensorators of `U_Z ⊗ (−)` collected along `sPrefixWordGen₀Mirror`. -/
def splitLeftGen₀Mirror :
    (sPrefixGen₀Mirror cR cS eS M N ⊗ₘ 𝟙 Z) ≅
      sSlotGen₀Mirror cR cS eS M N Z :=
  wordSplitIso (tensorRight Z) (sPrefixWordGen₀Mirror cR cS eS M N)

/-- Mirror of `sLevelJoinGen_hom_rn` (`SortBotLevelsCoevFrame`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `sLevelJoinGenMirror` as a walk of two cells on the right-nested words `sPrefixWordGen₀Mirror → sPrefixWordGenMirror'`: the join under `R•_I ⊙ (C'_S ⊗ C'_R)`,
the merge at the carried `P` under `R•_I ⊙ (C'_S ⊗ C'_R) ⊙ box ⊙ a`. -/
theorem sLevelJoinGenMirror_hom_rn :
    (sLevelJoinGenMirror cR cS eS M N).hom =
      lwhisker (.comp (.of (runitInv (unitObj B))) (.of (cR ⊗ₘ cS))) (rwhisker (cell₂₁ (blockUnitMerge (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ N)).hom) (.comp (.of (assoc R' S (S' ⊗ P))) (.comp (.of (𝟙 R' ⊗ₘ assocInv S S' P)) (.comp (.of (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P))) (.of (𝟙 R' ⊗ₘ lunit P)))))) ≫ lwhisker (.comp (.of (runitInv (unitObj B))) (.comp (.of (cR ⊗ₘ cS)) (.comp (.of ((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N))) (.of (assoc R' S (S' ⊗ P)))))) (cell₃₁ (tensorLeftComp₃ R' (assocInv S S' P) (eS ⊗ₘ 𝟙 P) (lunit P)).hom) := by
  dsimp only [sLevelJoinGenMirror, cell₂₁, cell₃₁, lwhisker, rwhisker, rconsIso, rcons, Word.eval]
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, Iso.refl_hom, Iso.refl_inv, whiskerLeft_id, Category.id_comp, Category.comp_id]
  bicategory

set_option backward.isDefEq.respectTransparency false in
/-- Mirror of `lift_sLevelJoinGen` (`SortBotLevelsCoevFrame`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The lift of `sLevelJoinGenMirror` into the slot `U_Z ⊗ (−)`: between the collected tensorators, the slot join (`slotLift₂₁Mirror`) and the slot merge
(`slotLift₃₁Mirror`). -/
theorem lift_sLevelJoinGen_mirror (Z : B) :
    (splitLeftGen₀Mirror cR cS eS M N Z).inv ≫ (tensorFun B).map₂ ((sLevelJoinGenMirror cR cS eS M N).hom ×ₘ 𝟙 (𝟙 Z)) ≫ (splitRightGenMirror' cR cS eS M N Z).hom =
      𝟙 _ ⊗≫
      (runitInv (unitObj B) ⊗ₘ 𝟙 Z) ◁ (((cR ⊗ₘ cS) ⊗ₘ 𝟙 Z) ◁ (slotLift₂₁Mirror Z (blockUnitMerge (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ N)).hom ▷ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 Z)))) ⊗≫
      (runitInv (unitObj B) ⊗ₘ 𝟙 Z) ◁ (((cR ⊗ₘ cS) ⊗ₘ 𝟙 Z) ◁ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 Z) ◁ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 Z) ◁ slotLift₃₁Mirror Z (tensorLeftComp₃ R' (assocInv S S' P) (eS ⊗ₘ 𝟙 P) (lunit P)).hom))) ⊗≫
      𝟙 _ := by
  rw [← tensorRight_map₂, sLevelJoinGenMirror_hom_rn]
  dsimp only [splitLeftGen₀Mirror, splitRightGenMirror', sPrefixWordGen₀Mirror, sPrefixWordGenMirror']
  simp only [PrelaxFunctor.map₂_comp, map₂_lwhisker, map₂_rwhisker, Category.assoc]
  dsimp only [rcons]
  simp only [Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  dsimp only [wordSplitRcons, rcons, wordSplit, wordSplitIso, Word.map, Word.eval, tensorRight_map, tensorRight_obj, cell₂₁, cell₃₁]
  simp only [tensorRight_mapComp_eq, tensorRight_map₂, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id, whiskerLeft_id, id_whiskerRight, Category.assoc]
  simp only [slotLift₂₁Mirror, slotLift₃₁Mirror, tensorRightComp₃, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
  bicategory

/-- Mirror of `slotCloseSplitGen_inv_eq` (`SortBotLevelsCoevFrame`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `Conv`'s `slotCloseSplitGenMirror` is the inverse of the slot merge of the `S`-closing word at the carried `P`. -/
theorem slotCloseSplitGenMirror_inv_eq :
    (slotCloseSplitGenMirror (Bx := P' ⊗ P) (R' := R') eS).inv =
      slotLift₃₁Mirror (P' ⊗ P) (tensorLeftComp₃ R' (assocInv S S' P) (eS ⊗ₘ 𝟙 P) (lunit P)).hom := by
  simp only [slotCloseSplitGenMirror, slotLift₃₁Mirror, tensorLeftComp₃, tensorRightComp₃, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, whiskerLeftIso_inv, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, Category.assoc]
  rw [tensorRight_map₂_id_comp, tensorRight_map₂_whiskerLeft_weak]
  simp only [whiskerLeft_comp, Category.assoc, Iso.hom_inv_id_assoc]

end Words

section Frame

variable {R R' S S' P P' V : B} (cR : unitObj B ⟶ R' ⊗ R) (cS : unitObj B ⟶ S' ⊗ S) (cP : unitObj B ⟶ P' ⊗ P) (eS : S ⊗ S' ⟶ unitObj B)
  (eP : P ⊗ P' ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P) (tail : R' ⊗ P ⟶ V)

set_option maxHeartbeats 1000000 in
/-- Mirror of `core_rhs_eq` (`SortBotLevelsCoevFrame`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **(E0) The frame of the core**: the right side of `remainderGen_eq_core` with the join and the merge at the carried `P` moved into the
slot, the slot merge cancelled against `slotCloseSplitGenMirror`, the merge of the `P`-closing word cancelled against `Conv`'s (i), and the slot
join (`slotLift₂₁Mirror`) placed before `assocNat` at the box. -/
theorem core_rhs_eq_mirror :
    (Iso.refl _ ≪⊗≫ whiskerRightIso (sLevelJoinGenMirror cR cS eS M N) (pSuffixGenMirror cP eP tail) ≪⊗≫ whiskerRightIso (pextMirror (sPrefixGenMirror' cR cS eS M N) cP) (pClosingTailGenMirror eP tail) ≪⊗≫ slotOutGenMirror cR cS cP eS eP M N tail ≪⊗≫ nestedCoevConvMirror cR cS cP eS eP M N tail : sPrefixGen₀Mirror cR cS eS M N ≫ pSuffixGenMirror cP eP tail ≅ nestedCoevTargetMirror cR cS cP eS eP M N tail) =
      Iso.refl _ ≪⊗≫
      whiskerRightIso (pextMirror (sPrefixGen₀Mirror cR cS eS M N) cP) (pClosingTailGenMirror eP tail) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ cP) (whiskerRightIso (splitLeftGen₀Mirror cR cS eS M N (P' ⊗ P)) (pCloseTailGenMirror eP tail))) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (blockInterchange (runitInv (unitObj B)) cP) (((cR ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ pCloseTailGenMirror eP tail)) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerRightIso (unitBlockMerge (cR ⊗ₘ cS) cP) ((((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ pCloseTailGenMirror eP tail))) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((cR ⊗ₘ cS) ⊗ₘ cP) (whiskerRightIso (tensorRightComp ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) (P' ⊗ P) ≪≫ (tensorFun B).map₂Iso (Iso.prod (blockUnitMerge (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ N)) (Iso.refl (𝟙 (P' ⊗ P))))) ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ pCloseTailGenMirror eP tail)))) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((cR ⊗ₘ cS) ⊗ₘ cP) (whiskerLeftIso (((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) (whiskerLeftIso (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) (whiskerRightIso (slotToCarriedGenMirror (Bx := P' ⊗ P) (R' := R') eS) (pClosingTailGenMirror eP tail)))))) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((cR ⊗ₘ cS) ⊗ₘ cP) (whiskerLeftIso (((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) (whiskerRightIso (prefixRegroupNoFMirror (Bx := P' ⊗ P) (P := P) (S := S) (S' := S') (R' := R')) ((𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail))))) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((cR ⊗ₘ cS) ⊗ₘ cP) (whiskerRightIso (assocNat (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ N) (𝟙 (P' ⊗ P))) ((𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail)))) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerRightIso (assocNat cR cS cP) (((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail))) ≪⊗≫
      whiskerRightIso runitInvUnitSplit.symm ((cR ⊗ₘ (cS ⊗ₘ cP)) ≫ ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail) ≪⊗≫
      Iso.refl _ := by
  have hlift : (tensorFun B).map₂ ((sLevelJoinGenMirror cR cS eS M N).hom ×ₘ 𝟙 (𝟙 (P' ⊗ P))) = (splitLeftGen₀Mirror cR cS eS M N (P' ⊗ P)).hom ≫ (𝟙 _ ⊗≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ (((cR ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ (slotLift₂₁Mirror (P' ⊗ P) (blockUnitMerge (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ N)).hom ▷ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 (P' ⊗ P))))) ⊗≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ (((cR ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ slotLift₃₁Mirror (P' ⊗ P) (tensorLeftComp₃ R' (assocInv S S' P) (eS ⊗ₘ 𝟙 P) (lunit P)).hom))) ⊗≫ 𝟙 _) ≫ (splitRightGenMirror' cR cS eS M N (P' ⊗ P)).inv := by
    have h := lift_sLevelJoinGen_mirror cR cS eS M N (P' ⊗ P)
    rw [Iso.inv_comp_eq] at h
    rw [(Iso.eq_comp_inv _).mpr h]
    simp only [Category.assoc]
  ext
  simp only [Iso.trans_hom, bicategoricalIsoComp, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom, Iso.symm_hom, Category.id_comp, Category.comp_id, Category.assoc, slotOutGenMirror, nestedCoevConvMirror]
  calc _ = 𝟙 _ ⊗≫
        ((sLevelJoinGenMirror cR cS eS M N).hom ▷ ((𝟙 R' ⊗ₘ runitInv P) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP))) ≫ (pextMirror (sPrefixGenMirror' cR cS eS M N) cP).hom) ▷ pClosingTailGenMirror eP tail ⊗≫
        runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((splitRightGenMirror' cR cS eS M N (P' ⊗ P)).hom ▷ pCloseTailGenMirror eP tail)) ⊗≫
        runitInv (unitObj B) ◁ ((blockInterchange (runitInv (unitObj B)) cP).hom ▷ (((cR ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ pCloseTailGenMirror eP tail)) ⊗≫
        runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((unitBlockMerge (cR ⊗ₘ cS) cP).hom ▷ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ pCloseTailGenMirror eP tail))) ⊗≫
        runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((cR ⊗ₘ cS) ⊗ₘ cP) ◁ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ (((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ (assoc R' P (P' ⊗ P) ◁ (((tensorLeftComp₃ R' (assocInv P P' P) (eP ⊗ₘ 𝟙 P) (lunit P)).hom ≫ (tensorLeftComp₃ R' (assocInv P P' P) (eP ⊗ₘ 𝟙 P) (lunit P)).inv) ▷ tail))))))) ⊗≫
        runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((cR ⊗ₘ cS) ⊗ₘ cP) ◁ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((slotCloseSplitGenMirror (Bx := P' ⊗ P) (R' := R') eS).hom ▷ pCloseTailGenMirror eP tail))))) ⊗≫
        runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((cR ⊗ₘ cS) ⊗ₘ cP) ◁ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((slotToCarriedGenMirror (Bx := P' ⊗ P) (R' := R') eS).hom ▷ pClosingTailGenMirror eP tail))))) ⊗≫
        runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((cR ⊗ₘ cS) ⊗ₘ cP) ◁ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((prefixRegroupNoFMirror (Bx := P' ⊗ P) (P := P) (S := S) (S' := S') (R' := R')).hom ▷ ((𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail))))) ⊗≫
        runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((cR ⊗ₘ cS) ⊗ₘ cP) ◁ ((assocNat (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ N) (𝟙 (P' ⊗ P))).hom ▷ ((𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail)))) ⊗≫
        runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((assocNat cR cS cP).hom ▷ (((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail))) ⊗≫
        runitInvUnitSplit.inv ▷ ((cR ⊗ₘ (cS ⊗ₘ cP)) ≫ ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail) ⊗≫
        𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          ((sLevelJoinGenMirror cR cS eS M N).hom ▷ ((𝟙 R' ⊗ₘ runitInv P) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP))) ≫ (pextMirror (sPrefixGenMirror' cR cS eS M N) cP).hom) ▷ pClosingTailGenMirror eP tail ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((splitRightGenMirror' cR cS eS M N (P' ⊗ P)).hom ▷ pCloseTailGenMirror eP tail)) ⊗≫
          runitInv (unitObj B) ◁ ((blockInterchange (runitInv (unitObj B)) cP).hom ▷ (((cR ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ pCloseTailGenMirror eP tail)) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((unitBlockMerge (cR ⊗ₘ cS) cP).hom ▷ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ pCloseTailGenMirror eP tail))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((cR ⊗ₘ cS) ⊗ₘ cP) ◁ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((slotCloseSplitGenMirror (Bx := P' ⊗ P) (R' := R') eS).hom ▷ pCloseTailGenMirror eP tail))))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((cR ⊗ₘ cS) ⊗ₘ cP) ◁ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((slotToCarriedGenMirror (Bx := P' ⊗ P) (R' := R') eS).hom ▷ pClosingTailGenMirror eP tail))))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((cR ⊗ₘ cS) ⊗ₘ cP) ◁ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((prefixRegroupNoFMirror (Bx := P' ⊗ P) (P := P) (S := S) (S' := S') (R' := R')).hom ▷ ((𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail))))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((cR ⊗ₘ cS) ⊗ₘ cP) ◁ ((assocNat (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ N) (𝟙 (P' ⊗ P))).hom ▷ ((𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail)))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((assocNat cR cS cP).hom ▷ (((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail))) ⊗≫
          runitInvUnitSplit.inv ▷ ((cR ⊗ₘ (cS ⊗ₘ cP)) ≫ ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail) ⊗≫
          𝟙 _ := by
        rw [Iso.hom_inv_id]; simp only [id_whiskerRight, whiskerLeft_id]; bicategory
    _ = 𝟙 _ ⊗≫
          ((pextMirror (sPrefixGen₀Mirror cR cS eS M N) cP).hom ≫ runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ (((splitLeftGen₀Mirror cR cS eS M N (P' ⊗ P)).hom ≫ (𝟙 (sSlotGen₀Mirror cR cS eS M N (P' ⊗ P)) ⊗≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ (((cR ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ (slotLift₂₁Mirror (P' ⊗ P) (blockUnitMerge (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ N)).hom ▷ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 (P' ⊗ P))))) ⊗≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ (((cR ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ slotLift₃₁Mirror (P' ⊗ P) (tensorLeftComp₃ R' (assocInv S S' P) (eS ⊗ₘ 𝟙 P) (lunit P)).hom))) ⊗≫ 𝟙 (sSlotGenMirror' cR cS eS M N (P' ⊗ P))) ≫ (splitRightGenMirror' cR cS eS M N (P' ⊗ P)).inv) ▷ assoc R' P (P' ⊗ P)))) ▷ pClosingTailGenMirror eP tail ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((splitRightGenMirror' cR cS eS M N (P' ⊗ P)).hom ▷ pCloseTailGenMirror eP tail)) ⊗≫
          runitInv (unitObj B) ◁ ((blockInterchange (runitInv (unitObj B)) cP).hom ▷ (((cR ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ pCloseTailGenMirror eP tail)) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((unitBlockMerge (cR ⊗ₘ cS) cP).hom ▷ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ pCloseTailGenMirror eP tail))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((cR ⊗ₘ cS) ⊗ₘ cP) ◁ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((slotCloseSplitGenMirror (Bx := P' ⊗ P) (R' := R') eS).hom ▷ pCloseTailGenMirror eP tail))))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((cR ⊗ₘ cS) ⊗ₘ cP) ◁ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((slotToCarriedGenMirror (Bx := P' ⊗ P) (R' := R') eS).hom ▷ pClosingTailGenMirror eP tail))))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((cR ⊗ₘ cS) ⊗ₘ cP) ◁ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((prefixRegroupNoFMirror (Bx := P' ⊗ P) (P := P) (S := S) (S' := S') (R' := R')).hom ▷ ((𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail))))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((cR ⊗ₘ cS) ⊗ₘ cP) ◁ ((assocNat (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ N) (𝟙 (P' ⊗ P))).hom ▷ ((𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail)))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((assocNat cR cS cP).hom ▷ (((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail))) ⊗≫
          runitInvUnitSplit.inv ▷ ((cR ⊗ₘ (cS ⊗ₘ cP)) ≫ ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail) ⊗≫
          𝟙 _ := by
        rw [pextMirror_natural, hlift]
    _ = 𝟙 _ ⊗≫
          (pextMirror (sPrefixGen₀Mirror cR cS eS M N) cP).hom ▷ pClosingTailGenMirror eP tail ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((splitLeftGen₀Mirror cR cS eS M N (P' ⊗ P)).hom ▷ pCloseTailGenMirror eP tail)) ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ (((cR ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ (slotLift₂₁Mirror (P' ⊗ P) (blockUnitMerge (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ N)).hom ▷ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 (P' ⊗ P))))) ▷ pCloseTailGenMirror eP tail)) ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ (((cR ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ slotLift₃₁Mirror (P' ⊗ P) (tensorLeftComp₃ R' (assocInv S S' P) (eS ⊗ₘ 𝟙 P) (lunit P)).hom))) ▷ pCloseTailGenMirror eP tail)) ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ (((splitRightGenMirror' cR cS eS M N (P' ⊗ P)).inv ≫ (splitRightGenMirror' cR cS eS M N (P' ⊗ P)).hom) ▷ pCloseTailGenMirror eP tail)) ⊗≫
          runitInv (unitObj B) ◁ ((blockInterchange (runitInv (unitObj B)) cP).hom ▷ (((cR ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ pCloseTailGenMirror eP tail)) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((unitBlockMerge (cR ⊗ₘ cS) cP).hom ▷ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ pCloseTailGenMirror eP tail))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((cR ⊗ₘ cS) ⊗ₘ cP) ◁ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((slotCloseSplitGenMirror (Bx := P' ⊗ P) (R' := R') eS).hom ▷ pCloseTailGenMirror eP tail))))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((cR ⊗ₘ cS) ⊗ₘ cP) ◁ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((slotToCarriedGenMirror (Bx := P' ⊗ P) (R' := R') eS).hom ▷ pClosingTailGenMirror eP tail))))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((cR ⊗ₘ cS) ⊗ₘ cP) ◁ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((prefixRegroupNoFMirror (Bx := P' ⊗ P) (P := P) (S := S) (S' := S') (R' := R')).hom ▷ ((𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail))))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((cR ⊗ₘ cS) ⊗ₘ cP) ◁ ((assocNat (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ N) (𝟙 (P' ⊗ P))).hom ▷ ((𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail)))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((assocNat cR cS cP).hom ▷ (((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail))) ⊗≫
          runitInvUnitSplit.inv ▷ ((cR ⊗ₘ (cS ⊗ₘ cP)) ≫ ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail) ⊗≫
          𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          (pextMirror (sPrefixGen₀Mirror cR cS eS M N) cP).hom ▷ pClosingTailGenMirror eP tail ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((splitLeftGen₀Mirror cR cS eS M N (P' ⊗ P)).hom ▷ pCloseTailGenMirror eP tail)) ⊗≫
          runitInv (unitObj B) ◁ ((((𝟙 (unitObj B) ⊗ₘ cP) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (P' ⊗ P))) ◁ ((((cR ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ (slotLift₂₁Mirror (P' ⊗ P) (blockUnitMerge (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ N)).hom ▷ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 (P' ⊗ P))))) ▷ pCloseTailGenMirror eP tail ≫ (((cR ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ slotLift₃₁Mirror (P' ⊗ P) (tensorLeftComp₃ R' (assocInv S S' P) (eS ⊗ₘ 𝟙 P) (lunit P)).hom))) ▷ pCloseTailGenMirror eP tail)) ≫ (blockInterchange (runitInv (unitObj B)) cP).hom ▷ ((((cR ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ pCloseTailGenMirror eP tail)) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((unitBlockMerge (cR ⊗ₘ cS) cP).hom ▷ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ pCloseTailGenMirror eP tail))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((cR ⊗ₘ cS) ⊗ₘ cP) ◁ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((slotCloseSplitGenMirror (Bx := P' ⊗ P) (R' := R') eS).hom ▷ pCloseTailGenMirror eP tail))))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((cR ⊗ₘ cS) ⊗ₘ cP) ◁ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((slotToCarriedGenMirror (Bx := P' ⊗ P) (R' := R') eS).hom ▷ pClosingTailGenMirror eP tail))))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((cR ⊗ₘ cS) ⊗ₘ cP) ◁ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((prefixRegroupNoFMirror (Bx := P' ⊗ P) (P := P) (S := S) (S' := S') (R' := R')).hom ▷ ((𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail))))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((cR ⊗ₘ cS) ⊗ₘ cP) ◁ ((assocNat (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ N) (𝟙 (P' ⊗ P))).hom ▷ ((𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail)))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((assocNat cR cS cP).hom ▷ (((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail))) ⊗≫
          runitInvUnitSplit.inv ▷ ((cR ⊗ₘ (cS ⊗ₘ cP)) ≫ ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail) ⊗≫
          𝟙 _ := by
        rw [Iso.inv_hom_id]; simp only [id_whiskerRight, whiskerLeft_id]; bicategory
    _ = 𝟙 _ ⊗≫
          (pextMirror (sPrefixGen₀Mirror cR cS eS M N) cP).hom ▷ pClosingTailGenMirror eP tail ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((splitLeftGen₀Mirror cR cS eS M N (P' ⊗ P)).hom ▷ pCloseTailGenMirror eP tail)) ⊗≫
          runitInv (unitObj B) ◁ ((blockInterchange (runitInv (unitObj B)) cP).hom ▷ ((((cR ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 (P' ⊗ P))))) ≫ pCloseTailGenMirror eP tail) ≫ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (unitObj B ⊗ unitObj B) ⊗ₘ cP)) ◁ ((((cR ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ (slotLift₂₁Mirror (P' ⊗ P) (blockUnitMerge (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ N)).hom ▷ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 (P' ⊗ P))))) ▷ pCloseTailGenMirror eP tail ≫ (((cR ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ slotLift₃₁Mirror (P' ⊗ P) (tensorLeftComp₃ R' (assocInv S S' P) (eS ⊗ₘ 𝟙 P) (lunit P)).hom))) ▷ pCloseTailGenMirror eP tail)) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((unitBlockMerge (cR ⊗ₘ cS) cP).hom ▷ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ pCloseTailGenMirror eP tail))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((cR ⊗ₘ cS) ⊗ₘ cP) ◁ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((slotCloseSplitGenMirror (Bx := P' ⊗ P) (R' := R') eS).hom ▷ pCloseTailGenMirror eP tail))))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((cR ⊗ₘ cS) ⊗ₘ cP) ◁ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((slotToCarriedGenMirror (Bx := P' ⊗ P) (R' := R') eS).hom ▷ pClosingTailGenMirror eP tail))))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((cR ⊗ₘ cS) ⊗ₘ cP) ◁ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((prefixRegroupNoFMirror (Bx := P' ⊗ P) (P := P) (S := S) (S' := S') (R' := R')).hom ▷ ((𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail))))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((cR ⊗ₘ cS) ⊗ₘ cP) ◁ ((assocNat (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ N) (𝟙 (P' ⊗ P))).hom ▷ ((𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail)))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((assocNat cR cS cP).hom ▷ (((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail))) ⊗≫
          runitInvUnitSplit.inv ▷ ((cR ⊗ₘ (cS ⊗ₘ cP)) ≫ ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail) ⊗≫
          𝟙 _ := by
        rw [whisker_exchange (blockInterchange (runitInv (unitObj B)) cP).hom ((((cR ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ (slotLift₂₁Mirror (P' ⊗ P) (blockUnitMerge (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ N)).hom ▷ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 (P' ⊗ P))))) ▷ pCloseTailGenMirror eP tail ≫ (((cR ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ slotLift₃₁Mirror (P' ⊗ P) (tensorLeftComp₃ R' (assocInv S S' P) (eS ⊗ₘ 𝟙 P) (lunit P)).hom))) ▷ pCloseTailGenMirror eP tail)]
    _ = 𝟙 _ ⊗≫
          (pextMirror (sPrefixGen₀Mirror cR cS eS M N) cP).hom ▷ pClosingTailGenMirror eP tail ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((splitLeftGen₀Mirror cR cS eS M N (P' ⊗ P)).hom ▷ pCloseTailGenMirror eP tail)) ⊗≫
          runitInv (unitObj B) ◁ ((blockInterchange (runitInv (unitObj B)) cP).hom ▷ ((((cR ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 (P' ⊗ P))))) ≫ pCloseTailGenMirror eP tail)) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((((𝟙 (unitObj B ⊗ unitObj B) ⊗ₘ cP) ≫ ((cR ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P))) ◁ ((slotLift₂₁Mirror (P' ⊗ P) (blockUnitMerge (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ N)).hom ▷ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 (P' ⊗ P)))) ▷ pCloseTailGenMirror eP tail ≫ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ slotLift₃₁Mirror (P' ⊗ P) (tensorLeftComp₃ R' (assocInv S S' P) (eS ⊗ₘ 𝟙 P) (lunit P)).hom)) ▷ pCloseTailGenMirror eP tail)) ≫ (unitBlockMerge (cR ⊗ₘ cS) cP).hom ▷ (((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ pCloseTailGenMirror eP tail))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((cR ⊗ₘ cS) ⊗ₘ cP) ◁ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((slotCloseSplitGenMirror (Bx := P' ⊗ P) (R' := R') eS).hom ▷ pCloseTailGenMirror eP tail))))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((cR ⊗ₘ cS) ⊗ₘ cP) ◁ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((slotToCarriedGenMirror (Bx := P' ⊗ P) (R' := R') eS).hom ▷ pClosingTailGenMirror eP tail))))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((cR ⊗ₘ cS) ⊗ₘ cP) ◁ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((prefixRegroupNoFMirror (Bx := P' ⊗ P) (P := P) (S := S) (S' := S') (R' := R')).hom ▷ ((𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail))))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((cR ⊗ₘ cS) ⊗ₘ cP) ◁ ((assocNat (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ N) (𝟙 (P' ⊗ P))).hom ▷ ((𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail)))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((assocNat cR cS cP).hom ▷ (((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail))) ⊗≫
          runitInvUnitSplit.inv ▷ ((cR ⊗ₘ (cS ⊗ₘ cP)) ≫ ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail) ⊗≫
          𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          (pextMirror (sPrefixGen₀Mirror cR cS eS M N) cP).hom ▷ pClosingTailGenMirror eP tail ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((splitLeftGen₀Mirror cR cS eS M N (P' ⊗ P)).hom ▷ pCloseTailGenMirror eP tail)) ⊗≫
          runitInv (unitObj B) ◁ ((blockInterchange (runitInv (unitObj B)) cP).hom ▷ ((((cR ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 (P' ⊗ P))))) ≫ pCloseTailGenMirror eP tail)) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((unitBlockMerge (cR ⊗ₘ cS) cP).hom ▷ ((((((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 (P' ⊗ P)))) ≫ pCloseTailGenMirror eP tail) ≫ ((cR ⊗ₘ cS) ⊗ₘ cP) ◁ ((slotLift₂₁Mirror (P' ⊗ P) (blockUnitMerge (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ N)).hom ▷ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 (P' ⊗ P)))) ▷ pCloseTailGenMirror eP tail ≫ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ slotLift₃₁Mirror (P' ⊗ P) (tensorLeftComp₃ R' (assocInv S S' P) (eS ⊗ₘ 𝟙 P) (lunit P)).hom)) ▷ pCloseTailGenMirror eP tail))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((cR ⊗ₘ cS) ⊗ₘ cP) ◁ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((slotCloseSplitGenMirror (Bx := P' ⊗ P) (R' := R') eS).hom ▷ pCloseTailGenMirror eP tail))))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((cR ⊗ₘ cS) ⊗ₘ cP) ◁ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((slotToCarriedGenMirror (Bx := P' ⊗ P) (R' := R') eS).hom ▷ pClosingTailGenMirror eP tail))))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((cR ⊗ₘ cS) ⊗ₘ cP) ◁ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((prefixRegroupNoFMirror (Bx := P' ⊗ P) (P := P) (S := S) (S' := S') (R' := R')).hom ▷ ((𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail))))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((cR ⊗ₘ cS) ⊗ₘ cP) ◁ ((assocNat (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ N) (𝟙 (P' ⊗ P))).hom ▷ ((𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail)))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((assocNat cR cS cP).hom ▷ (((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail))) ⊗≫
          runitInvUnitSplit.inv ▷ ((cR ⊗ₘ (cS ⊗ₘ cP)) ≫ ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail) ⊗≫
          𝟙 _ := by
        rw [whisker_exchange (unitBlockMerge (cR ⊗ₘ cS) cP).hom ((slotLift₂₁Mirror (P' ⊗ P) (blockUnitMerge (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ N)).hom ▷ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 (P' ⊗ P)))) ▷ pCloseTailGenMirror eP tail ≫ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ slotLift₃₁Mirror (P' ⊗ P) (tensorLeftComp₃ R' (assocInv S S' P) (eS ⊗ₘ 𝟙 P) (lunit P)).hom)) ▷ pCloseTailGenMirror eP tail)]
    _ = 𝟙 _ ⊗≫
          (pextMirror (sPrefixGen₀Mirror cR cS eS M N) cP).hom ▷ pClosingTailGenMirror eP tail ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((splitLeftGen₀Mirror cR cS eS M N (P' ⊗ P)).hom ▷ pCloseTailGenMirror eP tail)) ⊗≫
          runitInv (unitObj B) ◁ ((blockInterchange (runitInv (unitObj B)) cP).hom ▷ ((((cR ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 (P' ⊗ P))))) ≫ pCloseTailGenMirror eP tail)) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((unitBlockMerge (cR ⊗ₘ cS) cP).hom ▷ ((((((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 (P' ⊗ P)))) ≫ pCloseTailGenMirror eP tail))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((cR ⊗ₘ cS) ⊗ₘ cP) ◁ ((slotLift₂₁Mirror (P' ⊗ P) (blockUnitMerge (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ N)).hom ▷ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 (P' ⊗ P)))) ▷ pCloseTailGenMirror eP tail))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((cR ⊗ₘ cS) ⊗ₘ cP) ◁ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((slotLift₃₁Mirror (P' ⊗ P) (tensorLeftComp₃ R' (assocInv S S' P) (eS ⊗ₘ 𝟙 P) (lunit P)).hom ≫ (slotCloseSplitGenMirror (Bx := P' ⊗ P) (R' := R') eS).hom) ▷ pCloseTailGenMirror eP tail))))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((cR ⊗ₘ cS) ⊗ₘ cP) ◁ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((slotToCarriedGenMirror (Bx := P' ⊗ P) (R' := R') eS).hom ▷ pClosingTailGenMirror eP tail))))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((cR ⊗ₘ cS) ⊗ₘ cP) ◁ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((prefixRegroupNoFMirror (Bx := P' ⊗ P) (P := P) (S := S) (S' := S') (R' := R')).hom ▷ ((𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail))))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((cR ⊗ₘ cS) ⊗ₘ cP) ◁ ((assocNat (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ N) (𝟙 (P' ⊗ P))).hom ▷ ((𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail)))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((assocNat cR cS cP).hom ▷ (((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail))) ⊗≫
          runitInvUnitSplit.inv ▷ ((cR ⊗ₘ (cS ⊗ₘ cP)) ≫ ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail) ⊗≫
          𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          (pextMirror (sPrefixGen₀Mirror cR cS eS M N) cP).hom ▷ pClosingTailGenMirror eP tail ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((splitLeftGen₀Mirror cR cS eS M N (P' ⊗ P)).hom ▷ pCloseTailGenMirror eP tail)) ⊗≫
          runitInv (unitObj B) ◁ ((blockInterchange (runitInv (unitObj B)) cP).hom ▷ ((((cR ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 (P' ⊗ P))))) ≫ pCloseTailGenMirror eP tail)) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((unitBlockMerge (cR ⊗ₘ cS) cP).hom ▷ ((((((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 (P' ⊗ P)))) ≫ pCloseTailGenMirror eP tail))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((cR ⊗ₘ cS) ⊗ₘ cP) ◁ ((slotLift₂₁Mirror (P' ⊗ P) (blockUnitMerge (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ N)).hom ▷ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 (P' ⊗ P)))) ▷ pCloseTailGenMirror eP tail))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((cR ⊗ₘ cS) ⊗ₘ cP) ◁ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((slotToCarriedGenMirror (Bx := P' ⊗ P) (R' := R') eS).hom ▷ pClosingTailGenMirror eP tail))))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((cR ⊗ₘ cS) ⊗ₘ cP) ◁ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((prefixRegroupNoFMirror (Bx := P' ⊗ P) (P := P) (S := S) (S' := S') (R' := R')).hom ▷ ((𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail))))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((cR ⊗ₘ cS) ⊗ₘ cP) ◁ ((assocNat (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ N) (𝟙 (P' ⊗ P))).hom ▷ ((𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail)))) ⊗≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((assocNat cR cS cP).hom ▷ (((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail))) ⊗≫
          runitInvUnitSplit.inv ▷ ((cR ⊗ₘ (cS ⊗ₘ cP)) ≫ ((𝟙 R' ⊗ₘ M) ⊗ₘ ((𝟙 S' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) ≫ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P))) ≫ pClosingTailGenMirror eP tail) ⊗≫
          𝟙 _ := by
        rw [← slotCloseSplitGenMirror_inv_eq, Iso.inv_hom_id]; simp only [id_whiskerRight, whiskerLeft_id]; bicategory
    _ = _ := by
        simp only [slotLift₂₁Mirror, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
        bicategory

end Frame

end Cattrace.MonoidalBicategory
