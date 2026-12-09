import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevWalkMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotMergedFrameMirror
import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCellsFlat
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPasting
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.WordSplitAssoc
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevLift

/-!
# MIRROR — `coevSGenMirror ⊙ boxNGenMirror` is the slot lift of the `S`-level isomorphism `sLevelGenMirror` (G1, step (B2))

DAG node `lem_three_block_openings_sort_bot_upper_levels_coev` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of lv's
`SortBotLevelsCoevLift` (39d3a9f2), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror; (B2°): `coevSGenMirror ⊙ boxNGenMirror` is the slot lift of `sLevelGenMirror`; the slot `U ⊗ (−)` = `tensorLeft` becomes `(−) ⊗ U` = `tensorRight`).
The Lean text is authoritative; the paragraph below is lv's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). Prepared in su's sandbox (lean/.sandbox/G2/sort_upper) to land right behind the lower module.

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv), step (B) of its proof. The cells of `coevSGenMirror` and `boxNGenMirror` act
inside the slot `(−) ⊗ U_{P'⊗P}` (the seven lifts of `coevExtractMirror`'s cells, the merge/split of the `S`-closing word, the lifted `k9MirrorGen`–`k12MirrorGen`
at `N`, the lifted join, the merge at the carried `P`), two of them inside `C'_P ⊗ (−)` (k5Mirror and `blockUnitMerge C'_S C'_R` "through `C'_R`"),
and one outside (the merge of the `P`-closing word). Their composite is the image `⊗.map₂ (𝟙, sLevelGenMirror)` of the prefix cell `sLevelGenMirror`
(`SortBotLevelsCoevTheta`) under the slot `(−) ⊗ U_{P'⊗P}`, read on the split words: `slotMergeGenMirror` merges `coevPGenMirror`'s target into
`R•_I ⊙ (C'_P ⊗ U_I) ⊙ (U_{P⊗P'} ⊗ Φ) ⊙ a ⊙ (closing of P) ⊙ tail` (`unitBlockMerge⁻¹` and the collected tensorators `splitRightGenMirror⁻¹`),
`slotOutGenMirror` splits `U_{P⊗P'} ⊗ Φ'` back (`splitRightGenMirror'`), moves `R•_I` out of the slot (`blockInterchange⁻¹`), merges `C'_P ⊗ (C'_S ⊗ C'_R)`
(`unitBlockMerge`) and the `P`-closing word (`tensorLeftComp₃`). This is the generic form of MS's "B3a" (`slotS ≪⊗≫ slotN = slotLift`) for
the top route, since `innerOpenMirrorMirror = w1Mirror ⊙ sLevelGenMirror` at the instance.

Proof. `sLevelGenMirror` is the walk `sLevelWalkGen` of five blocks on right-nested words (`SortBotLevelsCoevWalk`); each block lifts into the slot
between the collected tensorators by `WordSplitRightNested` (`map₂_lwhisker`, `map₂_rwhisker`), the tensorators of consecutive blocks cancel,
and the lifted blocks are `liftAGen`, the slot lift of k5Mirror, `liftB₂Gen`, the slot lift of `blockUnitMerge`, `liftB₃Gen ⊙ liftB₄Gen`
(`lift_sLevelGen`, coherence). The slot form `slotMergeGenMirror ; lift ; slotOutGenMirror` and the merged form `coevSGenMirror ⊙ boxNGenMirror` are the two sides of
the generic `slotFrame_eq_merged` (`SlotMergedFrame`), with the merge of the `P`-closing word as its tail cell.
Source: Campbell–Ponto, proof of Proposition 6.11 (the `S`-pair's moves of Figure 6.14, inside the `P`-pair's coevaluation).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans Cattrace.Pseudofunctor.StrongTrans.Word

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section Words

variable {R R' S S' P P' : B} (cR : unitObj B ⟶ R' ⊗ R) (cS : unitObj B ⟶ S' ⊗ S) (eS : S ⊗ S' ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P) (Z : B)

/-- Mirror of `sSlotGen` (`SortBotLevelsCoevLift`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The eight slot factors `U_Z ⊗ ℓᵢ` of the prefix, right-nested (`wordSplit (tensorRight Z) (sPrefixWordGenMirror …)`, objects written out). -/
abbrev sSlotGenMirror :
    unitObj B ⊗ Z ⟶
      (R' ⊗ P) ⊗ Z :=
  (cR ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ runitInv S) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS)) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ assocInv S S' S) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ lunit S) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ N) ⊗ₘ 𝟙 Z)

/-- Mirror of `sSlotGen'` (`SortBotLevelsCoevLift`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The five slot factors of the moved prefix, right-nested. -/
abbrev sSlotGenMirror' :
    unitObj B ⊗ Z ⟶
      (R' ⊗ P) ⊗ Z :=
  (runitInv (unitObj B) ⊗ₘ 𝟙 Z) ≫ ((cR ⊗ₘ cS) ⊗ₘ 𝟙 Z) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 Z) ≫ (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 Z)

/-- Mirror of `splitLeftGen` (`SortBotLevelsCoevLift`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The tensorators of `U_Z ⊗ (−)` collected along the prefix word: `U_Z ⊗ Φ ≅ (U_Z ⊗ C'_R) ⊙ (U_Z ⊗ (f₁ ⊗ 1)) ⊙ ⋯` (`wordSplitIso`). -/
def splitRightGenMirror :
    (sPrefixGenMirror cR cS eS M N ⊗ₘ 𝟙 Z) ≅
      sSlotGenMirror cR cS eS M N Z :=
  wordSplitIso (tensorRight Z) (sPrefixWordGenMirror cR cS eS M N)

/-- Mirror of `splitLeftGen'` (`SortBotLevelsCoevLift`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The tensorators collected along the moved prefix word. -/
def splitRightGenMirror' :
    (sPrefixGenMirror' cR cS eS M N ⊗ₘ 𝟙 Z) ≅
      sSlotGenMirror' cR cS eS M N Z :=
  wordSplitIso (tensorRight Z) (sPrefixWordGenMirror' cR cS eS M N)

end Words

section Blocks

variable {R R' S S' P P' : B} (cS : unitObj B ⟶ S' ⊗ S) (eS : S ⊗ S' ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P) (Z : B)

/-- Mirror of `liftAGen` (`SortBotLevelsCoevLift`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The slot lifts of `coevExtractMirror`'s three cells after `C'_R`: `k2MirrorGen` at `M`, `k3MirrorGen` at `M` under `U_Z ⊗ (L•_R ⊗ U)`, `runitInvTensor R R'`
(`coevSGenMirror`'s first three cells without the factors before `U_Z ⊗ (M ⊗ U)` and without the tail). -/
def liftAGenMirror :
    ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ runitInv S) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS)) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ assocInv S S' S) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ lunit S) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ N) ⊗ₘ 𝟙 Z) ⟶
      (runitInv (R' ⊗ R) ⊗ₘ 𝟙 Z) ≫ (assoc R' R (unitObj B) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ cS)) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (S' ⊗ S))) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ assocInv S S' S) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ lunit S) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ N) ⊗ₘ 𝟙 Z) :=
  𝟙 _ ⊗≫ slotLift₂₂Mirror Z (k2MirrorGen R' M).hom ▷ (((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS)) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ assocInv S S' S) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ lunit S) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ N) ⊗ₘ 𝟙 Z)) ⊗≫ ((𝟙 R' ⊗ₘ runitInv R) ⊗ₘ 𝟙 Z) ◁ (slotLift₂₂Mirror Z (k3MirrorGen R' cS M).hom ▷ (((𝟙 R' ⊗ₘ assocInv S S' S) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ lunit S) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ N) ⊗ₘ 𝟙 Z))) ⊗≫ slotLift₁₂Mirror Z (runitInvTensor R' R).hom ▷ (((𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ cS)) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (S' ⊗ S))) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ assocInv S S' S) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ lunit S) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ N) ⊗ₘ 𝟙 Z)) ⊗≫ 𝟙 _

/-- Mirror of `liftB₂Gen` (`SortBotLevelsCoevLift`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The slot lift of `k16Gen C'_S R R'` (`coevSGenMirror`'s fifth cell, inside the slot). -/
def liftB₂GenMirror :
    (assoc R' R (unitObj B) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ cS)) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (S' ⊗ S))) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ assocInv S S' S) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ lunit S) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ N) ⊗ₘ 𝟙 Z) ⟶
      ((𝟙 (R' ⊗ R) ⊗ₘ cS) ⊗ₘ 𝟙 Z) ≫ (assoc R' R (S' ⊗ S) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (S' ⊗ S))) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ assocInv S S' S) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ lunit S) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ N) ⊗ₘ 𝟙 Z) :=
  𝟙 _ ⊗≫ slotLift₂₂Mirror Z (k16Gen R' R cS).hom ▷ (((𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (S' ⊗ S))) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ assocInv S S' S) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ lunit S) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ N) ⊗ₘ 𝟙 Z)) ⊗≫ 𝟙 _

/-- Mirror of `liftB₃Gen` (`SortBotLevelsCoevLift`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The slot lifts of `k8MirrorGen` at `M` and of the merge of the `S`-closing word (`coevSGenMirror`'s seventh and eighth cells). -/
def liftB₃GenMirror :
    (assoc R' R (S' ⊗ S) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (S' ⊗ S))) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ assocInv S S' S) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ lunit S) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ N) ⊗ₘ 𝟙 Z) ⟶
      (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 Z) ≫ (assoc R' S (S' ⊗ S) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ blockCloseMirrorGen eS S) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ N) ⊗ₘ 𝟙 Z) :=
  𝟙 _ ⊗≫ slotLift₂₂Mirror Z (k8MirrorGen R' M (S' ⊗ S)).hom ▷ (((𝟙 R' ⊗ₘ assocInv S S' S) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ lunit S) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ N) ⊗ₘ 𝟙 Z)) ⊗≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 Z) ◁ ((assoc R' S (S' ⊗ S) ⊗ₘ 𝟙 Z) ◁ (slotLift₃₁Mirror Z (tensorLeftComp₃ R' (assocInv S S' S) (eS ⊗ₘ 𝟙 S) (lunit S)).hom ▷ ((𝟙 R' ⊗ₘ N) ⊗ₘ 𝟙 Z)))

/-- Mirror of `liftB₄Gen` (`SortBotLevelsCoevLift`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The slot lifts of `boxNGenMirror`'s cells: the split of the `S`-closing word, `k9MirrorGen`–`k12MirrorGen` at `N`, the join, the merge at the carried `P`. -/
def liftB₄GenMirror :
    (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 Z) ≫ (assoc R' S (S' ⊗ S) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ blockCloseMirrorGen eS S) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ N) ⊗ₘ 𝟙 Z) ⟶
      (((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 Z) ≫ (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 Z) :=
  (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 Z) ◁ ((assoc R' S (S' ⊗ S) ⊗ₘ 𝟙 Z) ◁ (slotLift₁₃Mirror Z (tensorLeftComp₃ R' (assocInv S S' S) (eS ⊗ₘ 𝟙 S) (lunit S)).inv ▷ ((𝟙 R' ⊗ₘ N) ⊗ₘ 𝟙 Z))) ⊗≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 Z) ◁ ((assoc R' S (S' ⊗ S) ⊗ₘ 𝟙 Z) ◁ (((𝟙 R' ⊗ₘ assocInv S S' S) ⊗ₘ 𝟙 Z) ◁ (((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 Z) ◁ slotLift₂₂Mirror Z (k9MirrorGen R' N).hom))) ⊗≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 Z) ◁ ((assoc R' S (S' ⊗ S) ⊗ₘ 𝟙 Z) ◁ (((𝟙 R' ⊗ₘ assocInv S S' S) ⊗ₘ 𝟙 Z) ◁ (slotLift₂₂Mirror Z (k10MirrorGen R' eS N).hom ▷ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 Z)))) ⊗≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 Z) ◁ ((assoc R' S (S' ⊗ S) ⊗ₘ 𝟙 Z) ◁ (slotLift₂₂Mirror Z (k11MirrorGen R' S S' N).hom ▷ (((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 Z)))) ⊗≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 Z) ◁ (slotLift₂₂Mirror Z (k12MirrorGen R' S S' N).hom ▷ (((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 Z))) ⊗≫ slotLift₂₁Mirror Z (blockUnitMerge (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ N)).hom ▷ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 Z) ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 Z)) ⊗≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 Z) ◁ ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 Z) ◁ slotLift₃₁Mirror Z (tensorLeftComp₃ R' (assocInv S S' P) (eS ⊗ₘ 𝟙 P) (lunit P)).hom)

end Blocks

section Lift

variable {R R' S S' P P' V : B} (cR : unitObj B ⟶ R' ⊗ R) (cS : unitObj B ⟶ S' ⊗ S) (cP : unitObj B ⟶ P' ⊗ P) (eS : S ⊗ S' ⟶ unitObj B)
  (eP : P ⊗ P' ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P) (tail : R' ⊗ P ⟶ V)

/-- Mirror of `pCloseTailGen` (`SortBotLevelsCoevLift`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The `P`-closing word of `splitWordGenMirror`, split, with the tail: what follows `a_{P⊗P',P,R'}` in `coevPGenMirror`'s target. -/
abbrev pCloseTailGenMirror :
    (R' ⊗ P) ⊗ (P' ⊗ P) ⟶
      V :=
  assoc R' P (P' ⊗ P) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail

/-- Mirror of `pTailMergeGen` (`SortBotLevelsCoevLift`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The merge of the `P`-closing word behind `a` (`coevSGenMirror`'s last cell, `slotOutGenMirror`'s last cell), as a cell on `pCloseTailGenMirror`. -/
def pTailMergeGenMirror :
    pCloseTailGenMirror eP tail ⟶
      assoc R' P (P' ⊗ P) ≫ (𝟙 R' ⊗ₘ blockCloseMirrorGen eP P) ≫ tail :=
  𝟙 _ ⊗≫ assoc R' P (P' ⊗ P) ◁ ((tensorLeftComp₃ R' (assocInv P P' P) (eP ⊗ₘ 𝟙 P) (lunit P)).hom ▷ tail)

/-- Mirror of `slotMergeGen` (`SortBotLevelsCoevLift`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `coevPGenMirror`'s target merged into the slot form `R•_I ⊙ (C'_P ⊗ U_I) ⊙ (U_{P⊗P'} ⊗ Φ) ⊙ a ⊙ (closing of P) ⊙ tail`: `blockUnitMerge⁻¹`
splits `C'_P ⊗ C'_R`, the collected tensorators `splitRightGenMirror⁻¹` merge the eight slot factors. -/
def slotMergeGenMirror :
    runitInv (unitObj B) ≫ (cR ⊗ₘ cP) ≫ ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ runitInv S) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ assocInv S S' S) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit S) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ pCloseTailGenMirror eP tail ≅
      runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cP) ≫ (sPrefixGenMirror cR cS eS M N ⊗ₘ 𝟙 (P' ⊗ P)) ≫ pCloseTailGenMirror eP tail :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (unitBlockMerge cR cP).symm (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ runitInv S) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ assocInv S S' S) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit S) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ pCloseTailGenMirror eP tail)) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ cP) (whiskerRightIso (splitRightGenMirror cR cS eS M N (P' ⊗ P)).symm (pCloseTailGenMirror eP tail))) ≪⊗≫
    Iso.refl _

/-- Mirror of `slotOutGen` (`SortBotLevelsCoevLift`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). From the slot form at the moved prefix to `boxNGenMirror`'s target (`boxNWordGenMirror`): the collected tensorators `splitRightGenMirror'` split
`U_{P⊗P'} ⊗ Φ'`, `blockInterchange⁻¹` moves `R•_I` out of the slot, `blockUnitMerge` merges `C'_P ⊗ (C'_S ⊗ C'_R)`, and the `P`-closing word
is merged (`tensorLeftComp₃`, `coevSGenMirror`'s last cell). -/
def slotOutGenMirror :
    runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cP) ≫ (sPrefixGenMirror' cR cS eS M N ⊗ₘ 𝟙 (P' ⊗ P)) ≫ pCloseTailGenMirror eP tail ≅
      boxNWordGenMirror cR cS cP eS eP M N tail :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ cP) (whiskerRightIso (splitRightGenMirror' cR cS eS M N (P' ⊗ P)) (pCloseTailGenMirror eP tail))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (blockInterchange (runitInv (unitObj B)) cP) (((cR ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ pCloseTailGenMirror eP tail)) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerRightIso (unitBlockMerge (cR ⊗ₘ cS) cP) ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ pCloseTailGenMirror eP tail))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((cR ⊗ₘ cS) ⊗ₘ cP) (whiskerLeftIso (((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) (whiskerLeftIso (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) (whiskerLeftIso ((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 (P' ⊗ P)) (whiskerLeftIso (assoc R' P (P' ⊗ P)) (whiskerRightIso (tensorLeftComp₃ R' (assocInv P P' P) (eP ⊗ₘ 𝟙 P) (lunit P)) tail))))))) ≪⊗≫
    Iso.refl _

set_option backward.isDefEq.respectTransparency false in
/-- Mirror of `lift_sLevelGen` (`SortBotLevelsCoevLift`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The lift of `sLevelGenMirror` into the slot `U_Z ⊗ (−)`**: between the collected tensorators, `⊗.map₂ (𝟙, sLevelGenMirror)` is the slot walk of
`slotFrameMirror_eq_merged` with the blocks `liftAGenMirror`, `liftB₂GenMirror`, `liftB₃GenMirror`, `liftB₄GenMirror` and the cells k5Mirror, `blockUnitMerge C'_S C'_R`
(`sLevelGenMirror_hom_rn`, then `map₂_lwhisker`/`map₂_rwhisker` block by block, the tensorators of consecutive blocks cancelling). -/
theorem lift_sLevelGen_mirror (Z : B) :
    (splitRightGenMirror cR cS eS M N Z).inv ≫ (tensorFun B).map₂ ((sLevelGenMirror cR cS eS M N).hom ×ₘ 𝟙 (𝟙 Z)) ≫ (splitRightGenMirror' cR cS eS M N Z).hom =
      slotWalkMirror (runitInvNaturalityWeak cR).hom (blockUnitMerge cR cS).hom (liftAGenMirror cS eS M N Z) (liftB₂GenMirror cS eS M N Z) (liftB₃GenMirror eS M N Z) (liftB₄GenMirror eS M N Z) := by
  rw [← tensorRight_map₂, sLevelGenMirror_hom_rn]
  dsimp only [splitRightGenMirror, splitRightGenMirror', sPrefixWordGenMirror, sPrefixWordGenMirror', sLevelWalkGenMirror, sWalkAGenMirror, sWalkCGenMirror]
  simp only [PrelaxFunctor.map₂_comp, map₂_lwhisker, map₂_rwhisker, Category.assoc]
  dsimp only [rcons]
  simp only [Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc]
  dsimp only [wordSplitRcons, rcons, wordSplit, wordSplitIso, Word.map, Word.eval, tensorRight_map, tensorRight_obj, cell₂₂, cell₁₂, cell₂₁, cell₃₁, cell₁₃]
  simp only [tensorRight_mapComp_eq, tensorRight_map₂, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id, whiskerLeft_id, id_whiskerRight, Category.assoc]
  simp only [slotWalkMirror, liftAGenMirror, liftB₂GenMirror, liftB₃GenMirror, liftB₄GenMirror, slotLift₂₂Mirror, slotLift₁₂Mirror, slotLift₂₁Mirror, slotLift₃₁Mirror, slotLift₁₃Mirror, tensorRightComp₃, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Category.assoc]
  bicategory

/-- Mirror of `coevSGen_boxNGen_eq_lift` (`SortBotLevelsCoevLift`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **(B2) `coevSGenMirror ⊙ boxNGenMirror` is the slot lift of `sLevelGenMirror`**: the two level cells of the canonical opening equal `coevPGenMirror`'s target merged into
the slot form (`slotMergeGenMirror`), the image `⊗.map₂ (𝟙, sLevelGenMirror)` of the `S`-level cell under `(−) ⊗ U_{P'⊗P}` (whiskered under
`R•_I ⊙ (C'_P ⊗ U_I)`, with `a`, the closing of `P` and the tail behind), and the bookkeeping `slotOutGenMirror` back to `boxNWordGenMirror`. -/
theorem coevSGenMirror_boxNGenMirror_eq_lift :
    coevSGenMirror cR cS cP eS eP M N tail ≪≫ boxNGenMirror cR cS cP eS eP M N tail =
      slotMergeGenMirror cR cS cP eS eP M N tail ≪≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ cP) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (sLevelGenMirror cR cS eS M N) (Iso.refl (𝟙 (P' ⊗ P))))) (pCloseTailGenMirror eP tail))) ≪≫ slotOutGenMirror cR cS cP eS eP M N tail := by
  ext
  have hR : (slotMergeGenMirror cR cS cP eS eP M N tail ≪≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ cP) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (sLevelGenMirror cR cS eS M N) (Iso.refl (𝟙 (P' ⊗ P))))) (pCloseTailGenMirror eP tail))) ≪≫ slotOutGenMirror cR cS cP eS eP M N tail).hom = 𝟙 _ ⊗≫ runitInv (unitObj B) ◁ ((unitBlockMerge cR cP).inv ▷ ((((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ runitInv S) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ assocInv S S' S) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit S) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ pCloseTailGenMirror eP tail) ⊗≫ (𝟙 (unitObj B) ⊗ₘ cP) ◁ (((splitRightGenMirror cR cS eS M N (P' ⊗ P)).inv ≫ (tensorFun B).map₂ ((sLevelGenMirror cR cS eS M N).hom ×ₘ 𝟙 (𝟙 (P' ⊗ P))) ≫ (splitRightGenMirror' cR cS eS M N (P' ⊗ P)).hom) ▷ pCloseTailGenMirror eP tail) ⊗≫ (blockInterchange (runitInv (unitObj B)) cP).hom ▷ (((cR ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ pCloseTailGenMirror eP tail) ⊗≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((unitBlockMerge (cR ⊗ₘ cS) cP).hom ▷ (((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ pCloseTailGenMirror eP tail)) ⊗≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((cR ⊗ₘ cS) ⊗ₘ cP) ◁ (((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 (P' ⊗ P))) ◁ pTailMergeGenMirror eP tail))) ⊗≫ 𝟙 _ := by
    simp only [slotMergeGenMirror, slotOutGenMirror, pTailMergeGenMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Category.id_comp, Category.comp_id, Category.assoc]
    bicategory
  rw [hR, lift_sLevelGen_mirror, ← slotFrameMirror_eq_merged]
  simp only [coevSGenMirror, boxNGenMirror, liftAGenMirror, liftB₂GenMirror, liftB₃GenMirror, liftB₄GenMirror, pTailMergeGenMirror, mergedK5Mirror, mergedUBMMirror, slotLift₂₂Mirror, slotLift₁₂Mirror, slotLift₂₁Mirror, slotLift₃₁Mirror, slotLift₁₃Mirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Category.id_comp, Category.comp_id, Category.assoc]
  bicategory

end Lift

end Cattrace.MonoidalBicategory
