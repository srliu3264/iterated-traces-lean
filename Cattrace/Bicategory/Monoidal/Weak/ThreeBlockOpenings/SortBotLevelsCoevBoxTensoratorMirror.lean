import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevBoxRHSMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkPreCellsMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockUnitMergeComp
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevBoxTensorator

/-!
# MIRROR — The box brick: the tensorator residue of `pextF₁_box` (G1, step (E), B345, R6)

DAG node `lem_three_block_openings_sort_bot_upper_levels_coev` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of lv's
`SortBotLevelsCoevBoxTensorator` (f98869da), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror; (E, R6) the tensorator residue of `pextF₁_box` on the upper side: three identities between tensorator cells of `⊗` alone).
The Lean text is authoritative; the paragraph below is lv's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). Prepared in su's sandbox (lean/.sandbox/G2/sort_upper) to land right behind the lower module.

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv). After the common cut (`SortBotLevelsCoevBoxLHS`,
`SortBotLevelsCoevBoxRHS`) and the a-pasting steps R1–R5 (`SortBotLevelsCoevBoxCut`), the two sides of `pextF₁_box` differ by
three identities between tensorator cells of `⊗ : B × B ⥤ B` alone: no `M`, no `a`, no `TX`. They are stated here generically, over
coevaluation-shaped letters `u : I ⟶ X` (`C'_P`), `v : I ⟶ Y` (`C'_S`), `w : I ⟶ K` (`C'_R`), a letter `n : Y ⟶ Y'` (`N ⊗ U_{S'}`) and a
tail `t : X ⊗ Y' ⟶ T` (`a_{P⊗P',P,S'}`).

* `coevBox_slot_front`: the slot cells of the right side (the split of `C'_S ⊙ (N ⊗ U)`, the two rebracketings and the merge
  `C'_P ⊗ C'_S` inside `(R•_I ⊙ −) ⊗ U_K`), followed by the split of `R•_I ⊗ U_K`, equal that split followed by the same cells in the slot
  `(−) ⊗ U_K` under `R•_I ⊗ U_K`: the naturality of `tensorLeftComp` in its second letter.
* `coevBox_slot_splits`: inside the slot `(−) ⊗ U_K`, the right side's cells and the split of `(C'_P ⊗ C'_S) ⊗ U_K` from the rest equal the
  left side's full split of `((C'_P ⊗ U) ⊙ (U ⊗ (C'_S ⊙ N)) ⊙ a) ⊗ U_K` into four letters, the merge back of the first two and the merge
  `C'_P ⊗ C'_S` in the slot: the coherence of the tensorator of `(−) ⊗ U_K`.
* `coevBox_unit_merge_comp`: the merge of `U ⊗ w` with a composite `f₁ ⊙ f₂` in the first factor, after a 2-cell `θ` in the slot, is the
  merge with `f₁`, the merge `compTensorLeftId` with `f₂` and `θ ⊗ U_w`: `blockUnitMerge_comp_right` and `blockUnitMerge_natural_right`.

All three are tensorator coherence; their proofs unfold the named cells to `(tensorFun B).mapComp`/`map₂` of the unitors and associators of
`B × B` (`tensorLeftComp_hom_eq_mapComp_inv`, `tensorLeft_mapComp_eq`, the definitions in `Struct.lean`, `ShadowRearrangement.lean`,
`ShadowThreeBlockOpeningCells.lean`) and use the pseudofunctor laws of `tensorFun B`, or compose the landed brick lemmas named in the
docstrings. Source: Campbell–Ponto, proof of Proposition 6.11 (the tensorator steps written "by coherence").
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section Front

variable {X Y Y' K T : B} (u : unitObj B ⟶ X) (v : unitObj B ⟶ Y) (w : unitObj B ⟶ K) (n : Y ⟶ Y') (t : Y' ⊗ X ⟶ T)

/-- Mirror of `coevBox_slot_front` (`SortBotLevelsCoevBoxTensorator`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). (R6, T1) The front of the right side of `pextF₁_box`: the four slot cells under `R•_I ◁ −` inside `(−) ⊗ U_K` followed by the split
`(tensorLeftComp R•_I − K).inv` equal the split of `(R•_I ⊙ W) ⊗ U_K` first, then the four cells in the slot `(−) ⊗ U_K` under
`(R•_I ⊗ U_K) ◁ −`.

Proof in words: `slotRMirror K (R•_I ◁ θ) = ⊗.map₂ ((R•_I ◁ θ) ×ₘ 𝟙 (𝟙 K))` by definition (`slotRMirror`), so each of the four cells passes
`(tensorLeftComp R•_I − K).inv` by `tensorLeftComp_inv_natural_right R•_I θ K`
(`⊗.map₂ ((x ◁ η) ×ₘ 𝟙 (𝟙 W)) ≫ (tensorLeftComp x y' W).inv = (tensorLeftComp x y W).inv ≫ (x ⊗ₘ 𝟙 W) ◁ ⊗.map₂ (η ×ₘ 𝟙 (𝟙 W))`),
read from the last cell backwards; `whiskerLeft_comp`/`slotRMirror_comp` regroup, `bicategory` closes. -/
theorem coevBoxMirror_slot_front :
    (𝟙 ((runitInv (unitObj B) ≫ (w ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 K ⊗ₘ (runitInv (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ u) ≫ ((v ≫ n) ⊗ₘ 𝟙 X) ≫ t)))) ⊗≫ (runitInv (unitObj B) ≫ (w ⊗ₘ 𝟙 (unitObj B))) ◁ slotRMirror K (runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ u) ◁ ((tensorRightComp v n X).inv ▷ t))) ⊗≫ (runitInv (unitObj B) ≫ (w ⊗ₘ 𝟙 (unitObj B))) ◁ slotRMirror K (runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ u) ◁ (α_ (v ⊗ₘ 𝟙 X) (n ⊗ₘ 𝟙 X) t).hom)) ⊗≫ (runitInv (unitObj B) ≫ (w ⊗ₘ 𝟙 (unitObj B))) ◁ slotRMirror K (runitInv (unitObj B) ◁ (α_ (𝟙 (unitObj B) ⊗ₘ u) (v ⊗ₘ 𝟙 X) ((n ⊗ₘ 𝟙 X) ≫ t)).inv) ⊗≫ (runitInv (unitObj B) ≫ (w ⊗ₘ 𝟙 (unitObj B))) ◁ slotRMirror K (runitInv (unitObj B) ◁ ((unitBlockMerge v u).hom ▷ ((n ⊗ₘ 𝟙 X) ≫ t))) ⊗≫ (runitInv (unitObj B) ≫ (w ⊗ₘ 𝟙 (unitObj B))) ◁ (tensorLeftComp K (runitInv (unitObj B)) ((v ⊗ₘ u) ≫ (n ⊗ₘ 𝟙 X) ≫ t)).inv ⊗≫ 𝟙 ((runitInv (unitObj B) ≫ (w ⊗ₘ 𝟙 (unitObj B))) ≫ ((𝟙 K ⊗ₘ runitInv (unitObj B)) ≫ (𝟙 K ⊗ₘ ((v ⊗ₘ u) ≫ (n ⊗ₘ 𝟙 X) ≫ t)))) : (runitInv (unitObj B) ≫ (w ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 K ⊗ₘ (runitInv (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ u) ≫ ((v ≫ n) ⊗ₘ 𝟙 X) ≫ t))) ⟶ (runitInv (unitObj B) ≫ (w ⊗ₘ 𝟙 (unitObj B))) ≫ ((𝟙 K ⊗ₘ runitInv (unitObj B)) ≫ (𝟙 K ⊗ₘ ((v ⊗ₘ u) ≫ (n ⊗ₘ 𝟙 X) ≫ t)))) =
      (𝟙 ((runitInv (unitObj B) ≫ (w ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 K ⊗ₘ (runitInv (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ u) ≫ ((v ≫ n) ⊗ₘ 𝟙 X) ≫ t)))) ⊗≫ (runitInv (unitObj B) ≫ (w ⊗ₘ 𝟙 (unitObj B))) ◁ (tensorLeftComp K (runitInv (unitObj B)) ((𝟙 (unitObj B) ⊗ₘ u) ≫ ((v ≫ n) ⊗ₘ 𝟙 X) ≫ t)).inv ⊗≫ (runitInv (unitObj B) ≫ (w ⊗ₘ 𝟙 (unitObj B))) ◁ ((𝟙 K ⊗ₘ runitInv (unitObj B)) ◁ slotRMirror K ((𝟙 (unitObj B) ⊗ₘ u) ◁ ((tensorRightComp v n X).inv ▷ t))) ⊗≫ (runitInv (unitObj B) ≫ (w ⊗ₘ 𝟙 (unitObj B))) ◁ ((𝟙 K ⊗ₘ runitInv (unitObj B)) ◁ slotRMirror K ((𝟙 (unitObj B) ⊗ₘ u) ◁ (α_ (v ⊗ₘ 𝟙 X) (n ⊗ₘ 𝟙 X) t).hom)) ⊗≫ (runitInv (unitObj B) ≫ (w ⊗ₘ 𝟙 (unitObj B))) ◁ ((𝟙 K ⊗ₘ runitInv (unitObj B)) ◁ slotRMirror K (α_ (𝟙 (unitObj B) ⊗ₘ u) (v ⊗ₘ 𝟙 X) ((n ⊗ₘ 𝟙 X) ≫ t)).inv) ⊗≫ (runitInv (unitObj B) ≫ (w ⊗ₘ 𝟙 (unitObj B))) ◁ ((𝟙 K ⊗ₘ runitInv (unitObj B)) ◁ slotRMirror K ((unitBlockMerge v u).hom ▷ ((n ⊗ₘ 𝟙 X) ≫ t))) ⊗≫ 𝟙 ((runitInv (unitObj B) ≫ (w ⊗ₘ 𝟙 (unitObj B))) ≫ ((𝟙 K ⊗ₘ runitInv (unitObj B)) ≫ (𝟙 K ⊗ₘ ((v ⊗ₘ u) ≫ (n ⊗ₘ 𝟙 X) ≫ t)))) : (runitInv (unitObj B) ≫ (w ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 K ⊗ₘ (runitInv (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ u) ≫ ((v ≫ n) ⊗ₘ 𝟙 X) ≫ t))) ⟶ (runitInv (unitObj B) ≫ (w ⊗ₘ 𝟙 (unitObj B))) ≫ ((𝟙 K ⊗ₘ runitInv (unitObj B)) ≫ (𝟙 K ⊗ₘ ((v ⊗ₘ u) ≫ (n ⊗ₘ 𝟙 X) ≫ t)))) := by
  -- EJ (G1), 2026-11-15: each slot cell `slotRMirror K (L•_I ◁ θᵢ) = ⊗.map₂ ((L•_I ◁ θᵢ) ×ₘ 𝟙 (𝟙 K))` (by definition of `slotRMirror`) passes
  -- `(tensorLeftComp L•_I − K).inv` by `tensorLeftComp_inv_natural_right L•_I θᵢ K`; the four passes are made from the last cell
  -- backwards (`reassoc_of%` for the inner three) under `(L•_I ⊙ (U_I ⊗ w)) ◁ −`; `bicategory` regroups.
  have n₁ : slotRMirror K (runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ u) ◁ ((tensorRightComp v n X).inv ▷ t))) ≫ (tensorLeftComp K (runitInv (unitObj B)) _).inv = (tensorLeftComp K (runitInv (unitObj B)) _).inv ≫ (𝟙 K ⊗ₘ runitInv (unitObj B)) ◁ slotRMirror K ((𝟙 (unitObj B) ⊗ₘ u) ◁ ((tensorRightComp v n X).inv ▷ t)) :=
      tensorLeftComp_inv_natural_right K (runitInv (unitObj B)) ((𝟙 (unitObj B) ⊗ₘ u) ◁ ((tensorRightComp v n X).inv ▷ t))
  have n₂ : slotRMirror K (runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ u) ◁ (α_ (v ⊗ₘ 𝟙 X) (n ⊗ₘ 𝟙 X) t).hom)) ≫ (tensorLeftComp K (runitInv (unitObj B)) _).inv = (tensorLeftComp K (runitInv (unitObj B)) _).inv ≫ (𝟙 K ⊗ₘ runitInv (unitObj B)) ◁ slotRMirror K ((𝟙 (unitObj B) ⊗ₘ u) ◁ (α_ (v ⊗ₘ 𝟙 X) (n ⊗ₘ 𝟙 X) t).hom) :=
      tensorLeftComp_inv_natural_right K (runitInv (unitObj B)) ((𝟙 (unitObj B) ⊗ₘ u) ◁ (α_ (v ⊗ₘ 𝟙 X) (n ⊗ₘ 𝟙 X) t).hom)
  have n₃ : slotRMirror K (runitInv (unitObj B) ◁ (α_ (𝟙 (unitObj B) ⊗ₘ u) (v ⊗ₘ 𝟙 X) ((n ⊗ₘ 𝟙 X) ≫ t)).inv) ≫ (tensorLeftComp K (runitInv (unitObj B)) _).inv = (tensorLeftComp K (runitInv (unitObj B)) _).inv ≫ (𝟙 K ⊗ₘ runitInv (unitObj B)) ◁ slotRMirror K (α_ (𝟙 (unitObj B) ⊗ₘ u) (v ⊗ₘ 𝟙 X) ((n ⊗ₘ 𝟙 X) ≫ t)).inv :=
      tensorLeftComp_inv_natural_right K (runitInv (unitObj B)) (α_ (𝟙 (unitObj B) ⊗ₘ u) (v ⊗ₘ 𝟙 X) ((n ⊗ₘ 𝟙 X) ≫ t)).inv
  have n₄ : slotRMirror K (runitInv (unitObj B) ◁ ((unitBlockMerge v u).hom ▷ ((n ⊗ₘ 𝟙 X) ≫ t))) ≫ (tensorLeftComp K (runitInv (unitObj B)) ((v ⊗ₘ u) ≫ (n ⊗ₘ 𝟙 X) ≫ t)).inv = (tensorLeftComp K (runitInv (unitObj B)) _).inv ≫ (𝟙 K ⊗ₘ runitInv (unitObj B)) ◁ slotRMirror K ((unitBlockMerge v u).hom ▷ ((n ⊗ₘ 𝟙 X) ≫ t)) :=
      tensorLeftComp_inv_natural_right K (runitInv (unitObj B)) ((unitBlockMerge v u).hom ▷ ((n ⊗ₘ 𝟙 X) ≫ t))
  calc _ = (runitInv (unitObj B) ≫ (w ⊗ₘ 𝟙 (unitObj B))) ◁ (slotRMirror K (runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ u) ◁ ((tensorRightComp v n X).inv ▷ t))) ≫ slotRMirror K (runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ u) ◁ (α_ (v ⊗ₘ 𝟙 X) (n ⊗ₘ 𝟙 X) t).hom)) ≫ slotRMirror K (runitInv (unitObj B) ◁ (α_ (𝟙 (unitObj B) ⊗ₘ u) (v ⊗ₘ 𝟙 X) ((n ⊗ₘ 𝟙 X) ≫ t)).inv) ≫ slotRMirror K (runitInv (unitObj B) ◁ ((unitBlockMerge v u).hom ▷ ((n ⊗ₘ 𝟙 X) ≫ t))) ≫ (tensorLeftComp K (runitInv (unitObj B)) ((v ⊗ₘ u) ≫ (n ⊗ₘ 𝟙 X) ≫ t)).inv) := by
        bicategory
    _ = _ := by
        rw [n₄, reassoc_of% n₃, reassoc_of% n₂, reassoc_of% n₁]
        bicategory

/-- Mirror of `coevBox_slot_splits` (`SortBotLevelsCoevBoxTensorator`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). (R6, B1) Inside the slot `(−) ⊗ U_K`: the right side's four cells (the split of `U_X ⊗ (v ⊙ n)`, two rebracketings, the merge
`u ⊗ v`), the split of `(u ⊗ v) ⊗ U_K` from `((U_X ⊗ n) ⊙ t) ⊗ U_K` and the split of the latter equal the left side's splits
`(tensorLeftComp (u ⊗ U_I) − K).inv`, `(tensorLeftComp (U_X ⊗ (v ⊙ n)) t K).inv`, the split of `U_X ⊗ (v ⊙ n)` in the slot followed by
`(tensorLeftComp (U_X ⊗ v) (U_X ⊗ n) K).inv`, then the merge back `(tensorLeftComp (u ⊗ U_I) (U_X ⊗ v) K).hom` and the merge `u ⊗ v`
in the slot.

Proof in words (EK, G1): expand the four slot cells through the tensorator by the `slotRMirror` laws of `SortBotLevelsCoevSlotLift`
(`slotRMirror_whiskerLeft`, `slotRMirror_whiskerRight`, `slotRMirror_associator`, `slotRMirror_associator_inv`) and unfold `slotRMirror`; every tensorator pair that the
left side splits and merges back cancels (`Iso.hom_inv_id_assoc`, `whiskerLeft_hom_inv_assoc`); what is left differs from the right side by
one `whisker_exchange`: the merge `(tensorLeftComp (u ⊗ U_I) (U_X ⊗ v) K).hom ≫ ⊗.map₂ ((blockUnitMerge u v).hom ×ₘ 𝟙)` of the first two
letters passes the split `(tensorLeftComp (U_X ⊗ n) t K).inv` of the last two (`associator_inv_naturality_right_assoc`,
`whisker_exchange_assoc`, `whiskerLeft_hom_inv`); `bicategory` closes against the right side (whose split is written as `⊗.map₂`, the
unfolded form of `slotRMirror`). -/
theorem coevBoxMirror_slot_splits :
    (𝟙 (𝟙 K ⊗ₘ ((𝟙 (unitObj B) ⊗ₘ u) ≫ ((v ≫ n) ⊗ₘ 𝟙 X) ≫ t)) ⊗≫ slotRMirror K ((𝟙 (unitObj B) ⊗ₘ u) ◁ ((tensorRightComp v n X).inv ▷ t)) ⊗≫ slotRMirror K ((𝟙 (unitObj B) ⊗ₘ u) ◁ (α_ (v ⊗ₘ 𝟙 X) (n ⊗ₘ 𝟙 X) t).hom) ⊗≫ slotRMirror K (α_ (𝟙 (unitObj B) ⊗ₘ u) (v ⊗ₘ 𝟙 X) ((n ⊗ₘ 𝟙 X) ≫ t)).inv ⊗≫ slotRMirror K ((unitBlockMerge v u).hom ▷ ((n ⊗ₘ 𝟙 X) ≫ t)) ⊗≫ (tensorLeftComp K (v ⊗ₘ u) ((n ⊗ₘ 𝟙 X) ≫ t)).inv ⊗≫ (𝟙 K ⊗ₘ (v ⊗ₘ u)) ◁ (tensorLeftComp K (n ⊗ₘ 𝟙 X) t).inv ⊗≫ 𝟙 ((𝟙 K ⊗ₘ (v ⊗ₘ u)) ≫ (𝟙 K ⊗ₘ (n ⊗ₘ 𝟙 X)) ≫ (𝟙 K ⊗ₘ t)) : 𝟙 K ⊗ₘ ((𝟙 (unitObj B) ⊗ₘ u) ≫ ((v ≫ n) ⊗ₘ 𝟙 X) ≫ t) ⟶ (𝟙 K ⊗ₘ (v ⊗ₘ u)) ≫ (𝟙 K ⊗ₘ (n ⊗ₘ 𝟙 X)) ≫ (𝟙 K ⊗ₘ t)) =
      (𝟙 (𝟙 K ⊗ₘ ((𝟙 (unitObj B) ⊗ₘ u) ≫ ((v ≫ n) ⊗ₘ 𝟙 X) ≫ t)) ⊗≫ (tensorLeftComp K (𝟙 (unitObj B) ⊗ₘ u) (((v ≫ n) ⊗ₘ 𝟙 X) ≫ t)).inv ⊗≫ (𝟙 K ⊗ₘ (𝟙 (unitObj B) ⊗ₘ u)) ◁ (tensorLeftComp K ((v ≫ n) ⊗ₘ 𝟙 X) t).inv ⊗≫ (𝟙 K ⊗ₘ (𝟙 (unitObj B) ⊗ₘ u)) ◁ (((tensorFun B).map₂ (𝟙 (𝟙 K) ×ₘ (tensorRightComp v n X).inv) ≫ (tensorLeftComp K (v ⊗ₘ 𝟙 X) (n ⊗ₘ 𝟙 X)).inv) ▷ (𝟙 K ⊗ₘ t)) ⊗≫ (tensorLeftComp K (𝟙 (unitObj B) ⊗ₘ u) (v ⊗ₘ 𝟙 X)).hom ▷ ((𝟙 K ⊗ₘ (n ⊗ₘ 𝟙 X)) ≫ (𝟙 K ⊗ₘ t)) ⊗≫ (slotRMirror K (unitBlockMerge v u).hom) ▷ ((𝟙 K ⊗ₘ (n ⊗ₘ 𝟙 X)) ≫ (𝟙 K ⊗ₘ t)) ⊗≫ 𝟙 ((𝟙 K ⊗ₘ (v ⊗ₘ u)) ≫ (𝟙 K ⊗ₘ (n ⊗ₘ 𝟙 X)) ≫ (𝟙 K ⊗ₘ t)) : 𝟙 K ⊗ₘ ((𝟙 (unitObj B) ⊗ₘ u) ≫ ((v ≫ n) ⊗ₘ 𝟙 X) ≫ t) ⟶ (𝟙 K ⊗ₘ (v ⊗ₘ u)) ≫ (𝟙 K ⊗ₘ (n ⊗ₘ 𝟙 X)) ≫ (𝟙 K ⊗ₘ t)) := by
  -- EK (G1), 2026-11-15: the four slot cells through the tensorator (`slotRMirror_whiskerLeft/_whiskerRight/_associator/_associator_inv`);
  -- every tensorator pair the left side splits and merges back cancels (`Iso.hom_inv_id_assoc`, `whiskerLeft_hom_inv_assoc`); what is left
  -- differs from the right side by one `whisker_exchange`: the merge `(tensorLeftComp (u ⊗ U) (U_X ⊗ v) K).hom ≫ ⊗.map₂ (μ, 𝟙)` of the first
  -- two letters passes the split `(tensorLeftComp (U_X ⊗ n) t K).hom` of the last two (`tail`); `bicategory` does the coherence.
  have tail : (𝟙 K ⊗ₘ (𝟙 (unitObj B) ⊗ₘ u)) ◁ ((𝟙 K ⊗ₘ (v ⊗ₘ 𝟙 X)) ◁ (tensorLeftComp K (n ⊗ₘ 𝟙 X) t).hom) ≫ (α_ (𝟙 K ⊗ₘ (𝟙 (unitObj B) ⊗ₘ u)) (𝟙 K ⊗ₘ (v ⊗ₘ 𝟙 X)) (𝟙 K ⊗ₘ ((n ⊗ₘ 𝟙 X) ≫ t))).inv ≫ (tensorLeftComp K (𝟙 (unitObj B) ⊗ₘ u) (v ⊗ₘ 𝟙 X)).hom ▷ (𝟙 K ⊗ₘ ((n ⊗ₘ 𝟙 X) ≫ t)) ≫ (tensorFun B).map₂ (𝟙 (𝟙 K) ×ₘ (unitBlockMerge v u).hom) ▷ (𝟙 K ⊗ₘ ((n ⊗ₘ 𝟙 X) ≫ t)) ≫ (𝟙 K ⊗ₘ (v ⊗ₘ u)) ◁ (tensorLeftComp K (n ⊗ₘ 𝟙 X) t).inv = (α_ (𝟙 K ⊗ₘ (𝟙 (unitObj B) ⊗ₘ u)) (𝟙 K ⊗ₘ (v ⊗ₘ 𝟙 X)) ((𝟙 K ⊗ₘ (n ⊗ₘ 𝟙 X)) ≫ (𝟙 K ⊗ₘ t))).inv ≫ (tensorLeftComp K (𝟙 (unitObj B) ⊗ₘ u) (v ⊗ₘ 𝟙 X)).hom ▷ ((𝟙 K ⊗ₘ (n ⊗ₘ 𝟙 X)) ≫ (𝟙 K ⊗ₘ t)) ≫ (tensorFun B).map₂ (𝟙 (𝟙 K) ×ₘ (unitBlockMerge v u).hom) ▷ ((𝟙 K ⊗ₘ (n ⊗ₘ 𝟙 X)) ≫ (𝟙 K ⊗ₘ t)) := by
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, whisker_exchange_assoc, whiskerLeft_hom_inv, Category.comp_id]
  calc _ = (tensorLeftComp K (𝟙 (unitObj B) ⊗ₘ u) (((v ≫ n) ⊗ₘ 𝟙 X) ≫ t)).inv ≫ (𝟙 K ⊗ₘ (𝟙 (unitObj B) ⊗ₘ u)) ◁ (tensorLeftComp K ((v ≫ n) ⊗ₘ 𝟙 X) t).inv ≫ (𝟙 K ⊗ₘ (𝟙 (unitObj B) ⊗ₘ u)) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 K) ×ₘ (tensorRightComp v n X).inv) ▷ (𝟙 K ⊗ₘ t)) ≫ (𝟙 K ⊗ₘ (𝟙 (unitObj B) ⊗ₘ u)) ◁ (tensorLeftComp K ((v ⊗ₘ 𝟙 X) ≫ (n ⊗ₘ 𝟙 X)) t).hom ≫ (tensorLeftComp K (𝟙 (unitObj B) ⊗ₘ u) (((v ⊗ₘ 𝟙 X) ≫ (n ⊗ₘ 𝟙 X)) ≫ t)).hom ≫ (tensorLeftComp K (𝟙 (unitObj B) ⊗ₘ u) (((v ⊗ₘ 𝟙 X) ≫ (n ⊗ₘ 𝟙 X)) ≫ t)).inv ≫ (𝟙 K ⊗ₘ (𝟙 (unitObj B) ⊗ₘ u)) ◁ (tensorLeftComp K ((v ⊗ₘ 𝟙 X) ≫ (n ⊗ₘ 𝟙 X)) t).inv ≫ (𝟙 K ⊗ₘ (𝟙 (unitObj B) ⊗ₘ u)) ◁ ((tensorLeftComp K (v ⊗ₘ 𝟙 X) (n ⊗ₘ 𝟙 X)).inv ▷ (𝟙 K ⊗ₘ t)) ≫ (𝟙 K ⊗ₘ (𝟙 (unitObj B) ⊗ₘ u)) ◁ (α_ (𝟙 K ⊗ₘ (v ⊗ₘ 𝟙 X)) (𝟙 K ⊗ₘ (n ⊗ₘ 𝟙 X)) (𝟙 K ⊗ₘ t)).hom ≫ (𝟙 K ⊗ₘ (𝟙 (unitObj B) ⊗ₘ u)) ◁ ((𝟙 K ⊗ₘ (v ⊗ₘ 𝟙 X)) ◁ (tensorLeftComp K (n ⊗ₘ 𝟙 X) t).hom) ≫ (𝟙 K ⊗ₘ (𝟙 (unitObj B) ⊗ₘ u)) ◁ (tensorLeftComp K (v ⊗ₘ 𝟙 X) ((n ⊗ₘ 𝟙 X) ≫ t)).hom ≫ (tensorLeftComp K (𝟙 (unitObj B) ⊗ₘ u) ((v ⊗ₘ 𝟙 X) ≫ (n ⊗ₘ 𝟙 X) ≫ t)).hom ≫ (tensorLeftComp K (𝟙 (unitObj B) ⊗ₘ u) ((v ⊗ₘ 𝟙 X) ≫ (n ⊗ₘ 𝟙 X) ≫ t)).inv ≫ (𝟙 K ⊗ₘ (𝟙 (unitObj B) ⊗ₘ u)) ◁ (tensorLeftComp K (v ⊗ₘ 𝟙 X) ((n ⊗ₘ 𝟙 X) ≫ t)).inv ≫ (α_ (𝟙 K ⊗ₘ (𝟙 (unitObj B) ⊗ₘ u)) (𝟙 K ⊗ₘ (v ⊗ₘ 𝟙 X)) (𝟙 K ⊗ₘ ((n ⊗ₘ 𝟙 X) ≫ t))).inv ≫ (tensorLeftComp K (𝟙 (unitObj B) ⊗ₘ u) (v ⊗ₘ 𝟙 X)).hom ▷ (𝟙 K ⊗ₘ ((n ⊗ₘ 𝟙 X) ≫ t)) ≫ (tensorLeftComp K ((𝟙 (unitObj B) ⊗ₘ u) ≫ (v ⊗ₘ 𝟙 X)) ((n ⊗ₘ 𝟙 X) ≫ t)).hom ≫ (tensorLeftComp K ((𝟙 (unitObj B) ⊗ₘ u) ≫ (v ⊗ₘ 𝟙 X)) ((n ⊗ₘ 𝟙 X) ≫ t)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 K) ×ₘ (unitBlockMerge v u).hom) ▷ (𝟙 K ⊗ₘ ((n ⊗ₘ 𝟙 X) ≫ t)) ≫ (tensorLeftComp K (v ⊗ₘ u) ((n ⊗ₘ 𝟙 X) ≫ t)).hom ≫ (tensorLeftComp K (v ⊗ₘ u) ((n ⊗ₘ 𝟙 X) ≫ t)).inv ≫ (𝟙 K ⊗ₘ (v ⊗ₘ u)) ◁ (tensorLeftComp K (n ⊗ₘ 𝟙 X) t).inv := by
        simp only [slotRMirror_whiskerLeft, slotRMirror_whiskerRight, slotRMirror_associator, slotRMirror_associator_inv]
        simp only [slotRMirror]
        bicategory
    _ = (tensorLeftComp K (𝟙 (unitObj B) ⊗ₘ u) (((v ≫ n) ⊗ₘ 𝟙 X) ≫ t)).inv ≫ (𝟙 K ⊗ₘ (𝟙 (unitObj B) ⊗ₘ u)) ◁ (tensorLeftComp K ((v ≫ n) ⊗ₘ 𝟙 X) t).inv ≫ (𝟙 K ⊗ₘ (𝟙 (unitObj B) ⊗ₘ u)) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 K) ×ₘ (tensorRightComp v n X).inv) ▷ (𝟙 K ⊗ₘ t)) ≫ (𝟙 K ⊗ₘ (𝟙 (unitObj B) ⊗ₘ u)) ◁ ((tensorLeftComp K (v ⊗ₘ 𝟙 X) (n ⊗ₘ 𝟙 X)).inv ▷ (𝟙 K ⊗ₘ t)) ≫ (𝟙 K ⊗ₘ (𝟙 (unitObj B) ⊗ₘ u)) ◁ (α_ (𝟙 K ⊗ₘ (v ⊗ₘ 𝟙 X)) (𝟙 K ⊗ₘ (n ⊗ₘ 𝟙 X)) (𝟙 K ⊗ₘ t)).hom ≫ (𝟙 K ⊗ₘ (𝟙 (unitObj B) ⊗ₘ u)) ◁ ((𝟙 K ⊗ₘ (v ⊗ₘ 𝟙 X)) ◁ (tensorLeftComp K (n ⊗ₘ 𝟙 X) t).hom) ≫ (α_ (𝟙 K ⊗ₘ (𝟙 (unitObj B) ⊗ₘ u)) (𝟙 K ⊗ₘ (v ⊗ₘ 𝟙 X)) (𝟙 K ⊗ₘ ((n ⊗ₘ 𝟙 X) ≫ t))).inv ≫ (tensorLeftComp K (𝟙 (unitObj B) ⊗ₘ u) (v ⊗ₘ 𝟙 X)).hom ▷ (𝟙 K ⊗ₘ ((n ⊗ₘ 𝟙 X) ≫ t)) ≫ (tensorFun B).map₂ (𝟙 (𝟙 K) ×ₘ (unitBlockMerge v u).hom) ▷ (𝟙 K ⊗ₘ ((n ⊗ₘ 𝟙 X) ≫ t)) ≫ (𝟙 K ⊗ₘ (v ⊗ₘ u)) ◁ (tensorLeftComp K (n ⊗ₘ 𝟙 X) t).inv := by
        simp only [Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc]
    _ = (tensorLeftComp K (𝟙 (unitObj B) ⊗ₘ u) (((v ≫ n) ⊗ₘ 𝟙 X) ≫ t)).inv ≫ (𝟙 K ⊗ₘ (𝟙 (unitObj B) ⊗ₘ u)) ◁ (tensorLeftComp K ((v ≫ n) ⊗ₘ 𝟙 X) t).inv ≫ (𝟙 K ⊗ₘ (𝟙 (unitObj B) ⊗ₘ u)) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 K) ×ₘ (tensorRightComp v n X).inv) ▷ (𝟙 K ⊗ₘ t)) ≫ (𝟙 K ⊗ₘ (𝟙 (unitObj B) ⊗ₘ u)) ◁ ((tensorLeftComp K (v ⊗ₘ 𝟙 X) (n ⊗ₘ 𝟙 X)).inv ▷ (𝟙 K ⊗ₘ t)) ≫ (𝟙 K ⊗ₘ (𝟙 (unitObj B) ⊗ₘ u)) ◁ (α_ (𝟙 K ⊗ₘ (v ⊗ₘ 𝟙 X)) (𝟙 K ⊗ₘ (n ⊗ₘ 𝟙 X)) (𝟙 K ⊗ₘ t)).hom ≫ (α_ (𝟙 K ⊗ₘ (𝟙 (unitObj B) ⊗ₘ u)) (𝟙 K ⊗ₘ (v ⊗ₘ 𝟙 X)) ((𝟙 K ⊗ₘ (n ⊗ₘ 𝟙 X)) ≫ (𝟙 K ⊗ₘ t))).inv ≫ (tensorLeftComp K (𝟙 (unitObj B) ⊗ₘ u) (v ⊗ₘ 𝟙 X)).hom ▷ ((𝟙 K ⊗ₘ (n ⊗ₘ 𝟙 X)) ≫ (𝟙 K ⊗ₘ t)) ≫ (tensorFun B).map₂ (𝟙 (𝟙 K) ×ₘ (unitBlockMerge v u).hom) ▷ ((𝟙 K ⊗ₘ (n ⊗ₘ 𝟙 X)) ≫ (𝟙 K ⊗ₘ t)) := by
        rw [tail]
    _ = _ := by
        simp only [slotRMirror]
        bicategory

end Front

section UnitMerge

variable {S X₁ X₂ K K' : B} (f₁ : S ⟶ X₁) (f₂ : X₁ ⟶ X₂) {f' : S ⟶ X₂} (θ : f₁ ≫ f₂ ⟶ f') (w : K ⟶ K')

/-- Mirror of `coevBox_unit_merge_comp` (`SortBotLevelsCoevBoxTensorator`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). (R6, B2) The merge of `U_S ⊗ w` with `(f₁ ⊙ f₂) ⊗ U_{K'}` after a 2-cell `θ : f₁ ⊙ f₂ ⟹ f'` in the slot `(−) ⊗ U_{K'}`: merging
the two letters first (`tensorLeftComp`), applying `θ` in the slot and merging with `U_S ⊗ w` (`blockUnitMerge f' w`) equals merging
`U_S ⊗ w` with `f₁ ⊗ U_{K'}` (`blockUnitMerge f₁ w`), then with `f₂ ⊗ U_{K'}` (`compTensorLeftId w f₁ f₂`), then `θ ⊗ U_w`.

Proof in words: `blockUnitMerge_natural_right θ w` moves `θ` behind the merge: `(U_S ⊗ w) ◁ slotRMirror K' θ ≫ (blockUnitMerge f' w).hom =
(blockUnitMerge (f₁ ≫ f₂) w).hom ≫ ⊗.map₂ (θ ×ₘ 𝟙 w)` (`slotRMirror K' θ = ⊗.map₂ (θ ×ₘ 𝟙 (𝟙 K'))` by definition); `blockUnitMerge_comp_right f₁ f₂ w`
writes `(blockUnitMerge (f₁ ≫ f₂) w).hom = (U_S ⊗ w) ◁ (tensorLeftComp f₁ f₂ K').inv ≫ α⁻¹ ≫ (blockUnitMerge f₁ w).hom ▷ (f₂ ⊗ U_{K'}) ≫
(compTensorLeftId w f₁ f₂).hom`; the pair `(U_S ⊗ w) ◁ (tensorLeftComp f₁ f₂ K').hom ≫ (U_S ⊗ w) ◁ (tensorLeftComp f₁ f₂ K').inv`
cancels (`whiskerLeft_hom_inv_assoc`); `bicategory` closes. -/
theorem coevBoxMirror_unit_merge_comp :
    (𝟙 ((w ⊗ₘ 𝟙 S) ≫ (𝟙 K' ⊗ₘ f₁) ≫ (𝟙 K' ⊗ₘ f₂)) ⊗≫ (w ⊗ₘ 𝟙 S) ◁ (tensorLeftComp K' f₁ f₂).hom ⊗≫ (w ⊗ₘ 𝟙 S) ◁ slotRMirror K' θ ⊗≫ (blockUnitMerge w f').hom ⊗≫ 𝟙 (w ⊗ₘ f') : (w ⊗ₘ 𝟙 S) ≫ (𝟙 K' ⊗ₘ f₁) ≫ (𝟙 K' ⊗ₘ f₂) ⟶ w ⊗ₘ f') =
      (𝟙 ((w ⊗ₘ 𝟙 S) ≫ (𝟙 K' ⊗ₘ f₁) ≫ (𝟙 K' ⊗ₘ f₂)) ⊗≫ (blockUnitMerge w f₁).hom ▷ (𝟙 K' ⊗ₘ f₂) ⊗≫ (compTensorLeftId w f₁ f₂).hom ⊗≫ (tensorFun B).map₂ (𝟙 w ×ₘ θ) ⊗≫ 𝟙 (w ⊗ₘ f') : (w ⊗ₘ 𝟙 S) ≫ (𝟙 K' ⊗ₘ f₁) ≫ (𝟙 K' ⊗ₘ f₂) ⟶ w ⊗ₘ f') := by
  -- EJ (G1), 2026-11-15: `blockUnitMerge_natural_right θ w` moves `θ` behind the merge (`slotRMirror K' θ = ⊗.map₂ (θ ×ₘ 𝟙 (𝟙 K'))` by
  -- definition), `blockUnitMerge_comp_right f₁ f₂ w` splits the merge at `f₁ ⊙ f₂`, the pair `χ.hom ≫ χ.inv` under `(U_S ⊗ w) ◁ −`
  -- cancels (`whiskerLeft_hom_inv`), `bicategory` regroups.
  have h₁ : (w ⊗ₘ 𝟙 S) ◁ slotRMirror K' θ ≫ (blockUnitMerge w f').hom = (blockUnitMerge w (f₁ ≫ f₂)).hom ≫ (tensorFun B).map₂ (𝟙 w ×ₘ θ) :=
      blockUnitMerge_natural_right w θ
  have h₂ := blockUnitMerge_comp_right w f₁ f₂
  calc _ = (w ⊗ₘ 𝟙 S) ◁ (tensorLeftComp K' f₁ f₂).hom ≫ ((w ⊗ₘ 𝟙 S) ◁ slotRMirror K' θ ≫ (blockUnitMerge w f').hom) := by
        bicategory
    _ = (w ⊗ₘ 𝟙 S) ◁ (tensorLeftComp K' f₁ f₂).hom ≫ ((blockUnitMerge w (f₁ ≫ f₂)).hom ≫ (tensorFun B).map₂ (𝟙 w ×ₘ θ)) := by
        rw [h₁]
    _ = ((w ⊗ₘ 𝟙 S) ◁ (tensorLeftComp K' f₁ f₂).hom ≫ (w ⊗ₘ 𝟙 S) ◁ (tensorLeftComp K' f₁ f₂).inv) ≫ (α_ (w ⊗ₘ 𝟙 S) (𝟙 K' ⊗ₘ f₁) (𝟙 K' ⊗ₘ f₂)).inv ≫ (blockUnitMerge w f₁).hom ▷ (𝟙 K' ⊗ₘ f₂) ≫ (compTensorLeftId w f₁ f₂).hom ≫ (tensorFun B).map₂ (𝟙 w ×ₘ θ) := by
        rw [h₂]
        bicategory
    _ = _ := by
        rw [whiskerLeft_hom_inv]
        bicategory

end UnitMerge

end Cattrace.MonoidalBicategory
