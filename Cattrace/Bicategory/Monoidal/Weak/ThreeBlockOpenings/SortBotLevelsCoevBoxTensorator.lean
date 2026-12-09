import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevBoxRHS
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkPreCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitBlockMergeComp
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.TensorWith

/-!
# The box brick: the tensorator residue of `pextF₁_box` (G1, step (E), B345, R6)

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv). After the common cut (`SortBotLevelsCoevBoxLHS`,
`SortBotLevelsCoevBoxRHS`) and the a•-pasting steps R1–R5 (`SortBotLevelsCoevBoxCut`), the two sides of `pextF₁_box` differ by
three identities between tensorator cells of `⊗ : B × B ⥤ B` alone: no `M`, no `a•`, no `TX`. They are stated here generically, over
coevaluation-shaped letters `u : I ⟶ X` (`C'_P`), `v : I ⟶ Y` (`C'_S`), `w : I ⟶ K` (`C'_R`), a letter `n : Y ⟶ Y'` (`N ⊗ U_{S'}`) and a
tail `t : X ⊗ Y' ⟶ T` (`a•_{P⊗P',P,S'}`).

* `coevBox_slot_front`: the slot cells of the right side (the split of `C'_S ⊙ (N ⊗ U)`, the two rebracketings and the merge
  `C'_P ⊗ C'_S` inside `(L•_I ⊙ −) ⊗ U_K`), followed by the split of `L•_I ⊗ U_K`, equal that split followed by the same cells in the slot
  `(−) ⊗ U_K` under `L•_I ⊗ U_K`: the naturality of `tensorRightComp` in its second letter.
* `coevBox_slot_splits`: inside the slot `(−) ⊗ U_K`, the right side's cells and the split of `(C'_P ⊗ C'_S) ⊗ U_K` from the rest equal the
  left side's full split of `((C'_P ⊗ U) ⊙ (U ⊗ (C'_S ⊙ N)) ⊙ a•) ⊗ U_K` into four letters, the merge back of the first two and the merge
  `C'_P ⊗ C'_S` in the slot: the coherence of the tensorator of `(−) ⊗ U_K`.
* `coevBox_unit_merge_comp`: the merge of `U ⊗ w` with a composite `f₁ ⊙ f₂` in the first factor, after a 2-cell `θ` in the slot, is the
  merge with `f₁`, the merge `compTensorRightId` with `f₂` and `θ ⊗ U_w`: `unitBlockMerge_comp_left` and `unitBlockMerge_natural_left`.

All three are tensorator coherence; their proofs unfold the named cells to `(tensorFun B).mapComp`/`map₂` of the unitors and associators of
`B × B` (`tensorRightComp_hom_eq_mapComp_inv`, `tensorRight_mapComp_eq`, the definitions in `Struct.lean`, `ShadowRearrangement.lean`,
`ShadowThreeBlockOpeningCells.lean`) and use the pseudofunctor laws of `tensorFun B`, or compose the landed brick lemmas named in the
docstrings. Source: Campbell–Ponto, proof of Proposition 6.11 (the tensorator steps written "by coherence").
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section Front

variable {X Y Y' K T : B} (u : unitObj B ⟶ X) (v : unitObj B ⟶ Y) (w : unitObj B ⟶ K) (n : Y ⟶ Y') (t : X ⊗ Y' ⟶ T)

/-- (R6, T1) The front of the right side of `pextF₁_box`: the four slot cells under `L•_I ◁ −` inside `(−) ⊗ U_K` followed by the split
`(tensorRightComp L•_I − K).inv` equal the split of `(L•_I ⊙ W) ⊗ U_K` first, then the four cells in the slot `(−) ⊗ U_K` under
`(L•_I ⊗ U_K) ◁ −`.

Proof in words: `slotR K (L•_I ◁ θ) = ⊗.map₂ ((L•_I ◁ θ) ×ₘ 𝟙 (𝟙 K))` by definition (`slotR`), so each of the four cells passes
`(tensorRightComp L•_I − K).inv` by `tensorRightComp_inv_natural_right L•_I θ K`
(`⊗.map₂ ((x ◁ η) ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp x y' W).inv = (tensorRightComp x y W).inv ≫ (x ⊗ₘ 𝟙 W) ◁ ⊗.map₂ (η ×ₘ 𝟙 (𝟙 W))`),
read from the last cell backwards; `whiskerLeft_comp`/`slotR_comp` regroup, `bicategory` closes. -/
theorem coevBox_slot_front :
    (𝟙 ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ w)) ≫
          ((lunitInv (unitObj B) ≫ ((u ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 X ⊗ₘ (v ≫ n)) ≫ t)) ⊗ₘ 𝟙 K)) ⊗≫
      (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ w)) ◁
        slotR K (lunitInv (unitObj B) ◁ ((u ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp X v n).inv ▷ t))) ⊗≫
      (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ w)) ◁
        slotR K (lunitInv (unitObj B) ◁ ((u ⊗ₘ 𝟙 (unitObj B)) ◁ (α_ (𝟙 X ⊗ₘ v) (𝟙 X ⊗ₘ n) t).hom)) ⊗≫
      (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ w)) ◁
        slotR K (lunitInv (unitObj B) ◁ (α_ (u ⊗ₘ 𝟙 (unitObj B)) (𝟙 X ⊗ₘ v) ((𝟙 X ⊗ₘ n) ≫ t)).inv) ⊗≫
      (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ w)) ◁
        slotR K (lunitInv (unitObj B) ◁ ((blockUnitMerge u v).hom ▷ ((𝟙 X ⊗ₘ n) ≫ t))) ⊗≫
      (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ w)) ◁
        (tensorRightComp (lunitInv (unitObj B)) ((u ⊗ₘ v) ≫ (𝟙 X ⊗ₘ n) ≫ t) K).inv ⊗≫
      𝟙 ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ w)) ≫
          ((lunitInv (unitObj B) ⊗ₘ 𝟙 K) ≫ (((u ⊗ₘ v) ≫ (𝟙 X ⊗ₘ n) ≫ t) ⊗ₘ 𝟙 K))) :
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ w)) ≫
          ((lunitInv (unitObj B) ≫ ((u ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 X ⊗ₘ (v ≫ n)) ≫ t)) ⊗ₘ 𝟙 K) ⟶
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ w)) ≫
          ((lunitInv (unitObj B) ⊗ₘ 𝟙 K) ≫ (((u ⊗ₘ v) ≫ (𝟙 X ⊗ₘ n) ≫ t) ⊗ₘ 𝟙 K))) =
    (𝟙 ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ w)) ≫
          ((lunitInv (unitObj B) ≫ ((u ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 X ⊗ₘ (v ≫ n)) ≫ t)) ⊗ₘ 𝟙 K)) ⊗≫
      (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ w)) ◁
        (tensorRightComp (lunitInv (unitObj B)) ((u ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 X ⊗ₘ (v ≫ n)) ≫ t) K).inv ⊗≫
      (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ w)) ◁
        ((lunitInv (unitObj B) ⊗ₘ 𝟙 K) ◁ slotR K ((u ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp X v n).inv ▷ t))) ⊗≫
      (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ w)) ◁
        ((lunitInv (unitObj B) ⊗ₘ 𝟙 K) ◁ slotR K ((u ⊗ₘ 𝟙 (unitObj B)) ◁ (α_ (𝟙 X ⊗ₘ v) (𝟙 X ⊗ₘ n) t).hom)) ⊗≫
      (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ w)) ◁
        ((lunitInv (unitObj B) ⊗ₘ 𝟙 K) ◁ slotR K (α_ (u ⊗ₘ 𝟙 (unitObj B)) (𝟙 X ⊗ₘ v) ((𝟙 X ⊗ₘ n) ≫ t)).inv) ⊗≫
      (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ w)) ◁
        ((lunitInv (unitObj B) ⊗ₘ 𝟙 K) ◁ slotR K ((blockUnitMerge u v).hom ▷ ((𝟙 X ⊗ₘ n) ≫ t))) ⊗≫
      𝟙 ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ w)) ≫
          ((lunitInv (unitObj B) ⊗ₘ 𝟙 K) ≫ (((u ⊗ₘ v) ≫ (𝟙 X ⊗ₘ n) ≫ t) ⊗ₘ 𝟙 K))) :
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ w)) ≫
          ((lunitInv (unitObj B) ≫ ((u ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 X ⊗ₘ (v ≫ n)) ≫ t)) ⊗ₘ 𝟙 K) ⟶
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ w)) ≫
          ((lunitInv (unitObj B) ⊗ₘ 𝟙 K) ≫ (((u ⊗ₘ v) ≫ (𝟙 X ⊗ₘ n) ≫ t) ⊗ₘ 𝟙 K))) := by
  -- EJ (G1), 2026-11-15: each slot cell `slotR K (L•_I ◁ θᵢ) = ⊗.map₂ ((L•_I ◁ θᵢ) ×ₘ 𝟙 (𝟙 K))` (by definition of `slotR`) passes
  -- `(tensorRightComp L•_I − K).inv` by `tensorRightComp_inv_natural_right L•_I θᵢ K`; the four passes are made from the last cell
  -- backwards (`reassoc_of%` for the inner three) under `(L•_I ⊙ (U_I ⊗ w)) ◁ −`; `bicategory` regroups.
  have n₁ : slotR K (lunitInv (unitObj B) ◁ ((u ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp X v n).inv ▷ t))) ≫
        (tensorRightComp (lunitInv (unitObj B)) _ K).inv =
      (tensorRightComp (lunitInv (unitObj B)) _ K).inv ≫
        (lunitInv (unitObj B) ⊗ₘ 𝟙 K) ◁ slotR K ((u ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp X v n).inv ▷ t)) :=
    tensorRightComp_inv_natural_right (lunitInv (unitObj B)) ((u ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp X v n).inv ▷ t)) K
  have n₂ : slotR K (lunitInv (unitObj B) ◁ ((u ⊗ₘ 𝟙 (unitObj B)) ◁ (α_ (𝟙 X ⊗ₘ v) (𝟙 X ⊗ₘ n) t).hom)) ≫
        (tensorRightComp (lunitInv (unitObj B)) _ K).inv =
      (tensorRightComp (lunitInv (unitObj B)) _ K).inv ≫
        (lunitInv (unitObj B) ⊗ₘ 𝟙 K) ◁ slotR K ((u ⊗ₘ 𝟙 (unitObj B)) ◁ (α_ (𝟙 X ⊗ₘ v) (𝟙 X ⊗ₘ n) t).hom) :=
    tensorRightComp_inv_natural_right (lunitInv (unitObj B)) ((u ⊗ₘ 𝟙 (unitObj B)) ◁ (α_ (𝟙 X ⊗ₘ v) (𝟙 X ⊗ₘ n) t).hom) K
  have n₃ : slotR K (lunitInv (unitObj B) ◁ (α_ (u ⊗ₘ 𝟙 (unitObj B)) (𝟙 X ⊗ₘ v) ((𝟙 X ⊗ₘ n) ≫ t)).inv) ≫
        (tensorRightComp (lunitInv (unitObj B)) _ K).inv =
      (tensorRightComp (lunitInv (unitObj B)) _ K).inv ≫
        (lunitInv (unitObj B) ⊗ₘ 𝟙 K) ◁ slotR K (α_ (u ⊗ₘ 𝟙 (unitObj B)) (𝟙 X ⊗ₘ v) ((𝟙 X ⊗ₘ n) ≫ t)).inv :=
    tensorRightComp_inv_natural_right (lunitInv (unitObj B)) (α_ (u ⊗ₘ 𝟙 (unitObj B)) (𝟙 X ⊗ₘ v) ((𝟙 X ⊗ₘ n) ≫ t)).inv K
  have n₄ : slotR K (lunitInv (unitObj B) ◁ ((blockUnitMerge u v).hom ▷ ((𝟙 X ⊗ₘ n) ≫ t))) ≫
        (tensorRightComp (lunitInv (unitObj B)) ((u ⊗ₘ v) ≫ (𝟙 X ⊗ₘ n) ≫ t) K).inv =
      (tensorRightComp (lunitInv (unitObj B)) _ K).inv ≫
        (lunitInv (unitObj B) ⊗ₘ 𝟙 K) ◁ slotR K ((blockUnitMerge u v).hom ▷ ((𝟙 X ⊗ₘ n) ≫ t)) :=
    tensorRightComp_inv_natural_right (lunitInv (unitObj B)) ((blockUnitMerge u v).hom ▷ ((𝟙 X ⊗ₘ n) ≫ t)) K
  calc _ = (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ w)) ◁
        (slotR K (lunitInv (unitObj B) ◁ ((u ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp X v n).inv ▷ t))) ≫
          slotR K (lunitInv (unitObj B) ◁ ((u ⊗ₘ 𝟙 (unitObj B)) ◁ (α_ (𝟙 X ⊗ₘ v) (𝟙 X ⊗ₘ n) t).hom)) ≫
          slotR K (lunitInv (unitObj B) ◁ (α_ (u ⊗ₘ 𝟙 (unitObj B)) (𝟙 X ⊗ₘ v) ((𝟙 X ⊗ₘ n) ≫ t)).inv) ≫
          slotR K (lunitInv (unitObj B) ◁ ((blockUnitMerge u v).hom ▷ ((𝟙 X ⊗ₘ n) ≫ t))) ≫
          (tensorRightComp (lunitInv (unitObj B)) ((u ⊗ₘ v) ≫ (𝟙 X ⊗ₘ n) ≫ t) K).inv) := by
        bicategory
    _ = _ := by
        rw [n₄, reassoc_of% n₃, reassoc_of% n₂, reassoc_of% n₁]
        bicategory

/-- (R6, B1) Inside the slot `(−) ⊗ U_K`: the right side's four cells (the split of `U_X ⊗ (v ⊙ n)`, two rebracketings, the merge
`u ⊗ v`), the split of `(u ⊗ v) ⊗ U_K` from `((U_X ⊗ n) ⊙ t) ⊗ U_K` and the split of the latter equal the left side's splits
`(tensorRightComp (u ⊗ U_I) − K).inv`, `(tensorRightComp (U_X ⊗ (v ⊙ n)) t K).inv`, the split of `U_X ⊗ (v ⊙ n)` in the slot followed by
`(tensorRightComp (U_X ⊗ v) (U_X ⊗ n) K).inv`, then the merge back `(tensorRightComp (u ⊗ U_I) (U_X ⊗ v) K).hom` and the merge `u ⊗ v`
in the slot.

Proof in words (EK, G1): expand the four slot cells through the tensorator by the `slotR` laws of `SortBotLevelsCoevSlotLift`
(`slotR_whiskerLeft`, `slotR_whiskerRight`, `slotR_associator`, `slotR_associator_inv`) and unfold `slotR`; every tensorator pair that the
left side splits and merges back cancels (`Iso.hom_inv_id_assoc`, `whiskerLeft_hom_inv_assoc`); what is left differs from the right side by
one `whisker_exchange`: the merge `(tensorRightComp (u ⊗ U_I) (U_X ⊗ v) K).hom ≫ ⊗.map₂ ((blockUnitMerge u v).hom ×ₘ 𝟙)` of the first two
letters passes the split `(tensorRightComp (U_X ⊗ n) t K).inv` of the last two (`associator_inv_naturality_right_assoc`,
`whisker_exchange_assoc`, `whiskerLeft_hom_inv`); `bicategory` closes against the right side (whose split is written as `⊗.map₂`, the
unfolded form of `slotR`). -/
theorem coevBox_slot_splits :
    (𝟙 (((u ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 X ⊗ₘ (v ≫ n)) ≫ t) ⊗ₘ 𝟙 K) ⊗≫
      slotR K ((u ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp X v n).inv ▷ t)) ⊗≫
      slotR K ((u ⊗ₘ 𝟙 (unitObj B)) ◁ (α_ (𝟙 X ⊗ₘ v) (𝟙 X ⊗ₘ n) t).hom) ⊗≫
      slotR K (α_ (u ⊗ₘ 𝟙 (unitObj B)) (𝟙 X ⊗ₘ v) ((𝟙 X ⊗ₘ n) ≫ t)).inv ⊗≫
      slotR K ((blockUnitMerge u v).hom ▷ ((𝟙 X ⊗ₘ n) ≫ t)) ⊗≫
      (tensorRightComp (u ⊗ₘ v) ((𝟙 X ⊗ₘ n) ≫ t) K).inv ⊗≫
      ((u ⊗ₘ v) ⊗ₘ 𝟙 K) ◁ (tensorRightComp (𝟙 X ⊗ₘ n) t K).inv ⊗≫
      𝟙 (((u ⊗ₘ v) ⊗ₘ 𝟙 K) ≫ ((𝟙 X ⊗ₘ n) ⊗ₘ 𝟙 K) ≫ (t ⊗ₘ 𝟙 K)) :
        ((u ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 X ⊗ₘ (v ≫ n)) ≫ t) ⊗ₘ 𝟙 K ⟶
          ((u ⊗ₘ v) ⊗ₘ 𝟙 K) ≫ ((𝟙 X ⊗ₘ n) ⊗ₘ 𝟙 K) ≫ (t ⊗ₘ 𝟙 K)) =
    (𝟙 (((u ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 X ⊗ₘ (v ≫ n)) ≫ t) ⊗ₘ 𝟙 K) ⊗≫
      (tensorRightComp (u ⊗ₘ 𝟙 (unitObj B)) ((𝟙 X ⊗ₘ (v ≫ n)) ≫ t) K).inv ⊗≫
      ((u ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 K) ◁ (tensorRightComp (𝟙 X ⊗ₘ (v ≫ n)) t K).inv ⊗≫
      ((u ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 K) ◁
        (((tensorFun B).map₂ ((tensorLeftComp X v n).inv ×ₘ 𝟙 (𝟙 K)) ≫
          (tensorRightComp (𝟙 X ⊗ₘ v) (𝟙 X ⊗ₘ n) K).inv) ▷ (t ⊗ₘ 𝟙 K)) ⊗≫
      (tensorRightComp (u ⊗ₘ 𝟙 (unitObj B)) (𝟙 X ⊗ₘ v) K).hom ▷ (((𝟙 X ⊗ₘ n) ⊗ₘ 𝟙 K) ≫ (t ⊗ₘ 𝟙 K)) ⊗≫
      (slotR K (blockUnitMerge u v).hom) ▷ (((𝟙 X ⊗ₘ n) ⊗ₘ 𝟙 K) ≫ (t ⊗ₘ 𝟙 K)) ⊗≫
      𝟙 (((u ⊗ₘ v) ⊗ₘ 𝟙 K) ≫ ((𝟙 X ⊗ₘ n) ⊗ₘ 𝟙 K) ≫ (t ⊗ₘ 𝟙 K)) :
        ((u ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 X ⊗ₘ (v ≫ n)) ≫ t) ⊗ₘ 𝟙 K ⟶
          ((u ⊗ₘ v) ⊗ₘ 𝟙 K) ≫ ((𝟙 X ⊗ₘ n) ⊗ₘ 𝟙 K) ≫ (t ⊗ₘ 𝟙 K)) := by
  -- EK (G1), 2026-11-15: the four slot cells through the tensorator (`slotR_whiskerLeft/_whiskerRight/_associator/_associator_inv`);
  -- every tensorator pair the left side splits and merges back cancels (`Iso.hom_inv_id_assoc`, `whiskerLeft_hom_inv_assoc`); what is left
  -- differs from the right side by one `whisker_exchange`: the merge `(tensorRightComp (u ⊗ U) (U_X ⊗ v) K).hom ≫ ⊗.map₂ (μ, 𝟙)` of the first
  -- two letters passes the split `(tensorRightComp (U_X ⊗ n) t K).hom` of the last two (`tail`); `bicategory` does the coherence.
  have tail :
        ((u ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 K) ◁ (((𝟙 X ⊗ₘ v) ⊗ₘ 𝟙 K) ◁ (tensorRightComp (𝟙 X ⊗ₘ n) t K).hom) ≫
        (α_ ((u ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 K) ((𝟙 X ⊗ₘ v) ⊗ₘ 𝟙 K) (((𝟙 X ⊗ₘ n) ≫ t) ⊗ₘ 𝟙 K)).inv ≫
        (tensorRightComp (u ⊗ₘ 𝟙 (unitObj B)) (𝟙 X ⊗ₘ v) K).hom ▷ (((𝟙 X ⊗ₘ n) ≫ t) ⊗ₘ 𝟙 K) ≫
        (tensorFun B).map₂ ((blockUnitMerge u v).hom ×ₘ 𝟙 (𝟙 K)) ▷ (((𝟙 X ⊗ₘ n) ≫ t) ⊗ₘ 𝟙 K) ≫
        ((u ⊗ₘ v) ⊗ₘ 𝟙 K) ◁ (tensorRightComp (𝟙 X ⊗ₘ n) t K).inv =
        (α_ ((u ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 K) ((𝟙 X ⊗ₘ v) ⊗ₘ 𝟙 K) (((𝟙 X ⊗ₘ n) ⊗ₘ 𝟙 K) ≫ (t ⊗ₘ 𝟙 K))).inv ≫
        (tensorRightComp (u ⊗ₘ 𝟙 (unitObj B)) (𝟙 X ⊗ₘ v) K).hom ▷ (((𝟙 X ⊗ₘ n) ⊗ₘ 𝟙 K) ≫ (t ⊗ₘ 𝟙 K)) ≫
        (tensorFun B).map₂ ((blockUnitMerge u v).hom ×ₘ 𝟙 (𝟙 K)) ▷ (((𝟙 X ⊗ₘ n) ⊗ₘ 𝟙 K) ≫ (t ⊗ₘ 𝟙 K)) := by
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, whisker_exchange_assoc, whiskerLeft_hom_inv, Category.comp_id]
  calc _ = (tensorRightComp (u ⊗ₘ 𝟙 (unitObj B)) ((𝟙 X ⊗ₘ (v ≫ n)) ≫ t) K).inv ≫
        ((u ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 K) ◁ (tensorRightComp (𝟙 X ⊗ₘ (v ≫ n)) t K).inv ≫
        ((u ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 K) ◁ ((tensorFun B).map₂ ((tensorLeftComp X v n).inv ×ₘ 𝟙 (𝟙 K)) ▷ (t ⊗ₘ 𝟙 K)) ≫
        ((u ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 K) ◁ (tensorRightComp ((𝟙 X ⊗ₘ v) ≫ (𝟙 X ⊗ₘ n)) t K).hom ≫
        (tensorRightComp (u ⊗ₘ 𝟙 (unitObj B)) (((𝟙 X ⊗ₘ v) ≫ (𝟙 X ⊗ₘ n)) ≫ t) K).hom ≫
        (tensorRightComp (u ⊗ₘ 𝟙 (unitObj B)) (((𝟙 X ⊗ₘ v) ≫ (𝟙 X ⊗ₘ n)) ≫ t) K).inv ≫
        ((u ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 K) ◁ (tensorRightComp ((𝟙 X ⊗ₘ v) ≫ (𝟙 X ⊗ₘ n)) t K).inv ≫
        ((u ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 K) ◁ ((tensorRightComp (𝟙 X ⊗ₘ v) (𝟙 X ⊗ₘ n) K).inv ▷ (t ⊗ₘ 𝟙 K)) ≫
        ((u ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 K) ◁ (α_ ((𝟙 X ⊗ₘ v) ⊗ₘ 𝟙 K) ((𝟙 X ⊗ₘ n) ⊗ₘ 𝟙 K) (t ⊗ₘ 𝟙 K)).hom ≫
        ((u ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 K) ◁ (((𝟙 X ⊗ₘ v) ⊗ₘ 𝟙 K) ◁ (tensorRightComp (𝟙 X ⊗ₘ n) t K).hom) ≫
        ((u ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 K) ◁ (tensorRightComp (𝟙 X ⊗ₘ v) ((𝟙 X ⊗ₘ n) ≫ t) K).hom ≫
        (tensorRightComp (u ⊗ₘ 𝟙 (unitObj B)) ((𝟙 X ⊗ₘ v) ≫ (𝟙 X ⊗ₘ n) ≫ t) K).hom ≫
        (tensorRightComp (u ⊗ₘ 𝟙 (unitObj B)) ((𝟙 X ⊗ₘ v) ≫ (𝟙 X ⊗ₘ n) ≫ t) K).inv ≫
        ((u ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 K) ◁ (tensorRightComp (𝟙 X ⊗ₘ v) ((𝟙 X ⊗ₘ n) ≫ t) K).inv ≫
        (α_ ((u ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 K) ((𝟙 X ⊗ₘ v) ⊗ₘ 𝟙 K) (((𝟙 X ⊗ₘ n) ≫ t) ⊗ₘ 𝟙 K)).inv ≫
        (tensorRightComp (u ⊗ₘ 𝟙 (unitObj B)) (𝟙 X ⊗ₘ v) K).hom ▷ (((𝟙 X ⊗ₘ n) ≫ t) ⊗ₘ 𝟙 K) ≫
        (tensorRightComp ((u ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 X ⊗ₘ v)) ((𝟙 X ⊗ₘ n) ≫ t) K).hom ≫
        (tensorRightComp ((u ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 X ⊗ₘ v)) ((𝟙 X ⊗ₘ n) ≫ t) K).inv ≫
        (tensorFun B).map₂ ((blockUnitMerge u v).hom ×ₘ 𝟙 (𝟙 K)) ▷ (((𝟙 X ⊗ₘ n) ≫ t) ⊗ₘ 𝟙 K) ≫
        (tensorRightComp (u ⊗ₘ v) ((𝟙 X ⊗ₘ n) ≫ t) K).hom ≫
        (tensorRightComp (u ⊗ₘ v) ((𝟙 X ⊗ₘ n) ≫ t) K).inv ≫
        ((u ⊗ₘ v) ⊗ₘ 𝟙 K) ◁ (tensorRightComp (𝟙 X ⊗ₘ n) t K).inv := by
        simp only [slotR_whiskerLeft, slotR_whiskerRight, slotR_associator, slotR_associator_inv]
        simp only [slotR]
        bicategory
    _ = (tensorRightComp (u ⊗ₘ 𝟙 (unitObj B)) ((𝟙 X ⊗ₘ (v ≫ n)) ≫ t) K).inv ≫
        ((u ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 K) ◁ (tensorRightComp (𝟙 X ⊗ₘ (v ≫ n)) t K).inv ≫
        ((u ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 K) ◁ ((tensorFun B).map₂ ((tensorLeftComp X v n).inv ×ₘ 𝟙 (𝟙 K)) ▷ (t ⊗ₘ 𝟙 K)) ≫
        ((u ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 K) ◁ ((tensorRightComp (𝟙 X ⊗ₘ v) (𝟙 X ⊗ₘ n) K).inv ▷ (t ⊗ₘ 𝟙 K)) ≫
        ((u ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 K) ◁ (α_ ((𝟙 X ⊗ₘ v) ⊗ₘ 𝟙 K) ((𝟙 X ⊗ₘ n) ⊗ₘ 𝟙 K) (t ⊗ₘ 𝟙 K)).hom ≫
        ((u ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 K) ◁ (((𝟙 X ⊗ₘ v) ⊗ₘ 𝟙 K) ◁ (tensorRightComp (𝟙 X ⊗ₘ n) t K).hom) ≫
        (α_ ((u ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 K) ((𝟙 X ⊗ₘ v) ⊗ₘ 𝟙 K) (((𝟙 X ⊗ₘ n) ≫ t) ⊗ₘ 𝟙 K)).inv ≫
        (tensorRightComp (u ⊗ₘ 𝟙 (unitObj B)) (𝟙 X ⊗ₘ v) K).hom ▷ (((𝟙 X ⊗ₘ n) ≫ t) ⊗ₘ 𝟙 K) ≫
        (tensorFun B).map₂ ((blockUnitMerge u v).hom ×ₘ 𝟙 (𝟙 K)) ▷ (((𝟙 X ⊗ₘ n) ≫ t) ⊗ₘ 𝟙 K) ≫
        ((u ⊗ₘ v) ⊗ₘ 𝟙 K) ◁ (tensorRightComp (𝟙 X ⊗ₘ n) t K).inv := by
        simp only [Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc]
    _ = (tensorRightComp (u ⊗ₘ 𝟙 (unitObj B)) ((𝟙 X ⊗ₘ (v ≫ n)) ≫ t) K).inv ≫
        ((u ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 K) ◁ (tensorRightComp (𝟙 X ⊗ₘ (v ≫ n)) t K).inv ≫
        ((u ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 K) ◁ ((tensorFun B).map₂ ((tensorLeftComp X v n).inv ×ₘ 𝟙 (𝟙 K)) ▷ (t ⊗ₘ 𝟙 K)) ≫
        ((u ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 K) ◁ ((tensorRightComp (𝟙 X ⊗ₘ v) (𝟙 X ⊗ₘ n) K).inv ▷ (t ⊗ₘ 𝟙 K)) ≫
        ((u ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 K) ◁ (α_ ((𝟙 X ⊗ₘ v) ⊗ₘ 𝟙 K) ((𝟙 X ⊗ₘ n) ⊗ₘ 𝟙 K) (t ⊗ₘ 𝟙 K)).hom ≫
        (α_ ((u ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 K) ((𝟙 X ⊗ₘ v) ⊗ₘ 𝟙 K) (((𝟙 X ⊗ₘ n) ⊗ₘ 𝟙 K) ≫ (t ⊗ₘ 𝟙 K))).inv ≫
        (tensorRightComp (u ⊗ₘ 𝟙 (unitObj B)) (𝟙 X ⊗ₘ v) K).hom ▷ (((𝟙 X ⊗ₘ n) ⊗ₘ 𝟙 K) ≫ (t ⊗ₘ 𝟙 K)) ≫
        (tensorFun B).map₂ ((blockUnitMerge u v).hom ×ₘ 𝟙 (𝟙 K)) ▷ (((𝟙 X ⊗ₘ n) ⊗ₘ 𝟙 K) ≫ (t ⊗ₘ 𝟙 K)) := by
        rw [tail]
    _ = _ := by
        simp only [slotR]
        bicategory

end Front

section UnitMerge

variable {S X₁ X₂ K K' : B} (f₁ : S ⟶ X₁) (f₂ : X₁ ⟶ X₂) {f' : S ⟶ X₂} (θ : f₁ ≫ f₂ ⟶ f') (w : K ⟶ K')

/-- (R6, B2) The merge of `U_S ⊗ w` with `(f₁ ⊙ f₂) ⊗ U_{K'}` after a 2-cell `θ : f₁ ⊙ f₂ ⟹ f'` in the slot `(−) ⊗ U_{K'}`: merging
the two letters first (`tensorRightComp`), applying `θ` in the slot and merging with `U_S ⊗ w` (`unitBlockMerge f' w`) equals merging
`U_S ⊗ w` with `f₁ ⊗ U_{K'}` (`unitBlockMerge f₁ w`), then with `f₂ ⊗ U_{K'}` (`compTensorRightId w f₁ f₂`), then `θ ⊗ U_w`.

Proof in words: `unitBlockMerge_natural_left θ w` moves `θ` behind the merge: `(U_S ⊗ w) ◁ slotR K' θ ≫ (unitBlockMerge f' w).hom =
(unitBlockMerge (f₁ ≫ f₂) w).hom ≫ ⊗.map₂ (θ ×ₘ 𝟙 w)` (`slotR K' θ = ⊗.map₂ (θ ×ₘ 𝟙 (𝟙 K'))` by definition); `unitBlockMerge_comp_left f₁ f₂ w`
writes `(unitBlockMerge (f₁ ≫ f₂) w).hom = (U_S ⊗ w) ◁ (tensorRightComp f₁ f₂ K').inv ≫ α⁻¹ ≫ (unitBlockMerge f₁ w).hom ▷ (f₂ ⊗ U_{K'}) ≫
(compTensorRightId w f₁ f₂).hom`; the pair `(U_S ⊗ w) ◁ (tensorRightComp f₁ f₂ K').hom ≫ (U_S ⊗ w) ◁ (tensorRightComp f₁ f₂ K').inv`
cancels (`whiskerLeft_hom_inv_assoc`); `bicategory` closes. -/
theorem coevBox_unit_merge_comp :
    (𝟙 ((𝟙 S ⊗ₘ w) ≫ (f₁ ⊗ₘ 𝟙 K') ≫ (f₂ ⊗ₘ 𝟙 K')) ⊗≫
      (𝟙 S ⊗ₘ w) ◁ (tensorRightComp f₁ f₂ K').hom ⊗≫
      (𝟙 S ⊗ₘ w) ◁ slotR K' θ ⊗≫
      (unitBlockMerge f' w).hom ⊗≫ 𝟙 (f' ⊗ₘ w) :
        (𝟙 S ⊗ₘ w) ≫ (f₁ ⊗ₘ 𝟙 K') ≫ (f₂ ⊗ₘ 𝟙 K') ⟶ f' ⊗ₘ w) =
    (𝟙 ((𝟙 S ⊗ₘ w) ≫ (f₁ ⊗ₘ 𝟙 K') ≫ (f₂ ⊗ₘ 𝟙 K')) ⊗≫
      (unitBlockMerge f₁ w).hom ▷ (f₂ ⊗ₘ 𝟙 K') ⊗≫
      (compTensorRightId w f₁ f₂).hom ⊗≫
      (tensorFun B).map₂ (θ ×ₘ 𝟙 w) ⊗≫ 𝟙 (f' ⊗ₘ w) :
        (𝟙 S ⊗ₘ w) ≫ (f₁ ⊗ₘ 𝟙 K') ≫ (f₂ ⊗ₘ 𝟙 K') ⟶ f' ⊗ₘ w) := by
  -- EJ (G1), 2026-11-15: `unitBlockMerge_natural_left θ w` moves `θ` behind the merge (`slotR K' θ = ⊗.map₂ (θ ×ₘ 𝟙 (𝟙 K'))` by
  -- definition), `unitBlockMerge_comp_left f₁ f₂ w` splits the merge at `f₁ ⊙ f₂`, the pair `χ.hom ≫ χ.inv` under `(U_S ⊗ w) ◁ −`
  -- cancels (`whiskerLeft_hom_inv`), `bicategory` regroups.
  have h₁ : (𝟙 S ⊗ₘ w) ◁ slotR K' θ ≫ (unitBlockMerge f' w).hom =
      (unitBlockMerge (f₁ ≫ f₂) w).hom ≫ (tensorFun B).map₂ (θ ×ₘ 𝟙 w) :=
    unitBlockMerge_natural_left θ w
  have h₂ := unitBlockMerge_comp_left f₁ f₂ w
  calc _ = (𝟙 S ⊗ₘ w) ◁ (tensorRightComp f₁ f₂ K').hom ≫
        ((𝟙 S ⊗ₘ w) ◁ slotR K' θ ≫ (unitBlockMerge f' w).hom) := by
        bicategory
    _ = (𝟙 S ⊗ₘ w) ◁ (tensorRightComp f₁ f₂ K').hom ≫
        ((unitBlockMerge (f₁ ≫ f₂) w).hom ≫ (tensorFun B).map₂ (θ ×ₘ 𝟙 w)) := by
        rw [h₁]
    _ = ((𝟙 S ⊗ₘ w) ◁ (tensorRightComp f₁ f₂ K').hom ≫ (𝟙 S ⊗ₘ w) ◁ (tensorRightComp f₁ f₂ K').inv) ≫
        (α_ (𝟙 S ⊗ₘ w) (f₁ ⊗ₘ 𝟙 K') (f₂ ⊗ₘ 𝟙 K')).inv ≫ (unitBlockMerge f₁ w).hom ▷ (f₂ ⊗ₘ 𝟙 K') ≫
          (compTensorRightId w f₁ f₂).hom ≫ (tensorFun B).map₂ (θ ×ₘ 𝟙 w) := by
        rw [h₂]
        bicategory
    _ = _ := by
        rw [whiskerLeft_hom_inv]
        bicategory

end UnitMerge

end Cattrace.MonoidalBicategory
