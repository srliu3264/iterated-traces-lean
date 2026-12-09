import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBottomCutFront
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotLift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPextMirror

/-!
# `bottom_eq_cut_qhalf`, part D (the tail): the tail letters absorbed into the slot, unfolded, and joined past the block

DAG node `lem_three_block_openings_sort_bot_levels_bottom_cut` (G2 hand hb; the docstring's steps (4)–(5), BOXES_WORDS §4). Generic lemmas on
the tensorator cells of `MonoidalBicategoryWeak`:
* `tensorIdCompRight_comp_absorb`, `compTensorRightId_comp_absorb`: su's `*_comp` read as "absorb the last letter, then split the first" = "split the
  first, then merge at the strand";
* `slotTailUnfoldPrefix`: a tail letter `t` absorbed into the slot `(p₁ ⊙ p₂ ⊙ k) ⊗ f`, a cell `Θ` of the slot content, and the unfolding of the two
  prefix letters, equal the unfolding first and the cell at the strand `(−) ⊗ 1_Y`;
* `slotTailUnfoldCore`: the cell `x ◁ η ; j ▷ r` of the slot content at the strand, read letterwise (`tensorRight_map₂_*`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section Absorb

/-- `tensorIdCompRight_comp` solved: absorbing `k` into the slot `(g ⊙ h) ⊗ f`, re-associating and splitting `g` off equals splitting `g` off
first and absorbing `k` into `h ⊗ f`. -/
theorem tensorIdCompRight_comp_absorb {X X' Y Y' Y'' Y''' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') (k : Y'' ⟶ Y''') :
    (compTensorRightId f (g ≫ h) k).hom ≫ (tensorFun B).map₂ ((α_ g h k).hom ×ₘ 𝟙 f) ≫ (tensorIdCompRight f g (h ≫ k)).inv =
      (tensorIdCompRight f g h).inv ▷ (k ⊗ₘ 𝟙 X') ≫ (α_ (g ⊗ₘ 𝟙 X) (h ⊗ₘ f) (k ⊗ₘ 𝟙 X')).hom ≫
        (g ⊗ₘ 𝟙 X) ◁ (compTensorRightId f h k).hom := by
  rw [tensorIdCompRight_comp]
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
    Category.assoc]
  rw [← Category.assoc ((tensorFun B).map₂ _) ((tensorFun B).map₂ _), map₂_hom_inv_fst, Category.id_comp, Iso.hom_inv_id_assoc]

/-- `compTensorRightId_comp` solved: absorbing `k` into the slot `(g ⊙ h) ⊗ f`, re-associating and splitting `g` off equals splitting `g` off
first and merging `h` with `k` at the strand. -/
theorem compTensorRightId_comp_absorb {X X' Y Y' Y'' Y''' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') (k : Y'' ⟶ Y''') :
    (compTensorRightId f (g ≫ h) k).hom ≫ (tensorFun B).map₂ ((α_ g h k).hom ×ₘ 𝟙 f) ≫ (compTensorRightId f g (h ≫ k)).inv =
      (compTensorRightId f g h).inv ▷ (k ⊗ₘ 𝟙 X') ≫ (α_ (g ⊗ₘ f) (h ⊗ₘ 𝟙 X') (k ⊗ₘ 𝟙 X')).hom ≫
        (g ⊗ₘ f) ◁ (tensorRightComp h k X').hom := by
  rw [compTensorRightId_comp]
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
    Category.assoc]
  rw [← Category.assoc ((tensorFun B).map₂ _) ((tensorFun B).map₂ _), map₂_hom_inv_fst, Category.id_comp, Iso.hom_inv_id_assoc]

end Absorb

section Core

variable {A A₁ A₂ A₃ A₁' A₂' Y : B} (x : A ⟶ A₁) (a : A₁ ⟶ A₂) (t : A₂ ⟶ A₃) {q : A₁ ⟶ A₁'} {r₁ : A₁' ⟶ A₂'} {r₂ : A₂' ⟶ A₃}
  (η : a ≫ t ⟶ q ≫ r₁ ≫ r₂) {x' : A ⟶ A₁'} (j : x ≫ q ⟶ x') (Y : B)

/-- The cell `x ◁ η ; j ▷ (r₁ ⊙ r₂)` of the merged slot content `(x ⊙ a) ⊙ t`, read on the factors at the strand `(−) ⊗ 1_Y`: split `x` off, the
lift of `η` on `a ⊙ t`, the join `j` of `x` with `q`. -/
theorem slotTailUnfoldCore :
    (tensorRightComp (x ≫ a) t Y).hom ≫
      (tensorFun B).map₂ (((α_ x a t).hom ≫ x ◁ η ≫ (α_ x q (r₁ ≫ r₂)).inv ≫ j ▷ (r₁ ≫ r₂)) ×ₘ 𝟙 (𝟙 Y)) ≫
      (tensorRightComp x' (r₁ ≫ r₂) Y).inv =
    (tensorRightComp x a Y).inv ▷ (t ⊗ₘ 𝟙 Y) ≫ (α_ (x ⊗ₘ 𝟙 Y) (a ⊗ₘ 𝟙 Y) (t ⊗ₘ 𝟙 Y)).hom ≫
      (x ⊗ₘ 𝟙 Y) ◁ ((tensorRightComp a t Y).hom ≫ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 Y)) ≫ (tensorRightComp q (r₁ ≫ r₂) Y).inv) ≫
      (α_ (x ⊗ₘ 𝟙 Y) (q ⊗ₘ 𝟙 Y) ((r₁ ≫ r₂) ⊗ₘ 𝟙 Y)).inv ≫
      ((tensorRightComp x q Y).hom ≫ (tensorFun B).map₂ (j ×ₘ 𝟙 (𝟙 Y))) ▷ ((r₁ ≫ r₂) ⊗ₘ 𝟙 Y) := by
  rw [map₂_comp_fst, map₂_comp_fst, map₂_comp_fst, tensorRight_map₂_associator, tensorRight_map₂_associator_inv,
    tensorRight_map₂_whiskerLeft_weak, tensorRight_map₂_whiskerRight_weak]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id, whiskerLeft_comp, comp_whiskerRight]

end Core

section Prefix

variable {I₂ A A₂ A₃ Y Y' : B} (f : unitObj B ⟶ Y) (p₁ : unitObj B ⟶ I₂) (p₂ : I₂ ⟶ A) (k : A ⟶ A₂) (t : A₂ ⟶ A₃) {k' : A ⟶ A₃}
  (Θ : k ≫ t ⟶ k') (g : Y ⟶ Y')

set_option maxHeartbeats 800000 in
/-- The tail letter `t` absorbed into the slot `(p₁ ⊙ p₂ ⊙ k) ⊗ f` (`compTensorRightId`), a cell `Θ : k ⊙ t ⟶ k'` of the slot content under the
two prefix letters, and the unfolding of the prefix (`tensorIdCompRight⁻¹`, `compTensorRightId⁻¹`), equal the unfolding first and then, at the
strand `(−) ⊗ 1_Y`, the merge of `k` with `t` and the cell `Θ`. -/
theorem slotTailUnfoldPrefix :
    𝟙 (lunitInv (unitObj B) ≫ ((p₁ ≫ p₂ ≫ k) ⊗ₘ f) ≫ (t ⊗ₘ 𝟙 Y) ≫ (𝟙 A₃ ⊗ₘ g)) ⊗≫
      lunitInv (unitObj B) ◁ ((compTensorRightId f (p₁ ≫ p₂ ≫ k) t).hom ▷ (𝟙 A₃ ⊗ₘ g)) ⊗≫
      lunitInv (unitObj B) ◁ ((tensorFun B).map₂ (((α_ p₁ (p₂ ≫ k) t).hom ≫ p₁ ◁ ((α_ p₂ k t).hom ≫ p₂ ◁ Θ)) ×ₘ 𝟙 f) ▷ (𝟙 A₃ ⊗ₘ g)) ⊗≫
      lunitInv (unitObj B) ◁ ((tensorIdCompRight f p₁ (p₂ ≫ k')).inv ▷ (𝟙 A₃ ⊗ₘ g)) ⊗≫
      lunitInv (unitObj B) ◁ ((p₁ ⊗ₘ 𝟙 (unitObj B)) ◁ ((compTensorRightId f p₂ k').inv ▷ (𝟙 A₃ ⊗ₘ g))) ⊗≫
      𝟙 (lunitInv (unitObj B) ≫ (p₁ ⊗ₘ 𝟙 (unitObj B)) ≫ (p₂ ⊗ₘ f) ≫ (k' ⊗ₘ 𝟙 Y) ≫ (𝟙 A₃ ⊗ₘ g)) =
    𝟙 (lunitInv (unitObj B) ≫ ((p₁ ≫ p₂ ≫ k) ⊗ₘ f) ≫ (t ⊗ₘ 𝟙 Y) ≫ (𝟙 A₃ ⊗ₘ g)) ⊗≫
      lunitInv (unitObj B) ◁ ((tensorIdCompRight f p₁ (p₂ ≫ k)).inv ▷ ((t ⊗ₘ 𝟙 Y) ≫ (𝟙 A₃ ⊗ₘ g))) ⊗≫
      lunitInv (unitObj B) ◁ ((p₁ ⊗ₘ 𝟙 (unitObj B)) ◁ ((compTensorRightId f p₂ k).inv ▷ ((t ⊗ₘ 𝟙 Y) ≫ (𝟙 A₃ ⊗ₘ g)))) ⊗≫
      lunitInv (unitObj B) ◁ ((p₁ ⊗ₘ 𝟙 (unitObj B)) ◁ ((p₂ ⊗ₘ f) ◁ (((tensorRightComp k t Y).hom ≫ (tensorFun B).map₂ (Θ ×ₘ 𝟙 (𝟙 Y))) ▷ (𝟙 A₃ ⊗ₘ g)))) ⊗≫
      𝟙 (lunitInv (unitObj B) ≫ (p₁ ⊗ₘ 𝟙 (unitObj B)) ≫ (p₂ ⊗ₘ f) ≫ (k' ⊗ₘ 𝟙 Y) ≫ (𝟙 A₃ ⊗ₘ g)) := by
  calc _ = 𝟙 (lunitInv (unitObj B) ≫ ((p₁ ≫ p₂ ≫ k) ⊗ₘ f) ≫ (t ⊗ₘ 𝟙 Y) ≫ (𝟙 A₃ ⊗ₘ g)) ⊗≫
      lunitInv (unitObj B) ◁ (((compTensorRightId f (p₁ ≫ p₂ ≫ k) t).hom ≫ (tensorFun B).map₂ ((α_ p₁ (p₂ ≫ k) t).hom ×ₘ 𝟙 f) ≫ ((tensorFun B).map₂ ((p₁ ◁ ((α_ p₂ k t).hom ≫ p₂ ◁ Θ)) ×ₘ 𝟙 f) ≫ (tensorIdCompRight f p₁ (p₂ ≫ k')).inv)) ▷ (𝟙 A₃ ⊗ₘ g)) ⊗≫
      lunitInv (unitObj B) ◁ ((p₁ ⊗ₘ 𝟙 (unitObj B)) ◁ ((compTensorRightId f p₂ k').inv ▷ (𝟙 A₃ ⊗ₘ g))) ⊗≫
      𝟙 (lunitInv (unitObj B) ≫ (p₁ ⊗ₘ 𝟙 (unitObj B)) ≫ (p₂ ⊗ₘ f) ≫ (k' ⊗ₘ 𝟙 Y) ≫ (𝟙 A₃ ⊗ₘ g)) := by
        rw [map₂_comp_fst]; bicategory
    _ = 𝟙 (lunitInv (unitObj B) ≫ ((p₁ ≫ p₂ ≫ k) ⊗ₘ f) ≫ (t ⊗ₘ 𝟙 Y) ≫ (𝟙 A₃ ⊗ₘ g)) ⊗≫
      lunitInv (unitObj B) ◁ (((compTensorRightId f (p₁ ≫ p₂ ≫ k) t).hom ≫ (tensorFun B).map₂ ((α_ p₁ (p₂ ≫ k) t).hom ×ₘ 𝟙 f) ≫ (tensorIdCompRight f p₁ ((p₂ ≫ k) ≫ t)).inv) ▷ (𝟙 A₃ ⊗ₘ g)) ⊗≫
      lunitInv (unitObj B) ◁ ((p₁ ⊗ₘ 𝟙 (unitObj B)) ◁ (((tensorFun B).map₂ (((α_ p₂ k t).hom ≫ p₂ ◁ Θ) ×ₘ 𝟙 f) ≫ (compTensorRightId f p₂ k').inv) ▷ (𝟙 A₃ ⊗ₘ g))) ⊗≫
      𝟙 (lunitInv (unitObj B) ≫ (p₁ ⊗ₘ 𝟙 (unitObj B)) ≫ (p₂ ⊗ₘ f) ≫ (k' ⊗ₘ 𝟙 Y) ≫ (𝟙 A₃ ⊗ₘ g)) := by
        rw [tensorIdCompRight_inv_natural]; bicategory
    _ = 𝟙 (lunitInv (unitObj B) ≫ ((p₁ ≫ p₂ ≫ k) ⊗ₘ f) ≫ (t ⊗ₘ 𝟙 Y) ≫ (𝟙 A₃ ⊗ₘ g)) ⊗≫
      lunitInv (unitObj B) ◁ ((tensorIdCompRight f p₁ (p₂ ≫ k)).inv ▷ ((t ⊗ₘ 𝟙 Y) ≫ (𝟙 A₃ ⊗ₘ g))) ⊗≫
      lunitInv (unitObj B) ◁ ((p₁ ⊗ₘ 𝟙 (unitObj B)) ◁ (((compTensorRightId f (p₂ ≫ k) t).hom ≫ (tensorFun B).map₂ ((α_ p₂ k t).hom ×ₘ 𝟙 f) ≫ ((tensorFun B).map₂ ((p₂ ◁ Θ) ×ₘ 𝟙 f) ≫ (compTensorRightId f p₂ k').inv)) ▷ (𝟙 A₃ ⊗ₘ g))) ⊗≫
      𝟙 (lunitInv (unitObj B) ≫ (p₁ ⊗ₘ 𝟙 (unitObj B)) ≫ (p₂ ⊗ₘ f) ≫ (k' ⊗ₘ 𝟙 Y) ≫ (𝟙 A₃ ⊗ₘ g)) := by
        rw [tensorIdCompRight_comp_absorb, map₂_comp_fst]; bicategory
    _ = 𝟙 (lunitInv (unitObj B) ≫ ((p₁ ≫ p₂ ≫ k) ⊗ₘ f) ≫ (t ⊗ₘ 𝟙 Y) ≫ (𝟙 A₃ ⊗ₘ g)) ⊗≫
      lunitInv (unitObj B) ◁ ((tensorIdCompRight f p₁ (p₂ ≫ k)).inv ▷ ((t ⊗ₘ 𝟙 Y) ≫ (𝟙 A₃ ⊗ₘ g))) ⊗≫
      lunitInv (unitObj B) ◁ ((p₁ ⊗ₘ 𝟙 (unitObj B)) ◁ (((compTensorRightId f (p₂ ≫ k) t).hom ≫ (tensorFun B).map₂ ((α_ p₂ k t).hom ×ₘ 𝟙 f) ≫ (compTensorRightId f p₂ (k ≫ t)).inv) ▷ (𝟙 A₃ ⊗ₘ g))) ⊗≫
      lunitInv (unitObj B) ◁ ((p₁ ⊗ₘ 𝟙 (unitObj B)) ◁ ((p₂ ⊗ₘ f) ◁ ((tensorFun B).map₂ (Θ ×ₘ 𝟙 (𝟙 Y)) ▷ (𝟙 A₃ ⊗ₘ g)))) ⊗≫
      𝟙 (lunitInv (unitObj B) ≫ (p₁ ⊗ₘ 𝟙 (unitObj B)) ≫ (p₂ ⊗ₘ f) ≫ (k' ⊗ₘ 𝟙 Y) ≫ (𝟙 A₃ ⊗ₘ g)) := by
        rw [compTensorRightId_inv_natural]; bicategory
    _ = _ := by
        rw [compTensorRightId_comp_absorb]; bicategory

end Prefix

end Cattrace.MonoidalBicategory
