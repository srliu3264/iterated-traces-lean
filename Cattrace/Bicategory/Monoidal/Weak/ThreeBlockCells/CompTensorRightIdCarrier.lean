import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.CompTensorRightIdComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.CompTensorRightIdNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.WordSplitCell
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.WordSplitAssoc

/-!
# The carrier of a lifted word, right slot: `compTensorRightId` after the collected slot constraints

(G3 hand MF, for G2's `lem_three_block_openings_sort_top_upper_levels`, Part B3a°: the right-slot twin of MS's `CompTensorLeftIdCarrier`, same proofs
with the tensor factors swapped.) A 1-cell `g ⊙ w` lifted into the slot `(−) ⊗ f` is reached
from the split slot word `(g ⊗ f) ⊙ (w₁ ⊗ U) ⊙ ⋯ ⊙ (wₙ ⊗ U)` by the collected constraints of `(−) ⊗ U_{X'}` (`wordSplitIso`) and the
tensorator cell `compTensorRightId f g (w)`: the *carrier* `tensorCarrierRight f g w`. A 2-cell acting inside the lifted word passes the carrier
as its slot lift (`tensorCarrierRight_step`: by `compTensorRightId_natural`), one acting on the prefix `g` passes it whiskered by the split word
(`tensorCarrierRight_step_left`: `compTensorRightId_natural_left` and `whisker_exchange`), the prefix absorbs the first letter of the word
(`tensorCarrierRight_shift`: `compTensorRightId_comp`), and a prefix `p ⊙ q` is read through `tensorIdCompRight` (`tensorCarrierRight₂`, `tensorCarrierRight_to₂`:
`tensorIdCompRight_comp`), with the same three moves one level down (`tensorCarrierRight₂_step`, `tensorCarrierRight₂_step_left`, `tensorCarrierRight₂_shift`)
and the carrier undone at the end (`tensorCarrierRight₂_end`). This is how `innerOpenMirror`'s cells, lifted by `slotLiftMirror` into `(−) ⊗ dP.coev`,
become bc's slot lifts in `coevMoveSMirror`/`boxMoveNMirror` one by one. Binder `[MonoidalBicategoryWeak B]`; every cell genuine, no cast.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor
open Cattrace.Pseudofunctor.StrongTrans (Word)

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

-- The words live at `(tensorRight X').obj Y = Y ⊗ X'` and `(w₁.comp w₂).eval = w₁.eval ≫ w₂.eval`: seams that `rw`/`simp` cross only
-- with Mathlib's remedy (the lesson of `StrongTransNaturalityFlat`).
set_option backward.isDefEq.respectTransparency false

/-- One node of `splitRight`, inverted (SB's `splitRight_comp_hom` inverted; the twin of MS's `splitLeft_comp_inv`): the two halves inverted, then
the tensorator. -/
theorem splitRight_comp_inv (Z : B) {X Y V : B} (w₁ : Word X Y) (w₂ : Word Y V) :
    (splitRight Z (.comp w₁ w₂)).inv =
      wordR Z w₁ ◁ (splitRight Z w₂).inv ≫ (splitRight Z w₁).inv ▷ (w₂.eval ⊗ₘ 𝟙 Z) ≫ (tensorRightComp w₁.eval w₂.eval Z).hom := by
  rw [← cancel_epi (splitRight Z (.comp w₁ w₂)).hom, Iso.hom_inv_id, splitRight_comp_hom]
  simp only [Category.assoc, whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id]


/-- The carrier: from the split slot word `(g ⊗ f) ⊙ (w₁ ⊗ U_{X'}) ⊙ ⋯` to the lifted word `(g ⊙ w) ⊗ f`. Twin of `tensorCarrier`. -/
def tensorCarrierRight {X X' Y Y' Z : B} (f : X ⟶ X') (g : Y ⟶ Y') (w : Word Y' Z) :
    (g ⊗ₘ f) ≫ wordR X' w ⟶ (g ≫ w.eval) ⊗ₘ f :=
  (g ⊗ₘ f) ◁ (splitRight X' w).inv ≫ (compTensorRightId f g w.eval).hom

/-- The carrier at a single letter is the tensorator cell. Twin of `tensorCarrier_of`. -/
theorem tensorCarrierRight_of {X X' Y Y' Z : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Z) :
    tensorCarrierRight f g (.of h) = (compTensorRightId f g h).hom := by
  dsimp only [tensorCarrierRight, splitRight_of, Iso.refl_inv, Word.eval_of]
  erw [whiskerLeft_id, Category.id_comp]

/-- A 2-cell inside the word passes the carrier as its slot lift. Twin of `tensorCarrier_step`. -/
theorem tensorCarrierRight_step {X X' Y Y' Z : B} (f : X ⟶ X') (g : Y ⟶ Y') {w w' : Word Y' Z} (θ : w.eval ⟶ w'.eval) :
    tensorCarrierRight f g w ≫ (tensorFun B).map₂ ((g ◁ θ) ×ₘ 𝟙 f) =
      (g ⊗ₘ f) ◁ ((splitRight X' w).inv ≫ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 X')) ≫
        (splitRight X' w').hom) ≫ tensorCarrierRight f g w' := by
  simp only [tensorCarrierRight, Category.assoc]
  erw [← compTensorRightId_natural]
  simp only [whiskerLeft_comp, Category.assoc, whiskerLeft_hom_inv_assoc]

/-- A 2-cell on the prefix `g` passes the carrier whiskered by the split word. Twin of `tensorCarrier_step_left`. -/
theorem tensorCarrierRight_step_left {X X' Y Y' Z : B} (f : X ⟶ X') {g g' : Y ⟶ Y'} (θ : g ⟶ g') (w : Word Y' Z) :
    tensorCarrierRight f g w ≫ (tensorFun B).map₂ ((θ ▷ w.eval) ×ₘ 𝟙 f) =
      (tensorFun B).map₂ (θ ×ₘ 𝟙 f) ▷ wordR X' w ≫ tensorCarrierRight f g' w := by
  simp only [tensorCarrierRight, Category.assoc]
  erw [← compTensorRightId_natural_left, whisker_exchange_assoc]

/-- The prefix absorbs the first letter of the word: the carrier at `(g, h ⊙ w)` followed by `f ⊗ a⁻¹` is the re-association, the
tensorator cell at `(g, h)` over the split word, and the carrier at `(g ⊙ h, w)`. Twin of `tensorCarrier_shift`. -/
theorem tensorCarrierRight_shift {X X' Y Y' Y'' Z : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') (w : Word Y'' Z) :
    tensorCarrierRight f g (.comp (.of h) w) ≫ (tensorFun B).map₂ ((α_ g h w.eval).inv ×ₘ 𝟙 f) =
      (α_ (g ⊗ₘ f) (h ⊗ₘ 𝟙 X') (wordR X' w)).inv ≫
        (compTensorRightId f g h).hom ▷ wordR X' w ≫ tensorCarrierRight f (g ≫ h) w := by
  rw [tensorCarrierRight, tensorCarrierRight]
  dsimp only [Word.eval_comp, Word.eval_of]
  rw [compTensorRightId_comp, splitRight_comp_inv]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, Category.assoc, splitRight_of, Iso.refl_inv, id_whiskerRight, Category.id_comp, whiskerLeft_comp, wordR_of,
    Word.eval_of, whiskerLeft_hom_inv_assoc]
  rw [← PrelaxFunctor.map₂_comp]
  have e : ((α_ g h w.eval).hom ×ₘ 𝟙 f) ≫ ((α_ g h w.eval).inv ×ₘ 𝟙 f) = 𝟙 _ := Prod.ext (by simp) (by simp)
  rw [e, PrelaxFunctor.map₂_id, Category.comp_id, associator_inv_naturality_right_assoc, whisker_exchange_assoc]

/-- The carrier with the prefix `p ⊙ q` read through `tensorIdCompRight`: from `(p ⊗ U_X) ⊙ (q ⊗ f) ⊙ (split word)` to `(p ⊙ q ⊙ w) ⊗ f`. Twin of
`tensorCarrier₂`. -/
def tensorCarrierRight₂ {X X' Y Y' Y'' Z : B} (f : X ⟶ X') (p : Y ⟶ Y') (q : Y' ⟶ Y'') (w : Word Y'' Z) :
    (p ⊗ₘ 𝟙 X) ≫ (q ⊗ₘ f) ≫ wordR X' w ⟶ (p ≫ q ≫ w.eval) ⊗ₘ f :=
  (p ⊗ₘ 𝟙 X) ◁ tensorCarrierRight f q w ≫ (tensorIdCompRight f p (q ≫ w.eval)).hom

/-- The carrier at the prefix `p ⊙ q` followed by `f ⊗ a` is `tensorIdCompRight⁻¹` over the split word, the associator and the
two-level carrier. Twin of `tensorCarrier_to₂`. -/
theorem tensorCarrierRight_to₂ {X X' Y Y' Y'' Z : B} (f : X ⟶ X') (p : Y ⟶ Y') (q : Y' ⟶ Y'') (w : Word Y'' Z) :
    tensorCarrierRight f (p ≫ q) w ≫ (tensorFun B).map₂ ((α_ p q w.eval).hom ×ₘ 𝟙 f) =
      (tensorIdCompRight f p q).inv ▷ wordR X' w ≫ (α_ _ _ _).hom ≫ tensorCarrierRight₂ f p q w := by
  rw [tensorCarrierRight₂, tensorCarrierRight, tensorCarrierRight, tensorIdCompRight_comp]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, Category.assoc, whiskerLeft_comp, whiskerLeft_hom_inv_assoc]
  rw [associator_inv_naturality_right_assoc, Iso.hom_inv_id_assoc, whisker_exchange_assoc, inv_hom_whiskerRight_assoc]

/-- A 2-cell inside the word passes the two-level carrier as its slot lift. Twin of `tensorCarrier₂_step`. -/
theorem tensorCarrierRight₂_step {X X' Y Y' Y'' Z : B} (f : X ⟶ X') (p : Y ⟶ Y') (q : Y' ⟶ Y'') {w w' : Word Y'' Z}
    (θ : w.eval ⟶ w'.eval) :
    tensorCarrierRight₂ f p q w ≫ (tensorFun B).map₂ ((p ◁ (q ◁ θ)) ×ₘ 𝟙 f) =
      (p ⊗ₘ 𝟙 X) ◁ ((q ⊗ₘ f) ◁ ((splitRight X' w).inv ≫ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 X')) ≫
        (splitRight X' w').hom)) ≫ tensorCarrierRight₂ f p q w' := by
  simp only [tensorCarrierRight₂, Category.assoc]
  erw [← tensorIdCompRight_natural, ← whiskerLeft_comp_assoc, tensorCarrierRight_step]
  simp only [whiskerLeft_comp, Category.assoc]

/-- A 2-cell on `q` passes the two-level carrier whiskered by the split word. Twin of `tensorCarrier₂_step_left`. -/
theorem tensorCarrierRight₂_step_left {X X' Y Y' Y'' Z : B} (f : X ⟶ X') (p : Y ⟶ Y') {q q' : Y' ⟶ Y''} (θ : q ⟶ q')
    (w : Word Y'' Z) :
    tensorCarrierRight₂ f p q w ≫ (tensorFun B).map₂ ((p ◁ (θ ▷ w.eval)) ×ₘ 𝟙 f) =
      (p ⊗ₘ 𝟙 X) ◁ ((tensorFun B).map₂ (θ ×ₘ 𝟙 f) ▷ wordR X' w) ≫ tensorCarrierRight₂ f p q' w := by
  simp only [tensorCarrierRight₂, Category.assoc]
  erw [← tensorIdCompRight_natural, ← whiskerLeft_comp_assoc, tensorCarrierRight_step_left]
  simp only [whiskerLeft_comp, Category.assoc]

/-- `q` absorbs the first letter of the word, one level down. Twin of `tensorCarrier₂_shift`. -/
theorem tensorCarrierRight₂_shift {X X' Y Y' Y'' Y''' Z : B} (f : X ⟶ X') (p : Y ⟶ Y') (q : Y' ⟶ Y'') (h : Y'' ⟶ Y''')
    (w : Word Y''' Z) :
    tensorCarrierRight₂ f p q (.comp (.of h) w) ≫ (tensorFun B).map₂ ((p ◁ (α_ q h w.eval).inv) ×ₘ 𝟙 f) =
      (p ⊗ₘ 𝟙 X) ◁ ((α_ (q ⊗ₘ f) (h ⊗ₘ 𝟙 X') (wordR X' w)).inv ≫
        (compTensorRightId f q h).hom ▷ wordR X' w) ≫ tensorCarrierRight₂ f p (q ≫ h) w := by
  simp only [tensorCarrierRight₂, Category.assoc]
  erw [← tensorIdCompRight_natural, ← whiskerLeft_comp_assoc, tensorCarrierRight_shift]
  simp only [whiskerLeft_comp, Category.assoc]

/-- The two-level carrier undone: its two tensorator cells inverted leave the split of the word under the two prefixes. Twin of
`tensorCarrier₂_end`. -/
theorem tensorCarrierRight₂_end {X X' Y Y' Y'' Z : B} (f : X ⟶ X') (p : Y ⟶ Y') (q : Y' ⟶ Y'') (w : Word Y'' Z) :
    tensorCarrierRight₂ f p q w ≫ (tensorIdCompRight f p (q ≫ w.eval)).inv ≫ (p ⊗ₘ 𝟙 X) ◁ (compTensorRightId f q w.eval).inv =
      (p ⊗ₘ 𝟙 X) ◁ ((q ⊗ₘ f) ◁ (splitRight X' w).inv) := by
  simp only [tensorCarrierRight₂, tensorCarrierRight, Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_comp, whiskerLeft_hom_inv,
    Category.comp_id]

end Cattrace.MonoidalBicategory
