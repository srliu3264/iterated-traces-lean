import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.CompTensorLeftIdComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.CompTensorLeftIdNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.WordSplitCell
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SplitGenericCellsFlatMirror

/-!
# The carrier of a lifted word: `compTensorLeftId` after the collected slot constraints

(G3 hand MS; brick for `lem_three_block_openings_sort_top_levels`, Part B3a.) A 1-cell `g ⊙ w` lifted into the slot `f ⊗ (−)` is reached
from the split slot word `(f ⊗ g) ⊙ (U ⊗ w₁) ⊙ ⋯ ⊙ (U ⊗ wₙ)` by the collected constraints of `U_{X'} ⊗ (−)` (`wordSplitIso`) and the
tensorator cell `compTensorLeftId f g (w)`: the *carrier* `tensorCarrier f g w`. A 2-cell acting inside the lifted word passes the carrier
as its slot lift (`tensorCarrier_step`: by `compTensorLeftId_natural`), one acting on the prefix `g` passes it whiskered by the split word
(`tensorCarrier_step_left`: `compTensorLeftId_natural_left` and `whisker_exchange`), the prefix absorbs the first letter of the word
(`tensorCarrier_shift`: `compTensorLeftId_comp`), and a prefix `p ⊙ q` is read through `tensorIdCompLeft` (`tensorCarrier₂`, `tensorCarrier_to₂`:
`tensorIdCompLeft_comp`), with the same three moves one level down (`tensorCarrier₂_step`, `tensorCarrier₂_step_left`, `tensorCarrier₂_shift`)
and the carrier undone at the end (`tensorCarrier₂_end`). This is how `innerOpen`'s cells, lifted by `slotLift` into `dP.coev ⊗ (−)`, become
bc's slot lifts in `coevMoveS`/`boxMoveN` one by one. Binder `[MonoidalBicategoryWeak B]`; every cell genuine, no cast.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor
open Cattrace.Pseudofunctor.StrongTrans (Word)

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

-- The words live at `(tensorLeft X').obj Y = X' ⊗ Y` and `(w₁.comp w₂).eval = w₁.eval ≫ w₂.eval`: seams that `rw`/`simp` cross only
-- with Mathlib's remedy (the lesson of `StrongTransNaturalityFlat`).
set_option backward.isDefEq.respectTransparency false

/-- One node of `splitLeft`, inverted (the mirror of MF's `splitLeft_comp_hom`): the two halves inverted, then the tensorator. -/
theorem splitLeft_comp_inv (Z : B) {X Y V : B} (w₁ : Word X Y) (w₂ : Word Y V) :
    (splitLeft Z (.comp w₁ w₂)).inv =
      wordL Z w₁ ◁ (splitLeft Z w₂).inv ≫ (splitLeft Z w₁).inv ▷ (𝟙 Z ⊗ₘ w₂.eval) ≫ (tensorLeftComp Z w₁.eval w₂.eval).hom := by
  rw [← cancel_epi (splitLeft Z (.comp w₁ w₂)).hom, Iso.hom_inv_id, splitLeft_comp_hom]
  simp only [Category.assoc, whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id]


/-- The carrier: from the split slot word `(f ⊗ g) ⊙ (U_{X'} ⊗ w₁) ⊙ ⋯` to the lifted word `f ⊗ (g ⊙ w)`. -/
def tensorCarrier {X X' Y Y' Z : B} (f : X ⟶ X') (g : Y ⟶ Y') (w : Word Y' Z) :
    (f ⊗ₘ g) ≫ wordL X' w ⟶ f ⊗ₘ (g ≫ w.eval) :=
  (f ⊗ₘ g) ◁ (splitLeft X' w).inv ≫ (compTensorLeftId f g w.eval).hom

/-- The carrier at a single letter is the tensorator cell. -/
theorem tensorCarrier_of {X X' Y Y' Z : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Z) :
    tensorCarrier f g (.of h) = (compTensorLeftId f g h).hom := by
  dsimp only [tensorCarrier, splitLeft_of, Iso.refl_inv, Word.eval_of]
  erw [whiskerLeft_id, Category.id_comp]

/-- A 2-cell inside the word passes the carrier as its slot lift. -/
theorem tensorCarrier_step {X X' Y Y' Z : B} (f : X ⟶ X') (g : Y ⟶ Y') {w w' : Word Y' Z} (θ : w.eval ⟶ w'.eval) :
    tensorCarrier f g w ≫ (tensorFun B).map₂ (𝟙 f ×ₘ (g ◁ θ)) =
      (f ⊗ₘ g) ◁ ((splitLeft X' w).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ θ) ≫
        (splitLeft X' w').hom) ≫ tensorCarrier f g w' := by
  simp only [tensorCarrier, Category.assoc]
  erw [← compTensorLeftId_natural]
  simp only [whiskerLeft_comp, Category.assoc, whiskerLeft_hom_inv_assoc]

/-- A 2-cell on the prefix `g` passes the carrier whiskered by the split word. -/
theorem tensorCarrier_step_left {X X' Y Y' Z : B} (f : X ⟶ X') {g g' : Y ⟶ Y'} (θ : g ⟶ g') (w : Word Y' Z) :
    tensorCarrier f g w ≫ (tensorFun B).map₂ (𝟙 f ×ₘ (θ ▷ w.eval)) =
      (tensorFun B).map₂ (𝟙 f ×ₘ θ) ▷ wordL X' w ≫ tensorCarrier f g' w := by
  simp only [tensorCarrier, Category.assoc]
  erw [← compTensorLeftId_natural_left, whisker_exchange_assoc]

/-- The prefix absorbs the first letter of the word: the carrier at `(g, h ⊙ w)` followed by `f ⊗ a⁻¹` is the re-association, the
tensorator cell at `(g, h)` over the split word, and the carrier at `(g ⊙ h, w)`. -/
theorem tensorCarrier_shift {X X' Y Y' Y'' Z : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') (w : Word Y'' Z) :
    tensorCarrier f g (.comp (.of h) w) ≫ (tensorFun B).map₂ (𝟙 f ×ₘ (α_ g h w.eval).inv) =
      (α_ (f ⊗ₘ g) (𝟙 X' ⊗ₘ h) (wordL X' w)).inv ≫
        (compTensorLeftId f g h).hom ▷ wordL X' w ≫ tensorCarrier f (g ≫ h) w := by
  rw [tensorCarrier, tensorCarrier]
  dsimp only [Word.eval_comp, Word.eval_of]
  rw [compTensorLeftId_comp, splitLeft_comp_inv]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, Category.assoc, splitLeft_of, Iso.refl_inv, id_whiskerRight, Category.id_comp, whiskerLeft_comp, wordL_of,
    Word.eval_of, whiskerLeft_hom_inv_assoc]
  rw [← PrelaxFunctor.map₂_comp]
  have e : (𝟙 f ×ₘ (α_ g h w.eval).hom) ≫ (𝟙 f ×ₘ (α_ g h w.eval).inv) = 𝟙 _ := Prod.ext (by simp) (by simp)
  rw [e, PrelaxFunctor.map₂_id, Category.comp_id, associator_inv_naturality_right_assoc, whisker_exchange_assoc]

/-- The carrier with the prefix `p ⊙ q` read through `tensorIdCompLeft`: from `(U_X ⊗ p) ⊙ (f ⊗ q) ⊙ (split word)` to `f ⊗ (p ⊙ q ⊙ w)`. -/
def tensorCarrier₂ {X X' Y Y' Y'' Z : B} (f : X ⟶ X') (p : Y ⟶ Y') (q : Y' ⟶ Y'') (w : Word Y'' Z) :
    (𝟙 X ⊗ₘ p) ≫ (f ⊗ₘ q) ≫ wordL X' w ⟶ f ⊗ₘ (p ≫ q ≫ w.eval) :=
  (𝟙 X ⊗ₘ p) ◁ tensorCarrier f q w ≫ (tensorIdCompLeft f p (q ≫ w.eval)).hom

/-- The carrier at the prefix `p ⊙ q` followed by `f ⊗ a` is `tensorIdCompLeft⁻¹` over the split word, the associator and the
two-level carrier. -/
theorem tensorCarrier_to₂ {X X' Y Y' Y'' Z : B} (f : X ⟶ X') (p : Y ⟶ Y') (q : Y' ⟶ Y'') (w : Word Y'' Z) :
    tensorCarrier f (p ≫ q) w ≫ (tensorFun B).map₂ (𝟙 f ×ₘ (α_ p q w.eval).hom) =
      (tensorIdCompLeft f p q).inv ▷ wordL X' w ≫ (α_ _ _ _).hom ≫ tensorCarrier₂ f p q w := by
  rw [tensorCarrier₂, tensorCarrier, tensorCarrier, tensorIdCompLeft_comp]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, Category.assoc, whiskerLeft_comp, whiskerLeft_hom_inv_assoc]
  rw [associator_inv_naturality_right_assoc, Iso.hom_inv_id_assoc, whisker_exchange_assoc, inv_hom_whiskerRight_assoc]

/-- A 2-cell inside the word passes the two-level carrier as its slot lift. -/
theorem tensorCarrier₂_step {X X' Y Y' Y'' Z : B} (f : X ⟶ X') (p : Y ⟶ Y') (q : Y' ⟶ Y'') {w w' : Word Y'' Z}
    (θ : w.eval ⟶ w'.eval) :
    tensorCarrier₂ f p q w ≫ (tensorFun B).map₂ (𝟙 f ×ₘ (p ◁ (q ◁ θ))) =
      (𝟙 X ⊗ₘ p) ◁ ((f ⊗ₘ q) ◁ ((splitLeft X' w).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ θ) ≫
        (splitLeft X' w').hom)) ≫ tensorCarrier₂ f p q w' := by
  simp only [tensorCarrier₂, Category.assoc]
  erw [← tensorIdCompLeft_natural, ← whiskerLeft_comp_assoc, tensorCarrier_step]
  simp only [whiskerLeft_comp, Category.assoc]

/-- A 2-cell on `q` passes the two-level carrier whiskered by the split word. -/
theorem tensorCarrier₂_step_left {X X' Y Y' Y'' Z : B} (f : X ⟶ X') (p : Y ⟶ Y') {q q' : Y' ⟶ Y''} (θ : q ⟶ q')
    (w : Word Y'' Z) :
    tensorCarrier₂ f p q w ≫ (tensorFun B).map₂ (𝟙 f ×ₘ (p ◁ (θ ▷ w.eval))) =
      (𝟙 X ⊗ₘ p) ◁ ((tensorFun B).map₂ (𝟙 f ×ₘ θ) ▷ wordL X' w) ≫ tensorCarrier₂ f p q' w := by
  simp only [tensorCarrier₂, Category.assoc]
  erw [← tensorIdCompLeft_natural, ← whiskerLeft_comp_assoc, tensorCarrier_step_left]
  simp only [whiskerLeft_comp, Category.assoc]

/-- `q` absorbs the first letter of the word, one level down. -/
theorem tensorCarrier₂_shift {X X' Y Y' Y'' Y''' Z : B} (f : X ⟶ X') (p : Y ⟶ Y') (q : Y' ⟶ Y'') (h : Y'' ⟶ Y''')
    (w : Word Y''' Z) :
    tensorCarrier₂ f p q (.comp (.of h) w) ≫ (tensorFun B).map₂ (𝟙 f ×ₘ (p ◁ (α_ q h w.eval).inv)) =
      (𝟙 X ⊗ₘ p) ◁ ((α_ (f ⊗ₘ q) (𝟙 X' ⊗ₘ h) (wordL X' w)).inv ≫
        (compTensorLeftId f q h).hom ▷ wordL X' w) ≫ tensorCarrier₂ f p (q ≫ h) w := by
  simp only [tensorCarrier₂, Category.assoc]
  erw [← tensorIdCompLeft_natural, ← whiskerLeft_comp_assoc, tensorCarrier_shift]
  simp only [whiskerLeft_comp, Category.assoc]

/-- The two-level carrier undone: its two tensorator cells inverted leave the split of the word under the two prefixes. -/
theorem tensorCarrier₂_end {X X' Y Y' Y'' Z : B} (f : X ⟶ X') (p : Y ⟶ Y') (q : Y' ⟶ Y'') (w : Word Y'' Z) :
    tensorCarrier₂ f p q w ≫ (tensorIdCompLeft f p (q ≫ w.eval)).inv ≫ (𝟙 X ⊗ₘ p) ◁ (compTensorLeftId f q w.eval).inv =
      (𝟙 X ⊗ₘ p) ◁ ((f ⊗ₘ q) ◁ (splitLeft X' w).inv) := by
  simp only [tensorCarrier₂, tensorCarrier, Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_comp, whiskerLeft_hom_inv,
    Category.comp_id]

end Cattrace.MonoidalBicategory
