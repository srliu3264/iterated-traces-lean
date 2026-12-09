import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.CompTensorLeftIdCarrier
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.WordSplitAssoc

/-!
# A 2-cell read on the split slot word: `splitLeft⁻¹ ; ⊗.map₂ (𝟙, θ) ; splitLeft` at `U_Z ⊗ (−)`

(G3 hand MS; brick for `lem_three_block_openings_sort_top_levels`, Part B3a.) The carrier calculus (`CompTensorLeftIdCarrier`) leaves every
cell of a lifted word in the form `(splitLeft Z w)⁻¹ ≫ ⊗.map₂ (𝟙, θ) ≫ (splitLeft Z w').hom` — the cell `θ : w ⟶ w'` read on the split words.
Here that form is computed: a cell under `pre ◁ −` is the same form under `wordL Z pre ◁ −` (`splitLeft_cell_whiskerLeft`), a cell `− ▷ post`
is it whiskered by `wordL Z post` (`splitLeft_cell_whiskerRight`), an associator is the associator of the split letters
(`splitLeft_cell_assoc`, `_inv`), and at two or three letters `splitLeft` is the tensorator `tensorLeftComp`/`tensorLeftComp₃`
(`splitLeft_two_inv/_hom`, `splitLeft_three_inv/_hom`): so a cell `a ⊙ b ⟶ a' ⊙ b'` reads as bc's slot lift `tensorLeftComp Z a b ≫ ⊗.map₂ (𝟙, θ)
≫ (tensorLeftComp Z a' b')⁻¹` (`ThreeBlockCanonical.LowerLevels`). All from `WordSplitCell` (MS), `WordSplitAssoc` (SB) and
`SplitGenericCellsFlatMirror` (MF) at the pseudofunctor `tensorLeft Z` (`tensorLeft_map₂`, `tensorLeft_mapComp_eq`). Binder
`[MonoidalBicategoryWeak B]` (that of `splitLeft_comp_inv`); every cell genuine, no cast.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor
open Cattrace.Pseudofunctor.StrongTrans (Word)

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] (Z : B)

set_option backward.isDefEq.respectTransparency false

/-- A cell under `pre ◁ −`, read on the split words: the same under `wordL Z pre ◁ −`. -/
theorem splitLeft_cell_whiskerLeft {X Y V : B} (pre : Word X Y) {u u' : Word Y V} (θ : u.eval ⟶ u'.eval) :
    (splitLeft Z (.comp pre u)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (pre.eval ◁ θ)) ≫ (splitLeft Z (.comp pre u')).hom =
      wordL Z pre ◁ ((splitLeft Z u).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ θ) ≫ (splitLeft Z u').hom) := by
  have h := map₂_whiskerLeft_word (tensorLeft Z) pre θ
  erw [h]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

/-- A cell `− ▷ post`, read on the split words: the cell on the split sub-words, whiskered by `wordL Z post`. -/
theorem splitLeft_cell_whiskerRight {X Y V : B} {u u' : Word X Y} (θ : u.eval ⟶ u'.eval) (post : Word Y V) :
    (splitLeft Z (.comp u post)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (θ ▷ post.eval)) ≫ (splitLeft Z (.comp u' post)).hom =
      ((splitLeft Z u).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ θ) ≫ (splitLeft Z u').hom) ▷ wordL Z post := by
  have h := map₂_whiskerRight_word (tensorLeft Z) θ post
  erw [h]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

/-- An associator, read on the split words: the associator of the split letters. -/
theorem splitLeft_cell_assoc {X Y V T : B} (w₁ : Word X Y) (w₂ : Word Y V) (w₃ : Word V T) :
    (splitLeft Z (.comp (.comp w₁ w₂) w₃)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (α_ w₁.eval w₂.eval w₃.eval).hom) ≫
        (splitLeft Z (.comp w₁ (.comp w₂ w₃))).hom =
      (α_ (wordL Z w₁) (wordL Z w₂) (wordL Z w₃)).hom := by
  rw [Iso.inv_comp_eq]
  exact splitLeft_assoc Z w₁ w₂ w₃

/-- The associator read on the split words, as an equation of isomorphisms. -/
theorem splitLeft_cell_assoc_iso {X Y V T : B} (w₁ : Word X Y) (w₂ : Word Y V) (w₃ : Word V T) :
    (splitLeft Z (.comp (.comp w₁ w₂) w₃)).symm ≪≫
        (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 Z)) (α_ w₁.eval w₂.eval w₃.eval)) ≪≫
        splitLeft Z (.comp w₁ (.comp w₂ w₃)) =
      α_ (wordL Z w₁) (wordL Z w₂) (wordL Z w₃) := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  exact splitLeft_cell_assoc Z w₁ w₂ w₃

/-- The inverse associator, read on the split words. -/
theorem splitLeft_cell_assoc_inv {X Y V T : B} (w₁ : Word X Y) (w₂ : Word Y V) (w₃ : Word V T) :
    (splitLeft Z (.comp w₁ (.comp w₂ w₃))).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (α_ w₁.eval w₂.eval w₃.eval).inv) ≫
        (splitLeft Z (.comp (.comp w₁ w₂) w₃)).hom =
      (α_ (wordL Z w₁) (wordL Z w₂) (wordL Z w₃)).inv := by
  have h := congrArg Iso.inv (splitLeft_cell_assoc_iso Z w₁ w₂ w₃)
  simpa only [Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, Category.assoc] using h

/-- `splitLeft` at two letters, inverted: the tensorator. -/
theorem splitLeft_two_inv {X Y V : B} (a : X ⟶ Y) (b : Y ⟶ V) :
    (splitLeft Z (.comp (.of a) (.of b))).inv = (tensorLeftComp Z a b).hom := by
  rw [splitLeft_comp_inv]
  simp only [splitLeft_of, Iso.refl_inv, wordL_of, Word.eval_of, whiskerLeft_id, id_whiskerRight, Category.id_comp]

/-- `splitLeft` at two letters: the inverse tensorator. -/
theorem splitLeft_two_hom {X Y V : B} (a : X ⟶ Y) (b : Y ⟶ V) :
    (splitLeft Z (.comp (.of a) (.of b))).hom = (tensorLeftComp Z a b).inv := by
  rw [splitLeft_comp_hom]
  simp only [splitLeft_of, Iso.refl_hom, wordL_of, Word.eval_of, whiskerLeft_id, id_whiskerRight, Category.comp_id]

/-- `splitLeft` at three right-nested letters, inverted: `tensorLeftComp₃`. -/
theorem splitLeft_three_inv {X Y V T : B} (a : X ⟶ Y) (b : Y ⟶ V) (c : V ⟶ T) :
    (splitLeft Z (.comp (.of a) (.comp (.of b) (.of c)))).inv = (tensorLeftComp₃ Z a b c).hom := by
  rw [splitLeft_comp_inv, splitLeft_two_inv]
  simp only [splitLeft_of, Iso.refl_inv, wordL_of, Word.eval_of, Word.eval_comp, id_whiskerRight, Category.id_comp,
    tensorLeftComp₃, Iso.trans_hom, whiskerLeftIso_hom]

/-- `splitLeft` at three right-nested letters: `tensorLeftComp₃⁻¹`. -/
theorem splitLeft_three_hom {X Y V T : B} (a : X ⟶ Y) (b : Y ⟶ V) (c : V ⟶ T) :
    (splitLeft Z (.comp (.of a) (.comp (.of b) (.of c)))).hom = (tensorLeftComp₃ Z a b c).inv := by
  rw [splitLeft_comp_hom, splitLeft_two_hom]
  simp only [splitLeft_of, Iso.refl_hom, wordL_of, Word.eval_of, Word.eval_comp, id_whiskerRight, Category.id_comp,
    tensorLeftComp₃, Iso.trans_inv, whiskerLeftIso_inv]

end Cattrace.MonoidalBicategory
