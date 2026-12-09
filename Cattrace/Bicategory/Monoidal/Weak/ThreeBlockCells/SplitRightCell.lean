import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.CompTensorRightIdCarrier
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.WordSplitAssoc

/-!
# A 2-cell read on the split slot word, right slot: `splitRight⁻¹ ; ⊗.map₂ (θ, 𝟙) ; splitRight` at `(−) ⊗ U_Z`

(G3 hand MF, for G2's `lem_three_block_openings_sort_top_upper_levels`, Part B3a°: the right-slot twin of MS's `SplitLeftCell`, same proofs with
the tensor factors swapped.) The carrier calculus (`CompTensorRightIdCarrier`) leaves every
cell of a lifted word in the form `(splitRight Z w)⁻¹ ≫ ⊗.map₂ (θ, 𝟙) ≫ (splitRight Z w').hom` — the cell `θ : w ⟶ w'` read on the split words.
Here that form is computed: a cell under `pre ◁ −` is the same form under `wordR Z pre ◁ −` (`splitRight_cell_whiskerLeft`), a cell `− ▷ post`
is it whiskered by `wordR Z post` (`splitRight_cell_whiskerRight`), an associator is the associator of the split letters
(`splitRight_cell_assoc`, `_inv`), and at two or three letters `splitRight` is the tensorator `tensorRightComp`/`tensorRightComp₃`
(`splitRight_two_inv/_hom`, `splitRight_three_inv/_hom`): so a cell `a ⊙ b ⟶ a' ⊙ b'` reads as bc's slot lift `tensorRightComp a b Z ≫ ⊗.map₂ (θ, 𝟙)
≫ (tensorRightComp a' b' Z)⁻¹` (`ThreeBlockCanonical.UpperLevels`). All from `WordSplitCell` (MS), `WordSplitAssoc` (SB) and
`CompTensorRightIdCarrier` (MF) at the pseudofunctor `tensorRight Z` (`tensorRight_map₂`, `tensorRight_mapComp_eq`). Binder
`[MonoidalBicategoryWeak B]` (that of `splitRight_comp_inv`); every cell genuine, no cast.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor
open Cattrace.Pseudofunctor.StrongTrans (Word)

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] (Z : B)

set_option backward.isDefEq.respectTransparency false

/-- A cell under `pre ◁ −`, read on the split words: the same under `wordR Z pre ◁ −`. Twin of `splitLeft_cell_whiskerLeft`. -/
theorem splitRight_cell_whiskerLeft {X Y V : B} (pre : Word X Y) {u u' : Word Y V} (θ : u.eval ⟶ u'.eval) :
    (splitRight Z (.comp pre u)).inv ≫ (tensorFun B).map₂ ((pre.eval ◁ θ) ×ₘ 𝟙 (𝟙 Z)) ≫ (splitRight Z (.comp pre u')).hom =
      wordR Z pre ◁ ((splitRight Z u).inv ≫ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 Z)) ≫ (splitRight Z u').hom) := by
  have h := map₂_whiskerLeft_word (tensorRight Z) pre θ
  erw [h]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

/-- A cell `− ▷ post`, read on the split words: the cell on the split sub-words, whiskered by `wordR Z post`. Twin of
`splitLeft_cell_whiskerRight`. -/
theorem splitRight_cell_whiskerRight {X Y V : B} {u u' : Word X Y} (θ : u.eval ⟶ u'.eval) (post : Word Y V) :
    (splitRight Z (.comp u post)).inv ≫ (tensorFun B).map₂ ((θ ▷ post.eval) ×ₘ 𝟙 (𝟙 Z)) ≫ (splitRight Z (.comp u' post)).hom =
      ((splitRight Z u).inv ≫ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 Z)) ≫ (splitRight Z u').hom) ▷ wordR Z post := by
  have h := map₂_whiskerRight_word (tensorRight Z) θ post
  erw [h]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

/-- An associator, read on the split words: the associator of the split letters. Twin of `splitLeft_cell_assoc`. -/
theorem splitRight_cell_assoc {X Y V T : B} (w₁ : Word X Y) (w₂ : Word Y V) (w₃ : Word V T) :
    (splitRight Z (.comp (.comp w₁ w₂) w₃)).inv ≫ (tensorFun B).map₂ ((α_ w₁.eval w₂.eval w₃.eval).hom ×ₘ 𝟙 (𝟙 Z)) ≫
        (splitRight Z (.comp w₁ (.comp w₂ w₃))).hom =
      (α_ (wordR Z w₁) (wordR Z w₂) (wordR Z w₃)).hom := by
  rw [Iso.inv_comp_eq]
  exact splitRight_assoc Z w₁ w₂ w₃

/-- The associator read on the split words, as an equation of isomorphisms. Twin of `splitLeft_cell_assoc_iso`. -/
theorem splitRight_cell_assoc_iso {X Y V T : B} (w₁ : Word X Y) (w₂ : Word Y V) (w₃ : Word V T) :
    (splitRight Z (.comp (.comp w₁ w₂) w₃)).symm ≪≫
        (tensorFun B).map₂Iso (Iso.prod (α_ w₁.eval w₂.eval w₃.eval) (Iso.refl (𝟙 Z))) ≪≫
        splitRight Z (.comp w₁ (.comp w₂ w₃)) =
      α_ (wordR Z w₁) (wordR Z w₂) (wordR Z w₃) := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  exact splitRight_cell_assoc Z w₁ w₂ w₃

/-- The inverse associator, read on the split words. Twin of `splitLeft_cell_assoc_inv`. -/
theorem splitRight_cell_assoc_inv {X Y V T : B} (w₁ : Word X Y) (w₂ : Word Y V) (w₃ : Word V T) :
    (splitRight Z (.comp w₁ (.comp w₂ w₃))).inv ≫ (tensorFun B).map₂ ((α_ w₁.eval w₂.eval w₃.eval).inv ×ₘ 𝟙 (𝟙 Z)) ≫
        (splitRight Z (.comp (.comp w₁ w₂) w₃)).hom =
      (α_ (wordR Z w₁) (wordR Z w₂) (wordR Z w₃)).inv := by
  have h := congrArg Iso.inv (splitRight_cell_assoc_iso Z w₁ w₂ w₃)
  simpa only [Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, Category.assoc] using h

/-- `splitRight` at two letters, inverted: the tensorator. Twin of `splitLeft_two_inv`. -/
theorem splitRight_two_inv {X Y V : B} (a : X ⟶ Y) (b : Y ⟶ V) :
    (splitRight Z (.comp (.of a) (.of b))).inv = (tensorRightComp a b Z).hom := by
  rw [splitRight_comp_inv]
  simp only [splitRight_of, Iso.refl_inv, wordR_of, Word.eval_of, whiskerLeft_id, id_whiskerRight, Category.id_comp]

/-- `splitRight` at two letters: the inverse tensorator. Twin of `splitLeft_two_hom`. -/
theorem splitRight_two_hom {X Y V : B} (a : X ⟶ Y) (b : Y ⟶ V) :
    (splitRight Z (.comp (.of a) (.of b))).hom = (tensorRightComp a b Z).inv := by
  rw [splitRight_comp_hom]
  simp only [splitRight_of, Iso.refl_hom, wordR_of, Word.eval_of, whiskerLeft_id, id_whiskerRight, Category.comp_id]

/-- `splitRight` at three right-nested letters, inverted: `tensorRightComp₃`. Twin of `splitLeft_three_inv`. -/
theorem splitRight_three_inv {X Y V T : B} (a : X ⟶ Y) (b : Y ⟶ V) (c : V ⟶ T) :
    (splitRight Z (.comp (.of a) (.comp (.of b) (.of c)))).inv = (tensorRightComp₃ a b c Z).hom := by
  rw [splitRight_comp_inv, splitRight_two_inv]
  simp only [splitRight_of, Iso.refl_inv, wordR_of, Word.eval_of, Word.eval_comp, id_whiskerRight, Category.id_comp,
    tensorRightComp₃, Iso.trans_hom, whiskerLeftIso_hom]

/-- `splitRight` at three right-nested letters: `tensorRightComp₃⁻¹`. Twin of `splitLeft_three_hom`; primed because
`EvalLinkPreCells.splitRight_three_hom` (G2) states the unfolded two-tensorator form. -/
theorem splitRight_three_hom' {X Y V T : B} (a : X ⟶ Y) (b : Y ⟶ V) (c : V ⟶ T) :
    (splitRight Z (.comp (.of a) (.comp (.of b) (.of c)))).hom = (tensorRightComp₃ a b c Z).inv := by
  rw [splitRight_comp_hom, splitRight_two_hom]
  simp only [splitRight_of, Iso.refl_hom, wordR_of, Word.eval_of, Word.eval_comp, id_whiskerRight, Category.id_comp,
    tensorRightComp₃, Iso.trans_inv, whiskerLeftIso_inv]

end Cattrace.MonoidalBicategory
