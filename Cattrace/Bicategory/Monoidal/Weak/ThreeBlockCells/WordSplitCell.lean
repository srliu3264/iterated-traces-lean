import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.WordSplitAssoc

/-!
# The collected constraints of a pseudofunctor against a 2-cell inside a word

(G3 hand MS; brick for `lem_three_block_openings_sort_top_levels`, Part B3.) SB's `WordSplitAssoc` carries a 2-cell under `w₁ ◁ −`
through the collected constraints `wordSplitIso F w : F(w) ≅ F(f₁) ⊙ ⋯ ⊙ F(fₙ)` (`wordSplitIso_whiskerLeft`). Here the same for
`− ▷ w₂` and for a cell `θ : u ⟶ u'` between two sub-words in the middle of a word `pre ⊙ u ⊙ post`: `F(pre ◁ (θ ▷ post))` passes
the split as `F(pre)-factors ◁ (θ̃ ▷ F(post)-factors)`, where `θ̃ = split(u)⁻¹ ; F(θ) ; split(u')` is `F(θ)` read on the split
sub-words. Each is stated in SB's "passes the split" form and in the conjugated form that rewrites `F(…)` directly.

With `F = tensorLeft U` and `tensorLeft_mapComp_eq`, `θ̃` at two-letter sub-words is the slot lift
`tensorLeftComp U f g ≪≫ ⊗.map₂Iso (𝟙, θ) ≪≫ (tensorLeftComp U f' g')⁻¹` of bc's level isos (`ThreeBlockCanonical.LowerLevels`):
the lift into the slot `U_U ⊗ (−)` of a chain of whiskered cells is the chain of the slot lifts, up to the splits at the two ends.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

namespace Cattrace.Pseudofunctor

open CategoryTheory.Pseudofunctor
open Cattrace.Pseudofunctor.StrongTrans (Word)

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {C : Type u₂} [Bicategory.{w₂, v₂} C] (F : A ⥤ᵖ C)
variable {a b c d : A}

/-- The collected constraints against a 2-cell under `− ▷ w₂`: if `F(θ)` passes the split of `w₁` as `θ'`, then `F(θ ▷ w₂)` passes
the split of `w₁ ⊙ w₂` as `θ' ▷ F(w₂)-factors` — the axiom `map₂_whisker_right` with the split of `w₂` carried through by
`whisker_exchange`. The mirror of `wordSplitIso_whiskerLeft`. -/
theorem wordSplitIso_whiskerRight {w₁ w₁' : Word a b} (θ : w₁.eval ⟶ w₁'.eval)
    (θ' : wordSplit F w₁ ⟶ wordSplit F w₁') (h : F.map₂ θ ≫ (wordSplitIso F w₁').hom = (wordSplitIso F w₁).hom ≫ θ')
    (w₂ : Word b c) :
    F.map₂ (θ ▷ w₂.eval) ≫ (wordSplitIso F (.comp w₁' w₂)).hom =
      (wordSplitIso F (.comp w₁ w₂)).hom ≫ θ' ▷ wordSplit F w₂ := by
  simp only [wordSplitIso_comp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Word.eval_comp, wordSplit_comp]
  rw [F.map₂_whisker_right]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← comp_whiskerRight_assoc, h, comp_whiskerRight_assoc]
  conv_lhs => rw [← whisker_exchange]

/-- The collected constraints against a 2-cell `θ : u ⟶ u'` between two sub-words in the middle of `pre ⊙ u ⊙ post`: `F(pre ◁ (θ ▷ post))`
passes the split as `F(pre)-factors ◁ (θ̃ ▷ F(post)-factors)`, `θ̃ = split(u)⁻¹ ; F(θ) ; split(u')`. -/
theorem wordSplitIso_cell (pre : Word a b) {u u' : Word b c} (θ : u.eval ⟶ u'.eval) (post : Word c d) :
    F.map₂ (pre.eval ◁ (θ ▷ post.eval)) ≫ (wordSplitIso F (.comp pre (.comp u' post))).hom =
      (wordSplitIso F (.comp pre (.comp u post))).hom ≫
        wordSplit F pre ◁ (((wordSplitIso F u).inv ≫ F.map₂ θ ≫ (wordSplitIso F u').hom) ▷ wordSplit F post) :=
  wordSplitIso_whiskerLeft F pre (w₂ := .comp u post) (w₂' := .comp u' post) (θ ▷ post.eval)
    (((wordSplitIso F u).inv ≫ F.map₂ θ ≫ (wordSplitIso F u').hom) ▷ wordSplit F post)
    (wordSplitIso_whiskerRight F θ ((wordSplitIso F u).inv ≫ F.map₂ θ ≫ (wordSplitIso F u').hom)
      (by simp only [Iso.hom_inv_id_assoc]) post)

/-- `F(pre ◁ (θ ▷ post))` read on the split words: `wordSplitIso_cell` solved for `F(…)`. -/
theorem map₂_word_cell (pre : Word a b) {u u' : Word b c} (θ : u.eval ⟶ u'.eval) (post : Word c d) :
    F.map₂ (pre.eval ◁ (θ ▷ post.eval)) =
      (wordSplitIso F (.comp pre (.comp u post))).hom ≫
        wordSplit F pre ◁ (((wordSplitIso F u).inv ≫ F.map₂ θ ≫ (wordSplitIso F u').hom) ▷ wordSplit F post) ≫
        (wordSplitIso F (.comp pre (.comp u' post))).inv :=
  ((Iso.eq_comp_inv _).mpr (wordSplitIso_cell F pre θ post)).trans (Category.assoc _ _ _)

/-- `F(θ ▷ w₂)` read on the split words (the cell at the front of the word). -/
theorem map₂_whiskerRight_word {w₁ w₁' : Word a b} (θ : w₁.eval ⟶ w₁'.eval) (w₂ : Word b c) :
    F.map₂ (θ ▷ w₂.eval) =
      (wordSplitIso F (.comp w₁ w₂)).hom ≫
        ((wordSplitIso F w₁).inv ≫ F.map₂ θ ≫ (wordSplitIso F w₁').hom) ▷ wordSplit F w₂ ≫
        (wordSplitIso F (.comp w₁' w₂)).inv :=
  ((Iso.eq_comp_inv _).mpr (wordSplitIso_whiskerRight F θ ((wordSplitIso F w₁).inv ≫ F.map₂ θ ≫ (wordSplitIso F w₁').hom)
    (by simp only [Iso.hom_inv_id_assoc]) w₂)).trans (Category.assoc _ _ _)

/-- `F(w₁ ◁ θ)` read on the split words (the cell at the end of the word). -/
theorem map₂_whiskerLeft_word (w₁ : Word a b) {w₂ w₂' : Word b c} (θ : w₂.eval ⟶ w₂'.eval) :
    F.map₂ (w₁.eval ◁ θ) =
      (wordSplitIso F (.comp w₁ w₂)).hom ≫
        wordSplit F w₁ ◁ ((wordSplitIso F w₂).inv ≫ F.map₂ θ ≫ (wordSplitIso F w₂').hom) ≫
        (wordSplitIso F (.comp w₁ w₂')).inv :=
  ((Iso.eq_comp_inv _).mpr (wordSplitIso_whiskerLeft F w₁ θ ((wordSplitIso F w₂).inv ≫ F.map₂ θ ≫ (wordSplitIso F w₂').hom)
    (by simp only [Iso.hom_inv_id_assoc]))).trans (Category.assoc _ _ _)

end Cattrace.Pseudofunctor
