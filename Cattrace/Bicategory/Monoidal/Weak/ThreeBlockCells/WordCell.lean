import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.WordSplitCell
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SplitGenericCellsFlatMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SplitLeftCell

/-!
# A 2-cell between bracketed words read on the split words, for any pseudofunctor; the slot `U_W ⊗ (−)`

For the evaluation link (`EVAL_LINK_PLAN.md` §5e, step (d1)). `wordCell F w w' θ = split(w)⁻¹ ; F(θ) ; split(w')` reads a 2-cell
`θ : w.eval ⟶ w'.eval` between bracketed words on the words split into their letters by the collected constraints `wordSplitIso F`
(SB/MS, `WordSplitAssoc`, `WordSplitCell`). Its calculus — `wordCell_comp`, `_whiskerLeft`, `_whiskerRight`, `_assoc`, `_two`, `_of_*` —
computes it letter by letter; it is the generic form of et's `splitCell` (`EvalLinkPreCells`, the slot `− ⊗ U_W`, `F = tensorRight W`).
The second section instantiates it at `F = tensorLeft W` with the reduced objects `W ⊗ X` in the declared types (`splitCellL`, on su's
`wordL`/`splitLeft` of `SplitGenericCellsFlatMirror`; cf. et's `splitCell` on `wordR`/`splitRight`): the slot `U_W ⊗ (−)` of the bottom
route's `U_{R'} ⊗ θ`. Its `splitCellL_*` are the generic lemmas at `tensorLeft W`; the whiskering and associator ones state on `splitCellL`
what G3 MS's `splitLeft_cell_*` (`SplitLeftCell`) state on the unfolded sandwich `split⁻¹ ≫ map₂ ≫ split`, and are kept in this form
because `rw` keys on the head symbol. The two- and three-letter splits are MS's `splitLeft_two_hom`/`_inv`, `splitLeft_three_hom`;
`splitLeft_four_hom` is here.
Binders: bicategory-generic; `MonoidalBicategoryStruct` for the slot. G2 hand rightB, 2026-11-14.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂ w v u

open CategoryTheory Bicategory

namespace Cattrace.Pseudofunctor

open CategoryTheory.Pseudofunctor
open Cattrace.Pseudofunctor.StrongTrans (Word)

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {C : Type u₂} [Bicategory.{w₂, v₂} C] (F : A ⥤ᵖ C)
variable {a b c d : A}

/-- The cell `θ : w.eval ⟶ w'.eval` read on the split words: `split(w)⁻¹ ; F(θ) ; split(w')`. -/
def wordCell (w w' : Word a b) (θ : w.eval ⟶ w'.eval) : wordSplit F w ⟶ wordSplit F w' :=
  (wordSplitIso F w).inv ≫ F.map₂ θ ≫ (wordSplitIso F w').hom

theorem wordCell_of {f g : a ⟶ b} (θ : f ⟶ g) : wordCell F (.of f) (.of g) θ = F.map₂ θ := by
  simp [wordCell]

theorem wordCell_id (w : Word a b) : wordCell F w w (𝟙 w.eval) = 𝟙 (wordSplit F w) := by
  simp [wordCell]

theorem wordCell_comp (w w' w'' : Word a b) (θ : w.eval ⟶ w'.eval) (θ' : w'.eval ⟶ w''.eval) :
    wordCell F w w'' (θ ≫ θ') = wordCell F w w' θ ≫ wordCell F w' w'' θ' := by
  simp [wordCell]

/-- A cell between the atomic words `w.eval`, `w'.eval` is the cell between the split words, conjugated by the splits. -/
theorem wordCell_refine (w w' : Word a b) (θ : w.eval ⟶ w'.eval) :
    wordCell F (.of w.eval) (.of w'.eval) θ = (wordSplitIso F w).hom ≫ wordCell F w w' θ ≫ (wordSplitIso F w').inv := by
  simp [wordCell]

/-- `F(θ)` for a cell between the words' composites, through `wordCell`. -/
theorem map₂_eq_wordCell (w w' : Word a b) (θ : w.eval ⟶ w'.eval) :
    F.map₂ θ = (wordSplitIso F w).hom ≫ wordCell F w w' θ ≫ (wordSplitIso F w').inv := by
  simp [wordCell]

theorem wordCell_whiskerLeft (w₁ : Word a b) (w₂ w₂' : Word b c) (θ : w₂.eval ⟶ w₂'.eval) :
    wordCell F (.comp w₁ w₂) (.comp w₁ w₂') (w₁.eval ◁ θ) = wordSplit F w₁ ◁ wordCell F w₂ w₂' θ := by
  have h := wordSplitIso_whiskerLeft F w₁ θ (wordCell F w₂ w₂' θ) (by simp [wordCell])
  unfold wordCell
  erw [h, Iso.inv_hom_id_assoc]
  rfl

theorem wordCell_whiskerRight (w₁ w₁' : Word a b) (w₂ : Word b c) (θ : w₁.eval ⟶ w₁'.eval) :
    wordCell F (.comp w₁ w₂) (.comp w₁' w₂) (θ ▷ w₂.eval) = wordCell F w₁ w₁' θ ▷ wordSplit F w₂ := by
  have h := wordSplitIso_whiskerRight F θ (wordCell F w₁ w₁' θ) (by simp [wordCell]) w₂
  unfold wordCell
  erw [h, Iso.inv_hom_id_assoc]
  rfl

theorem wordCell_assoc (w₁ : Word a b) (w₂ : Word b c) (w₃ : Word c d) :
    wordCell F (.comp (.comp w₁ w₂) w₃) (.comp w₁ (.comp w₂ w₃)) (α_ w₁.eval w₂.eval w₃.eval).hom =
      (α_ (wordSplit F w₁) (wordSplit F w₂) (wordSplit F w₃)).hom := by
  unfold wordCell
  erw [wordSplitIso_assoc, Iso.inv_hom_id_assoc]

theorem wordCell_assoc_inv (w₁ : Word a b) (w₂ : Word b c) (w₃ : Word c d) :
    wordCell F (.comp w₁ (.comp w₂ w₃)) (.comp (.comp w₁ w₂) w₃) (α_ w₁.eval w₂.eval w₃.eval).inv =
      (α_ (wordSplit F w₁) (wordSplit F w₂) (wordSplit F w₃)).inv := by
  have h := wordCell_comp F (.comp (.comp w₁ w₂) w₃) (.comp w₁ (.comp w₂ w₃)) (.comp (.comp w₁ w₂) w₃)
    (α_ w₁.eval w₂.eval w₃.eval).hom (α_ w₁.eval w₂.eval w₃.eval).inv
  erw [Iso.hom_inv_id, wordCell_id, wordCell_assoc] at h
  have h' := congrArg (fun x => (α_ (wordSplit F w₁) (wordSplit F w₂) (wordSplit F w₃)).inv ≫ x) h
  erw [Category.comp_id, Iso.inv_hom_id_assoc] at h'
  exact h'.symm

/-- The split of a two-letter word is the composition constraint. -/
theorem wordSplitIso_two (f : a ⟶ b) (g : b ⟶ c) : wordSplitIso F (.comp (.of f) (.of g)) = F.mapComp f g := by
  ext
  simp [wordSplitIso_comp]

/-- A cell between two-letter words on the split words: the constraint sandwich. -/
theorem wordCell_two {b' : A} {f : a ⟶ b} {g : b ⟶ c} {f' : a ⟶ b'} {g' : b' ⟶ c} (θ : f ≫ g ⟶ f' ≫ g') :
    wordCell F (.comp (.of f) (.of g)) (.comp (.of f') (.of g')) θ =
      (F.mapComp f g).inv ≫ F.map₂ θ ≫ (F.mapComp f' g').hom := by
  unfold wordCell
  rw [wordSplitIso_two, wordSplitIso_two]
  rfl

/-- A cell out of a single letter: `F(θ)` followed by the split of the target word. -/
theorem wordCell_of_left {f : a ⟶ b} (w' : Word a b) (θ : f ⟶ w'.eval) :
    wordCell F (.of f) w' θ = F.map₂ θ ≫ (wordSplitIso F w').hom := by
  simp [wordCell]

/-- A cell into a single letter: the split of the source word, then `F(θ)`. -/
theorem wordCell_of_right (w : Word a b) {g : a ⟶ b} (θ : w.eval ⟶ g) :
    wordCell F w (.of g) θ = (wordSplitIso F w).inv ≫ F.map₂ θ := by
  simp [wordCell]

/-- A cell from two letters into one: the constraint, then `F(θ)`. -/
theorem wordCell_two_of {f : a ⟶ b} {g : b ⟶ c} {k : a ⟶ c} (θ : f ≫ g ⟶ k) :
    wordCell F (.comp (.of f) (.of g)) (.of k) θ = (F.mapComp f g).inv ≫ F.map₂ θ := by
  unfold wordCell
  rw [wordSplitIso_two]
  simp

/-- The split of a right-nested three-letter word. -/
theorem wordSplitIso_three_hom (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (wordSplitIso F (.comp (.of f) (.comp (.of g) (.of h)))).hom =
      (F.mapComp f (g ≫ h)).hom ≫ F.map f ◁ (F.mapComp g h).hom := by
  rw [wordSplitIso_comp_hom, wordSplitIso_two]
  simp

/-- `F` on a cast between 1-cells is a cast. -/
theorem map₂_eqToHom_eq {f g : a ⟶ b} (h : f = g) : F.map₂ (eqToHom h) = eqToHom (congrArg F.map h) := by
  subst h
  simp

/-- A cast between two words with the same evaluation, on the split words: the re-split from one bracketing to the other. -/
theorem wordCell_eqToHom (w w' : Word a b) (h : w.eval = w'.eval) :
    wordCell F w w' (eqToHom h) = (wordSplitIso F w).inv ≫ eqToHom (congrArg F.map h) ≫ (wordSplitIso F w').hom := by
  unfold wordCell
  rw [map₂_eqToHom_eq]

/-- The split of a right-nested four-letter word. -/
theorem wordSplitIso_four_hom {e : A} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (k : d ⟶ e) :
    (wordSplitIso F (.comp (.of f) (.comp (.of g) (.comp (.of h) (.of k))))).hom =
      (F.mapComp f (g ≫ h ≫ k)).hom ≫ F.map f ◁ ((F.mapComp g (h ≫ k)).hom ≫ F.map g ◁ (F.mapComp h k).hom) := by
  rw [wordSplitIso_comp_hom, wordSplitIso_three_hom]
  simp

/-- A cell out of `w₁ ⊙ g` (the last letter unsplit) into one letter, after the split of `w₁`: the constraint of `F` at the node, then `F(θ)`. -/
theorem wordCell_comp_of_right (w₁ : Word a b) (g : b ⟶ c) {k : a ⟶ c} (θ : w₁.eval ≫ g ⟶ k) :
    (wordSplitIso F w₁).hom ▷ F.map g ≫ wordCell F (.comp w₁ (.of g)) (.of k) θ =
      (F.mapComp w₁.eval g).inv ≫ F.map₂ θ := by
  simp [wordCell, wordSplitIso_comp]

end Cattrace.Pseudofunctor

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- The cell `θ : w.eval ⟶ w'.eval` of the strands in the slot `U_W ⊗ (−)`, between the split words: `wordCell (tensorLeft W)`, its type
written with the objects `W ⊗ X` (not `(tensorLeft W).obj X`), so that what is composed with it carries no definitional seam. -/
abbrev splitCellL (W : B) {X Y : B} (w w' : Word X Y) (θ : w.eval ⟶ w'.eval) : wordL W w ⟶ wordL W w' :=
  wordCell (tensorLeft W) w w' θ

/-- The split of a right-nested four-letter word in the slot. -/
theorem splitLeft_four_hom (W : B) {X Y Z V U : B} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ V) (k : V ⟶ U) :
    (splitLeft W (.comp (.of f) (.comp (.of g) (.comp (.of h) (.of k))))).hom =
      (tensorLeftComp W f (g ≫ h ≫ k)).inv ≫
        (𝟙 W ⊗ₘ f) ◁ ((tensorLeftComp W g (h ≫ k)).inv ≫ (𝟙 W ⊗ₘ g) ◁ (tensorLeftComp W h k).inv) := by
  show (wordSplitIso (tensorLeft W) (.comp (.of f) (.comp (.of g) (.comp (.of h) (.of k))))).hom = _
  rw [wordSplitIso_four_hom, tensorLeft_mapComp_eq, tensorLeft_mapComp_eq, tensorLeft_mapComp_eq]
  rfl

theorem splitCellL_of (W : B) {X Y : B} {f g : X ⟶ Y} (θ : f ⟶ g) :
    splitCellL W (.of f) (.of g) θ = (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ θ) :=
  wordCell_of (tensorLeft W) θ

theorem splitCellL_id (W : B) {X Y : B} (w : Word X Y) : splitCellL W w w (𝟙 w.eval) = 𝟙 (wordL W w) :=
  wordCell_id (tensorLeft W) w

theorem splitCellL_comp (W : B) {X Y : B} (w w' w'' : Word X Y) (θ : w.eval ⟶ w'.eval) (θ' : w'.eval ⟶ w''.eval) :
    splitCellL W w w'' (θ ≫ θ') = splitCellL W w w' θ ≫ splitCellL W w' w'' θ' :=
  wordCell_comp (tensorLeft W) w w' w'' θ θ'

/-- `wordCell_whiskerLeft` at `tensorLeft W`, on `splitCellL`. The same fact on the unfolded sandwich `split⁻¹ ≫ map₂ ≫ split` is
G3 MS's `splitLeft_cell_whiskerLeft` (`SplitLeftCell`); this form is what `rw` needs on a `splitCellL` term, since `rw` keys on the head symbol. -/
theorem splitCellL_whiskerLeft (W : B) {X Y Z : B} (w₁ : Word X Y) (w₂ w₂' : Word Y Z) (θ : w₂.eval ⟶ w₂'.eval) :
    splitCellL W (.comp w₁ w₂) (.comp w₁ w₂') (w₁.eval ◁ θ) = wordL W w₁ ◁ splitCellL W w₂ w₂' θ :=
  wordCell_whiskerLeft (tensorLeft W) w₁ w₂ w₂' θ

/-- `wordCell_whiskerRight` at `tensorLeft W`, on `splitCellL` (cf. MS's `splitLeft_cell_whiskerRight`, the unfolded form). -/
theorem splitCellL_whiskerRight (W : B) {X Y Z : B} (w₁ w₁' : Word X Y) (w₂ : Word Y Z) (θ : w₁.eval ⟶ w₁'.eval) :
    splitCellL W (.comp w₁ w₂) (.comp w₁' w₂) (θ ▷ w₂.eval) = splitCellL W w₁ w₁' θ ▷ wordL W w₂ :=
  wordCell_whiskerRight (tensorLeft W) w₁ w₁' w₂ θ

/-- `wordCell_assoc` at `tensorLeft W`, on `splitCellL` (cf. MS's `splitLeft_cell_assoc`, the unfolded form). -/
theorem splitCellL_assoc (W : B) {X Y Z V : B} (w₁ : Word X Y) (w₂ : Word Y Z) (w₃ : Word Z V) :
    splitCellL W (.comp (.comp w₁ w₂) w₃) (.comp w₁ (.comp w₂ w₃)) (α_ w₁.eval w₂.eval w₃.eval).hom =
      (α_ (wordL W w₁) (wordL W w₂) (wordL W w₃)).hom :=
  wordCell_assoc (tensorLeft W) w₁ w₂ w₃

/-- `wordCell_assoc_inv` at `tensorLeft W`, on `splitCellL` (cf. MS's `splitLeft_cell_assoc_inv`, the unfolded form). -/
theorem splitCellL_assoc_inv (W : B) {X Y Z V : B} (w₁ : Word X Y) (w₂ : Word Y Z) (w₃ : Word Z V) :
    splitCellL W (.comp w₁ (.comp w₂ w₃)) (.comp (.comp w₁ w₂) w₃) (α_ w₁.eval w₂.eval w₃.eval).inv =
      (α_ (wordL W w₁) (wordL W w₂) (wordL W w₃)).inv :=
  wordCell_assoc_inv (tensorLeft W) w₁ w₂ w₃

/-- A cell between two-letter words in the slot `U_W ⊗ (−)`: the `tensorLeftComp` sandwich (merge, cell, split). -/
theorem splitCellL_two (W : B) {X Y Y' Z : B} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z} (θ : f ≫ g ⟶ f' ≫ g') :
    splitCellL W (.comp (.of f) (.of g)) (.comp (.of f') (.of g')) θ =
      (tensorLeftComp W f g).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ θ) ≫ (tensorLeftComp W f' g').inv := by
  show wordCell (tensorLeft W) (.comp (.of f) (.of g)) (.comp (.of f') (.of g')) θ = _
  rw [wordCell_two, tensorLeft_mapComp_eq, tensorLeft_mapComp_eq]
  rfl

theorem splitCellL_of_left (W : B) {X Y : B} {f : X ⟶ Y} (w' : Word X Y) (θ : f ⟶ w'.eval) :
    splitCellL W (.of f) w' θ = (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ θ) ≫ (splitLeft W w').hom :=
  wordCell_of_left (tensorLeft W) w' θ

theorem splitCellL_of_right (W : B) {X Y : B} (w : Word X Y) {g : X ⟶ Y} (θ : w.eval ⟶ g) :
    splitCellL W w (.of g) θ = (splitLeft W w).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ θ) :=
  wordCell_of_right (tensorLeft W) w θ

/-- A cell from two letters into one, in the slot: the merge `tensorLeftComp`, then the cell. -/
theorem splitCellL_two_of (W : B) {X Y Z : B} {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z} (θ : f ≫ g ⟶ k) :
    splitCellL W (.comp (.of f) (.of g)) (.of k) θ = (tensorLeftComp W f g).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ θ) := by
  show wordCell (tensorLeft W) (.comp (.of f) (.of g)) (.of k) θ = _
  rw [wordCell_two_of, tensorLeft_mapComp_eq]
  rfl

theorem splitCellL_eqToHom (W : B) {X Y : B} (w w' : Word X Y) (h : w.eval = w'.eval) :
    splitCellL W w w' (eqToHom h) =
      (splitLeft W w).inv ≫ eqToHom (congrArg (fun k : X ⟶ Y => (tensorFun B).map (𝟙 W ×ₘ k)) h) ≫ (splitLeft W w').hom :=
  wordCell_eqToHom (tensorLeft W) w w' h

/-- `U_W ⊗ θ` for a cell between the words' composites, through `splitCellL`. -/
theorem map₂_eq_splitCellL (W : B) {X Y : B} (w w' : Word X Y) (θ : w.eval ⟶ w'.eval) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ θ) = (splitLeft W w).hom ≫ splitCellL W w w' θ ≫ (splitLeft W w').inv :=
  map₂_eq_wordCell (tensorLeft W) w w' θ

/-- `splitCellL` unfolded: the split of the source, `U_W ⊗ θ`, the split of the target. -/
theorem splitCellL_eq' (W : B) {X Y : B} (w w' : Word X Y) (θ : w.eval ⟶ w'.eval) :
    splitCellL W w w' θ = (splitLeft W w).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ θ) ≫ (splitLeft W w').hom := rfl

end Cattrace.MonoidalBicategory
