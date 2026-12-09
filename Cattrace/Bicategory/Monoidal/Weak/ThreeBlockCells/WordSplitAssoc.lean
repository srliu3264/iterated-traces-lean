import Cattrace.Bicategory.StrongTransNaturalityFlat
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCellsComp

/-!
# The collected composition constraints of a pseudofunctor against the associator and the whiskerings

(G4 hand SB; brick for `lem_three_block_openings_sort_bot`, step S1.) `StrongTransNaturalityFlat` (MS) collects the composition
constraints of a pseudofunctor `F` along a bracketed word `w` into one cell `wordSplitIso F w : F(w) ≅ F(f₁) ⊙ ⋯ ⊙ F(fₙ)` (same tree).
Three facts about it, bicategory-generic:

* `wordSplitIso_assoc`: the split of `w₁ ⊙ (w₂ ⊙ w₃)` after `F(a°)` is the split of `(w₁ ⊙ w₂) ⊙ w₃` followed by `a°` — the
  associator axiom `map₂_associator` of `F` with the inner splits carried through by `whisker_exchange`;
* `wordSplitIso_whiskerLeft`: `F(w₁ ◁ θ)` passes the split of `w₁ ⊙ w₂` as `F(w₁)-split ◁ θ'` whenever `θ` passes the split of `w₂` as
  `θ'` — the axiom `map₂_whisker_left` with the split of `w₁` carried through;
* `wordSplitIso_refine_left/right`: the split of `w₁ ⊙ w₂` is the split of `w₁.eval ⊙ w₂` (`w₁` a single letter) followed by the split of
  `w₁` whiskered — the tree refined one letter at a time (`whisker_exchange` once for the left refinement).

The second section states the same for the slot `− ⊗ 𝟙 W` through the aliases `wordR`/`splitRight` of `KappaGenericCellsComp`, whose
declared types carry the reduced objects `X ⊗ W` (the kit's words live at `(tensorRight W).obj X`, which `simp` and `bicategory` do not
identify with `X ⊗ W`): `wordR_of`, `wordR_comp`, `splitRight_of`, `splitRight_comp_hom` unfold a split ONE NODE at a time in well-typed
form, and `splitRight_assoc`, `splitRight_whiskerLeft`, `splitRight_refine_left/right` are the generic facts, by `exact` (defeq).

Used by sort_bot's S1: the two ways of splitting `((M ⊙ T_S ⊙ N) ⊙ (T_P ⊙ Q)) ⊗ 1_{R'}` into its fourteen factors (bc's `splitIso`:
`k1` at `(F, Q)` then `w1` at `(M, N)`; the bottom route's: `Sh_R(a°)`, `k1` at `(M, G)` then `w1Gen` at `(N, Q)`) are the collected
constraints of `− ⊗ 1_{R'}` at two bracketings of the same word, so they agree by `wordSplitIso_assoc` (twice, the second under `M ◁` by
`wordSplitIso_whiskerLeft`) and the two refinements.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂ w v u

open CategoryTheory Bicategory

namespace Cattrace.Pseudofunctor

open CategoryTheory.Pseudofunctor
open Cattrace.Pseudofunctor.StrongTrans (Word)

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {C : Type u₂} [Bicategory.{w₂, v₂} C] (F : A ⥤ᵖ C)
variable {a b c d : A}

/-- The `hom` of the collected constraints at a node, written out. -/
theorem wordSplitIso_comp_hom (w₁ : Word a b) (w₂ : Word b c) :
    (wordSplitIso F (.comp w₁ w₂)).hom =
      (F.mapComp w₁.eval w₂.eval).hom ≫ (wordSplitIso F w₁).hom ▷ F.map w₂.eval ≫
        wordSplit F w₁ ◁ (wordSplitIso F w₂).hom := by
  simp [wordSplitIso_comp]

/-- The tree refined on the right: the split of `w₁ ⊙ w₂` is the split of `w₁ ⊙ (w₂ as one letter)` followed by the split of `w₂`
under `F(w₁)`'s factors. -/
theorem wordSplitIso_refine_right (w₁ : Word a b) (w₂ : Word b c) :
    (wordSplitIso F (.comp w₁ w₂)).hom =
      (wordSplitIso F (.comp w₁ (.of w₂.eval))).hom ≫ wordSplit F w₁ ◁ (wordSplitIso F w₂).hom := by
  simp [wordSplitIso_comp]

/-- The tree refined on the left: the split of `w₁ ⊙ w₂` is the split of `(w₁ as one letter) ⊙ w₂` followed by the split of `w₁`
before `F(w₂)`'s factors (`whisker_exchange`). -/
theorem wordSplitIso_refine_left (w₁ : Word a b) (w₂ : Word b c) :
    (wordSplitIso F (.comp w₁ w₂)).hom =
      (wordSplitIso F (.comp (.of w₁.eval) w₂)).hom ≫ (wordSplitIso F w₁).hom ▷ wordSplit F w₂ := by
  simp only [wordSplitIso_comp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, wordSplitIso_of, Iso.refl_hom,
    id_whiskerRight, Category.id_comp, Category.assoc, Word.eval_of, Word.eval_comp, wordSplit_of, wordSplit_comp]
  rw [whisker_exchange]

/-- The collected constraints against the associator: `F(a°_{w₁,w₂,w₃}) ; split (w₁ ⊙ (w₂ ⊙ w₃)) = split ((w₁ ⊙ w₂) ⊙ w₃) ; a°`. -/
theorem wordSplitIso_assoc (w₁ : Word a b) (w₂ : Word b c) (w₃ : Word c d) :
    F.map₂ (α_ w₁.eval w₂.eval w₃.eval).hom ≫ (wordSplitIso F (.comp w₁ (.comp w₂ w₃))).hom =
      (wordSplitIso F (.comp (.comp w₁ w₂) w₃)).hom ≫
        (α_ (wordSplit F w₁) (wordSplit F w₂) (wordSplit F w₃)).hom := by
  simp only [wordSplitIso_comp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Word.eval_comp, wordSplit_comp,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [F.map₂_associator]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  conv_lhs => rw [← whisker_exchange_assoc]
  simp only [whiskerLeft_inv_hom_assoc]
  bicategory

/-- The collected constraints against a 2-cell under `w₁ ◁ −`: if `F(θ)` passes the split of `w₂` as `θ'`, then `F(w₁ ◁ θ)` passes
the split of `w₁ ⊙ w₂` as `F(w₁)-factors ◁ θ'`. -/
theorem wordSplitIso_whiskerLeft (w₁ : Word a b) {w₂ w₂' : Word b c} (θ : w₂.eval ⟶ w₂'.eval)
    (θ' : wordSplit F w₂ ⟶ wordSplit F w₂') (h : F.map₂ θ ≫ (wordSplitIso F w₂').hom = (wordSplitIso F w₂).hom ≫ θ') :
    F.map₂ (w₁.eval ◁ θ) ≫ (wordSplitIso F (.comp w₁ w₂')).hom =
      (wordSplitIso F (.comp w₁ w₂)).hom ≫ wordSplit F w₁ ◁ θ' := by
  simp only [wordSplitIso_comp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Word.eval_comp, wordSplit_comp]
  rw [F.map₂_whisker_left]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  conv_lhs => rw [whisker_exchange_assoc, ← whiskerLeft_comp, h, whiskerLeft_comp]
  erw [Category.assoc, Category.assoc]
  rfl

end Cattrace.Pseudofunctor

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans
open scoped CategoryTheory.Prod

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

@[simp] theorem wordR_of (W : B) {X Y : B} (f : X ⟶ Y) : wordR W (.of f) = f ⊗ₘ 𝟙 W := rfl

@[simp] theorem wordR_comp (W : B) {X Y Z : B} (w₁ : Word X Y) (w₂ : Word Y Z) :
    wordR W (.comp w₁ w₂) = wordR W w₁ ≫ wordR W w₂ := rfl

@[simp] theorem splitRight_of (W : B) {X Y : B} (f : X ⟶ Y) : splitRight W (.of f) = Iso.refl (f ⊗ₘ 𝟙 W) := rfl

/-- One node of `splitRight`, in the reduced types: the tensorator `χ⁻¹` at the node, then the two halves. -/
theorem splitRight_comp_hom (W : B) {X Y Z : B} (w₁ : Word X Y) (w₂ : Word Y Z) :
    (splitRight W (.comp w₁ w₂)).hom =
      (tensorRightComp w₁.eval w₂.eval W).inv ≫ (splitRight W w₁).hom ▷ (w₂.eval ⊗ₘ 𝟙 W) ≫
        wordR W w₁ ◁ (splitRight W w₂).hom :=
  wordSplitIso_comp_hom (tensorRight W) w₁ w₂

theorem splitRight_refine_right (W : B) {X Y Z : B} (w₁ : Word X Y) (w₂ : Word Y Z) :
    (splitRight W (.comp w₁ w₂)).hom =
      (splitRight W (.comp w₁ (.of w₂.eval))).hom ≫ wordR W w₁ ◁ (splitRight W w₂).hom :=
  wordSplitIso_refine_right (tensorRight W) w₁ w₂

theorem splitRight_refine_left (W : B) {X Y Z : B} (w₁ : Word X Y) (w₂ : Word Y Z) :
    (splitRight W (.comp w₁ w₂)).hom =
      (splitRight W (.comp (.of w₁.eval) w₂)).hom ≫ (splitRight W w₁).hom ▷ wordR W w₂ :=
  wordSplitIso_refine_left (tensorRight W) w₁ w₂

/-- `splitRight` against the associator of the box: `⊗.map₂ (a° ×ₘ 𝟙) ; split (w₁ ⊙ (w₂ ⊙ w₃)) = split ((w₁ ⊙ w₂) ⊙ w₃) ; a°`. -/
theorem splitRight_assoc (W : B) {X Y Z V : B} (w₁ : Word X Y) (w₂ : Word Y Z) (w₃ : Word Z V) :
    (tensorFun B).map₂ ((α_ w₁.eval w₂.eval w₃.eval).hom ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp w₁ (.comp w₂ w₃))).hom =
      (splitRight W (.comp (.comp w₁ w₂) w₃)).hom ≫ (α_ (wordR W w₁) (wordR W w₂) (wordR W w₃)).hom :=
  wordSplitIso_assoc (tensorRight W) w₁ w₂ w₃

/-- `splitRight` against a 2-cell under `w₁ ◁ −` in the box. -/
theorem splitRight_whiskerLeft (W : B) {X Y Z : B} (w₁ : Word X Y) {w₂ w₂' : Word Y Z} (θ : w₂.eval ⟶ w₂'.eval)
    (θ' : wordR W w₂ ⟶ wordR W w₂')
    (h : (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W w₂').hom = (splitRight W w₂).hom ≫ θ') :
    (tensorFun B).map₂ ((w₁.eval ◁ θ) ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp w₁ w₂')).hom =
      (splitRight W (.comp w₁ w₂)).hom ≫ wordR W w₁ ◁ θ' :=
  wordSplitIso_whiskerLeft (tensorRight W) w₁ θ θ' h

end Cattrace.MonoidalBicategory
