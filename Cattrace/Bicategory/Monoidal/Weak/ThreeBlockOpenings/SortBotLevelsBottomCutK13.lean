import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBottomCutFlat
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitBlockMergeComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.CompTensorRightIdNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.CompTensorRightIdComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeCompFirst
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPasting
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural

/-!
# `bottom_eq_cut_qhalf`, part C (k13): the box merged at `S'`, joined to `M`, and split again inside the slot

DAG node `lem_three_block_openings_sort_bot_levels_bottom_cut` (G2 hand hb; the docstring's step (3), BOXES_WORDS §4). On the bottom route the
seven letters at the strand `S'` are merged into `G ⊗ 1_{S'}` (`splitPairRR⁻¹`), `M ⊗ 1` is joined to the whole box (`k13 = unitBlockMerge`), the box is
moved to the front (`blockUnitMerge⁻¹`), `C'_S ⊙ (G ⊗ 1)` is isolated in the slot `(−) ⊗ C'_R` (`compTensorRightId`) and `w1` splits the box again inside
the slot. This module has the pieces that read this on the seven letters:
* helpers on `⊗.map₂` in the first factor (`map₂_comp_fst`, `map₂_inv_hom_fst`, `map₂_hom_inv_fst`, `map₂_fst_cancel`, `map₂_fst_congr`,
  `map₂Iso_prod_trans_fst`) and `blockUnitMerge_inv_natural_left`;
* the kit's `h`-form (`⊗(θ) ; split(w') = split(w) ; θ'`) composed (`splitRight_rot_comp`), inverted (`splitRight_h_inv`, `splitRight_assoc_inv`), and
  the seven-letter re-association from the pair-word tree to the front/tail tree (`wordPairShape`, `wordFrontTail`, `treeReassoc`, `treeReassocW`,
  `splitRight_pairShape_frontTail`, `_inv`), with `splitRight` along the front/tail tree written out (`splitRight_frontTail_eq`);
* at the instance: `splitRightSR7` (the merge at `S ⊗ R'` of the seven `S'`-letters), `splitPairRR_hom_eq_comp`, `merge7_w1` (merge, then `w1` in the slot
  = merge at `S ⊗ R'`, then SB's flattening `flatPair`), `w1_transport` (the split `w1` inside the slot is the same split on the box factor before `k13`:
  `compTensorRightId_natural`, `blockUnitMerge_inv_natural_left`, `unitBlockMerge_natural_left`).
The front identity itself is `boxFrontSeven` (`SortBotLevelsBottomCutFront`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

section Helpers

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `⊗.map₂Iso` of a composite in the first factor is the composite of the `map₂Iso`s. -/
theorem map₂Iso_prod_trans_fst {X X' Y Y' : B} {a₁ a₂ a₃ : X ⟶ X'} (e₁ : a₁ ≅ a₂) (e₂ : a₂ ≅ a₃) (k : Y ⟶ Y') :
    (tensorFun B).map₂Iso (a := (X, Y)) (b := (X', Y')) (f := a₁ ×ₘ k) (g := a₃ ×ₘ k)
        (Iso.prod (C := X ⟶ X') (D := Y ⟶ Y') (e₁ ≪≫ e₂) (Iso.refl k)) =
      (tensorFun B).map₂Iso (a := (X, Y)) (b := (X', Y')) (f := a₁ ×ₘ k) (g := a₂ ×ₘ k)
          (Iso.prod (C := X ⟶ X') (D := Y ⟶ Y') e₁ (Iso.refl k)) ≪≫
        (tensorFun B).map₂Iso (a := (X, Y)) (b := (X', Y')) (f := a₂ ×ₘ k) (g := a₃ ×ₘ k)
          (Iso.prod (C := X ⟶ X') (D := Y ⟶ Y') e₂ (Iso.refl k)) := by
  ext
  simp only [PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.trans_hom, Iso.refl_hom, ← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext rfl (by simp)

/-- `blockUnitMerge_natural_left` in inverse form: a 2-cell on the box passes `blockUnitMerge⁻¹`. -/
theorem blockUnitMerge_inv_natural_left {X X' Y Y' : B} {f f' : X ⟶ X'} (φ : f ⟶ f') (g : Y ⟶ Y') :
    (blockUnitMerge f g).inv ≫ (tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 Y)) ▷ (𝟙 X' ⊗ₘ g) =
      (tensorFun B).map₂ (φ ×ₘ 𝟙 g) ≫ (blockUnitMerge f' g).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← blockUnitMerge_natural_left, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- `⊗.map₂` of a composite in the first factor, the second factor `k` fixed. -/
theorem map₂_comp_fst {X X' Y Y' : B} {a₁ a₂ a₃ : X ⟶ X'} (θ₁ : a₁ ⟶ a₂) (θ₂ : a₂ ⟶ a₃) (k : Y ⟶ Y') :
    (tensorFun B).map₂ ((θ₁ ≫ θ₂) ×ₘ 𝟙 k : (a₁ ×ₘ k) ⟶ (a₃ ×ₘ k)) =
      (tensorFun B).map₂ (θ₁ ×ₘ 𝟙 k : (a₁ ×ₘ k) ⟶ (a₂ ×ₘ k)) ≫ (tensorFun B).map₂ (θ₂ ×ₘ 𝟙 k : (a₂ ×ₘ k) ⟶ (a₃ ×ₘ k)) := by
  rw [← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext rfl (by simp)

/-- `⊗.map₂` of an inverse pair in the first factor cancels. -/
theorem map₂_inv_hom_fst {X X' Y Y' : B} {a₁ a₂ : X ⟶ X'} (e : a₁ ≅ a₂) (k : Y ⟶ Y') :
    (tensorFun B).map₂ (e.inv ×ₘ 𝟙 k : (a₂ ×ₘ k) ⟶ (a₁ ×ₘ k)) ≫ (tensorFun B).map₂ (e.hom ×ₘ 𝟙 k : (a₁ ×ₘ k) ⟶ (a₂ ×ₘ k)) = 𝟙 _ := by
  rw [← PrelaxFunctor.map₂_comp]
  have h : (e.inv ×ₘ 𝟙 k : (a₂ ×ₘ k) ⟶ (a₁ ×ₘ k)) ≫ (e.hom ×ₘ 𝟙 k : (a₁ ×ₘ k) ⟶ (a₂ ×ₘ k)) = 𝟙 _ := Prod.ext (by simp) (by simp)
  rw [h, PrelaxFunctor.map₂_id]

/-- `⊗.map₂` of an inverse pair in the first factor cancels (hom first). -/
theorem map₂_hom_inv_fst {X X' Y Y' : B} {a₁ a₂ : X ⟶ X'} (e : a₁ ≅ a₂) (k : Y ⟶ Y') :
    (tensorFun B).map₂ (e.hom ×ₘ 𝟙 k : (a₁ ×ₘ k) ⟶ (a₂ ×ₘ k)) ≫ (tensorFun B).map₂ (e.inv ×ₘ 𝟙 k : (a₂ ×ₘ k) ⟶ (a₁ ×ₘ k)) = 𝟙 _ :=
  map₂_inv_hom_fst e.symm k

/-- Two 2-cells of the first factor that compose to the identity give `⊗.map₂`s that cancel (the coherence of the first factor, `bicategory`). -/
theorem map₂_fst_cancel {X X' Y Y' : B} {a₁ a₂ : X ⟶ X'} {θ₁ : a₁ ⟶ a₂} {θ₂ : a₂ ⟶ a₁} (h : θ₁ ≫ θ₂ = 𝟙 a₁) (k : Y ⟶ Y') :
    (tensorFun B).map₂ (θ₁ ×ₘ 𝟙 k : (a₁ ×ₘ k) ⟶ (a₂ ×ₘ k)) ≫ (tensorFun B).map₂ (θ₂ ×ₘ 𝟙 k : (a₂ ×ₘ k) ⟶ (a₁ ×ₘ k)) = 𝟙 _ := by
  rw [← map₂_comp_fst, h]
  exact PrelaxFunctor.map₂_id _ _

/-- `⊗.map₂` respects an equation of the first factor. -/
theorem map₂_fst_congr {X X' Y Y' : B} {a₁ a₂ : X ⟶ X'} {θ₁ θ₂ : a₁ ⟶ a₂} (h : θ₁ = θ₂) (k : Y ⟶ Y') :
    (tensorFun B).map₂ (θ₁ ×ₘ 𝟙 k : (a₁ ×ₘ k) ⟶ (a₂ ×ₘ k)) = (tensorFun B).map₂ (θ₂ ×ₘ 𝟙 k : (a₁ ×ₘ k) ⟶ (a₂ ×ₘ k)) := by
  rw [h]

end Helpers

section Generic

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section Rot

variable (W : B) {X Y Z V : B}

set_option backward.isDefEq.respectTransparency false in
/-- Two rotation steps in the `h`-form compose. -/
theorem splitRight_rot_comp {w₀ w₁ w₂ : Word X Y} {θ₁ : w₀.eval ⟶ w₁.eval} {θ₂ : w₁.eval ⟶ w₂.eval}
    {θ₁' : wordR W w₀ ⟶ wordR W w₁} {θ₂' : wordR W w₁ ⟶ wordR W w₂}
    (h₁ : (tensorFun B).map₂ (θ₁ ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W w₁).hom = (splitRight W w₀).hom ≫ θ₁')
    (h₂ : (tensorFun B).map₂ (θ₂ ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W w₂).hom = (splitRight W w₁).hom ≫ θ₂') :
    (tensorFun B).map₂ ((θ₁ ≫ θ₂) ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W w₂).hom = (splitRight W w₀).hom ≫ θ₁' ≫ θ₂' := by
  rw [map₂_comp_fst, Category.assoc, h₂, ← Category.assoc, h₁, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The inverse rotation `w₁ ⊙ (w₂ ⊙ w₃) → (w₁ ⊙ w₂) ⊙ w₃` in the `h`-form (`splitRight_assoc` read backwards). -/
theorem splitRight_assoc_inv (w₁ : Word X Y) (w₂ : Word Y Z) (w₃ : Word Z V) :
    (tensorFun B).map₂ ((α_ w₁.eval w₂.eval w₃.eval).inv ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.comp w₁ w₂) w₃)).hom =
      (splitRight W (.comp w₁ (.comp w₂ w₃))).hom ≫ (α_ (wordR W w₁) (wordR W w₂) (wordR W w₃)).inv := by
  have h := splitRight_assoc W w₁ w₂ w₃
  have e : (splitRight W (.comp w₁ (.comp w₂ w₃))).hom =
      (tensorFun B).map₂ ((α_ w₁.eval w₂.eval w₃.eval).inv ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.comp w₁ w₂) w₃)).hom ≫
        (α_ (wordR W w₁) (wordR W w₂) (wordR W w₃)).hom := by
    rw [← h, ← Category.assoc, map₂_inv_hom_fst, Category.id_comp]
  rw [e, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The `h`-form read on the merges: `split(w₀)⁻¹ ; ⊗(θ) = θ' ; split(w₁)⁻¹`. -/
theorem splitRight_h_inv {w₀ w₁ : Word X Y} {θ : w₀.eval ⟶ w₁.eval} {θ' : wordR W w₀ ⟶ wordR W w₁}
    (h : (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W w₁).hom = (splitRight W w₀).hom ≫ θ') :
    (splitRight W w₀).inv ≫ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 W)) = θ' ≫ (splitRight W w₁).inv := by
  rw [Iso.eq_comp_inv, Category.assoc, h, Iso.inv_hom_id_assoc]

end Rot

section Tree7
variable {A₀ A₁ A₂ A₃ A₄ A₅ A₆ A₇ : B} (f₁ : A₀ ⟶ A₁) (f₂ : A₁ ⟶ A₂) (f₃ : A₂ ⟶ A₃) (f₄ : A₃ ⟶ A₄) (f₅ : A₄ ⟶ A₅) (f₆ : A₅ ⟶ A₆)
  (f₇ : A₆ ⟶ A₇) (W : B)

/-- The pair-word tree `f₁ ⊙ ((f₂ ⊙ (f₃ ⊙ (f₄ ⊙ (f₅ ⊙ f₆)))) ⊙ f₇)` (SB's `pairWord`: the five closing letters in the middle). -/
def wordPairShape : Word A₀ A₇ := (.comp (.of f₁) (.comp (.comp (.of f₂) (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.of f₆))))) (.of f₇)))

/-- The front/tail tree `(f₁ ⊙ (f₂ ⊙ f₃)) ⊙ (f₄ ⊙ (f₅ ⊙ (f₆ ⊙ f₇)))` (lv's front `F3'` and the four tail letters). -/
def wordFrontTail : Word A₀ A₇ := (.comp (.comp (.of f₁) (.comp (.of f₂) (.of f₃))) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇)))))

/-- The re-association of the seven letters from the pair-word tree to the front/tail tree. -/
abbrev treeReassoc : (wordPairShape f₁ f₂ f₃ f₄ f₅ f₆ f₇).eval ⟶ (wordFrontTail f₁ f₂ f₃ f₄ f₅ f₆ f₇).eval :=
  (f₁ ◁ ((α_ f₂ (f₃ ≫ (f₄ ≫ (f₅ ≫ f₆))) f₇).hom ≫ f₂ ◁ ((α_ f₃ (f₄ ≫ (f₅ ≫ f₆)) f₇).hom ≫ f₃ ◁ ((α_ f₄ (f₅ ≫ f₆) f₇).hom ≫ f₄ ◁ (α_ f₅ f₆ f₇).hom)))) ≫ (f₁ ◁ (α_ f₂ f₃ (f₄ ≫ (f₅ ≫ (f₆ ≫ f₇)))).inv) ≫ (α_ f₁ (f₂ ≫ f₃) (f₄ ≫ (f₅ ≫ (f₆ ≫ f₇)))).inv

/-- The same re-association of the seven factors `fᵢ ⊗ 1_W`. -/
abbrev treeReassocW : wordR W (wordPairShape f₁ f₂ f₃ f₄ f₅ f₆ f₇) ⟶ wordR W (wordFrontTail f₁ f₂ f₃ f₄ f₅ f₆ f₇) :=
  ((f₁ ⊗ₘ 𝟙 W) ◁ ((α_ (f₂ ⊗ₘ 𝟙 W) ((f₃ ⊗ₘ 𝟙 W) ≫ ((f₄ ⊗ₘ 𝟙 W) ≫ ((f₅ ⊗ₘ 𝟙 W) ≫ (f₆ ⊗ₘ 𝟙 W)))) (f₇ ⊗ₘ 𝟙 W)).hom ≫ (f₂ ⊗ₘ 𝟙 W) ◁ ((α_ (f₃ ⊗ₘ 𝟙 W) ((f₄ ⊗ₘ 𝟙 W) ≫ ((f₅ ⊗ₘ 𝟙 W) ≫ (f₆ ⊗ₘ 𝟙 W))) (f₇ ⊗ₘ 𝟙 W)).hom ≫ (f₃ ⊗ₘ 𝟙 W) ◁ ((α_ (f₄ ⊗ₘ 𝟙 W) ((f₅ ⊗ₘ 𝟙 W) ≫ (f₆ ⊗ₘ 𝟙 W)) (f₇ ⊗ₘ 𝟙 W)).hom ≫ (f₄ ⊗ₘ 𝟙 W) ◁ (α_ (f₅ ⊗ₘ 𝟙 W) (f₆ ⊗ₘ 𝟙 W) (f₇ ⊗ₘ 𝟙 W)).hom)))) ≫ ((f₁ ⊗ₘ 𝟙 W) ◁ (α_ (f₂ ⊗ₘ 𝟙 W) (f₃ ⊗ₘ 𝟙 W) ((f₄ ⊗ₘ 𝟙 W) ≫ ((f₅ ⊗ₘ 𝟙 W) ≫ ((f₆ ⊗ₘ 𝟙 W) ≫ (f₇ ⊗ₘ 𝟙 W))))).inv) ≫ (α_ (f₁ ⊗ₘ 𝟙 W) ((f₂ ⊗ₘ 𝟙 W) ≫ (f₃ ⊗ₘ 𝟙 W)) ((f₄ ⊗ₘ 𝟙 W) ≫ ((f₅ ⊗ₘ 𝟙 W) ≫ ((f₆ ⊗ₘ 𝟙 W) ≫ (f₇ ⊗ₘ 𝟙 W))))).inv

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The split along the pair-word tree against the split along the front/tail tree: they differ by the re-association of the seven letters inside
the slot `(−) ⊗ 1_W` and the re-association of the seven factors outside (six rotations: `splitRight_assoc` under `splitRight_whiskerLeft`). -/
theorem splitRight_pairShape_frontTail :
    (tensorFun B).map₂ (treeReassoc f₁ f₂ f₃ f₄ f₅ f₆ f₇ ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (wordFrontTail f₁ f₂ f₃ f₄ f₅ f₆ f₇)).hom =
      (splitRight W (wordPairShape f₁ f₂ f₃ f₄ f₅ f₆ f₇)).hom ≫ treeReassocW f₁ f₂ f₃ f₄ f₅ f₆ f₇ W := by
  have H5 : (tensorFun B).map₂ ((α_ f₅ f₆ f₇).hom ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.of f₅) (.comp (.of f₆) (.of f₇)))).hom = (splitRight W (.comp (.comp (.of f₅) (.of f₆)) (.of f₇))).hom ≫ (α_ (f₅ ⊗ₘ 𝟙 W) (f₆ ⊗ₘ 𝟙 W) (f₇ ⊗ₘ 𝟙 W)).hom := splitRight_assoc W (.of f₅) (.of f₆) (.of f₇)
  have H4 : (tensorFun B).map₂ (((α_ f₄ (f₅ ≫ f₆) f₇).hom ≫ f₄ ◁ (α_ f₅ f₆ f₇).hom) ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇))))).hom = (splitRight W (.comp (.comp (.of f₄) (.comp (.of f₅) (.of f₆))) (.of f₇))).hom ≫ ((α_ (f₄ ⊗ₘ 𝟙 W) ((f₅ ⊗ₘ 𝟙 W) ≫ (f₆ ⊗ₘ 𝟙 W)) (f₇ ⊗ₘ 𝟙 W)).hom ≫ (f₄ ⊗ₘ 𝟙 W) ◁ (α_ (f₅ ⊗ₘ 𝟙 W) (f₆ ⊗ₘ 𝟙 W) (f₇ ⊗ₘ 𝟙 W)).hom) := by
    have ha : (tensorFun B).map₂ ((α_ f₄ (f₅ ≫ f₆) f₇).hom ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.of f₄) (.comp (.comp (.of f₅) (.of f₆)) (.of f₇)))).hom = (splitRight W (.comp (.comp (.of f₄) (.comp (.of f₅) (.of f₆))) (.of f₇))).hom ≫ (α_ (f₄ ⊗ₘ 𝟙 W) ((f₅ ⊗ₘ 𝟙 W) ≫ (f₆ ⊗ₘ 𝟙 W)) (f₇ ⊗ₘ 𝟙 W)).hom :=
      splitRight_assoc W (.of f₄) (.comp (.of f₅) (.of f₆)) (.of f₇)
    have hw : (tensorFun B).map₂ ((f₄ ◁ (α_ f₅ f₆ f₇).hom) ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇))))).hom = (splitRight W (.comp (.of f₄) (.comp (.comp (.of f₅) (.of f₆)) (.of f₇)))).hom ≫ (f₄ ⊗ₘ 𝟙 W) ◁ (α_ (f₅ ⊗ₘ 𝟙 W) (f₆ ⊗ₘ 𝟙 W) (f₇ ⊗ₘ 𝟙 W)).hom :=
      splitRight_whiskerLeft W (.of f₄) (w₂ := (.comp (.comp (.of f₅) (.of f₆)) (.of f₇))) (w₂' := (.comp (.of f₅) (.comp (.of f₆) (.of f₇)))) (α_ f₅ f₆ f₇).hom (α_ (f₅ ⊗ₘ 𝟙 W) (f₆ ⊗ₘ 𝟙 W) (f₇ ⊗ₘ 𝟙 W)).hom H5
    exact splitRight_rot_comp W (w₀ := (.comp (.comp (.of f₄) (.comp (.of f₅) (.of f₆))) (.of f₇))) (w₁ := (.comp (.of f₄) (.comp (.comp (.of f₅) (.of f₆)) (.of f₇)))) (w₂ := (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇))))) ha hw
  have H3 : (tensorFun B).map₂ (((α_ f₃ (f₄ ≫ (f₅ ≫ f₆)) f₇).hom ≫ f₃ ◁ ((α_ f₄ (f₅ ≫ f₆) f₇).hom ≫ f₄ ◁ (α_ f₅ f₆ f₇).hom)) ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇)))))).hom = (splitRight W (.comp (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.of f₆)))) (.of f₇))).hom ≫ ((α_ (f₃ ⊗ₘ 𝟙 W) ((f₄ ⊗ₘ 𝟙 W) ≫ ((f₅ ⊗ₘ 𝟙 W) ≫ (f₆ ⊗ₘ 𝟙 W))) (f₇ ⊗ₘ 𝟙 W)).hom ≫ (f₃ ⊗ₘ 𝟙 W) ◁ ((α_ (f₄ ⊗ₘ 𝟙 W) ((f₅ ⊗ₘ 𝟙 W) ≫ (f₆ ⊗ₘ 𝟙 W)) (f₇ ⊗ₘ 𝟙 W)).hom ≫ (f₄ ⊗ₘ 𝟙 W) ◁ (α_ (f₅ ⊗ₘ 𝟙 W) (f₆ ⊗ₘ 𝟙 W) (f₇ ⊗ₘ 𝟙 W)).hom)) := by
    have ha : (tensorFun B).map₂ ((α_ f₃ (f₄ ≫ (f₅ ≫ f₆)) f₇).hom ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.of f₃) (.comp (.comp (.of f₄) (.comp (.of f₅) (.of f₆))) (.of f₇)))).hom = (splitRight W (.comp (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.of f₆)))) (.of f₇))).hom ≫ (α_ (f₃ ⊗ₘ 𝟙 W) ((f₄ ⊗ₘ 𝟙 W) ≫ ((f₅ ⊗ₘ 𝟙 W) ≫ (f₆ ⊗ₘ 𝟙 W))) (f₇ ⊗ₘ 𝟙 W)).hom :=
      splitRight_assoc W (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.of f₆))) (.of f₇)
    have hw : (tensorFun B).map₂ ((f₃ ◁ ((α_ f₄ (f₅ ≫ f₆) f₇).hom ≫ f₄ ◁ (α_ f₅ f₆ f₇).hom)) ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇)))))).hom = (splitRight W (.comp (.of f₃) (.comp (.comp (.of f₄) (.comp (.of f₅) (.of f₆))) (.of f₇)))).hom ≫ (f₃ ⊗ₘ 𝟙 W) ◁ ((α_ (f₄ ⊗ₘ 𝟙 W) ((f₅ ⊗ₘ 𝟙 W) ≫ (f₆ ⊗ₘ 𝟙 W)) (f₇ ⊗ₘ 𝟙 W)).hom ≫ (f₄ ⊗ₘ 𝟙 W) ◁ (α_ (f₅ ⊗ₘ 𝟙 W) (f₆ ⊗ₘ 𝟙 W) (f₇ ⊗ₘ 𝟙 W)).hom) :=
      splitRight_whiskerLeft W (.of f₃) (w₂ := (.comp (.comp (.of f₄) (.comp (.of f₅) (.of f₆))) (.of f₇))) (w₂' := (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇))))) ((α_ f₄ (f₅ ≫ f₆) f₇).hom ≫ f₄ ◁ (α_ f₅ f₆ f₇).hom) ((α_ (f₄ ⊗ₘ 𝟙 W) ((f₅ ⊗ₘ 𝟙 W) ≫ (f₆ ⊗ₘ 𝟙 W)) (f₇ ⊗ₘ 𝟙 W)).hom ≫ (f₄ ⊗ₘ 𝟙 W) ◁ (α_ (f₅ ⊗ₘ 𝟙 W) (f₆ ⊗ₘ 𝟙 W) (f₇ ⊗ₘ 𝟙 W)).hom) H4
    exact splitRight_rot_comp W (w₀ := (.comp (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.of f₆)))) (.of f₇))) (w₁ := (.comp (.of f₃) (.comp (.comp (.of f₄) (.comp (.of f₅) (.of f₆))) (.of f₇)))) (w₂ := (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇)))))) ha hw
  have H2 : (tensorFun B).map₂ (((α_ f₂ (f₃ ≫ (f₄ ≫ (f₅ ≫ f₆))) f₇).hom ≫ f₂ ◁ ((α_ f₃ (f₄ ≫ (f₅ ≫ f₆)) f₇).hom ≫ f₃ ◁ ((α_ f₄ (f₅ ≫ f₆) f₇).hom ≫ f₄ ◁ (α_ f₅ f₆ f₇).hom))) ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.of f₂) (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇))))))).hom = (splitRight W (.comp (.comp (.of f₂) (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.of f₆))))) (.of f₇))).hom ≫ ((α_ (f₂ ⊗ₘ 𝟙 W) ((f₃ ⊗ₘ 𝟙 W) ≫ ((f₄ ⊗ₘ 𝟙 W) ≫ ((f₅ ⊗ₘ 𝟙 W) ≫ (f₆ ⊗ₘ 𝟙 W)))) (f₇ ⊗ₘ 𝟙 W)).hom ≫ (f₂ ⊗ₘ 𝟙 W) ◁ ((α_ (f₃ ⊗ₘ 𝟙 W) ((f₄ ⊗ₘ 𝟙 W) ≫ ((f₅ ⊗ₘ 𝟙 W) ≫ (f₆ ⊗ₘ 𝟙 W))) (f₇ ⊗ₘ 𝟙 W)).hom ≫ (f₃ ⊗ₘ 𝟙 W) ◁ ((α_ (f₄ ⊗ₘ 𝟙 W) ((f₅ ⊗ₘ 𝟙 W) ≫ (f₆ ⊗ₘ 𝟙 W)) (f₇ ⊗ₘ 𝟙 W)).hom ≫ (f₄ ⊗ₘ 𝟙 W) ◁ (α_ (f₅ ⊗ₘ 𝟙 W) (f₆ ⊗ₘ 𝟙 W) (f₇ ⊗ₘ 𝟙 W)).hom))) := by
    have ha : (tensorFun B).map₂ ((α_ f₂ (f₃ ≫ (f₄ ≫ (f₅ ≫ f₆))) f₇).hom ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.of f₂) (.comp (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.of f₆)))) (.of f₇)))).hom = (splitRight W (.comp (.comp (.of f₂) (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.of f₆))))) (.of f₇))).hom ≫ (α_ (f₂ ⊗ₘ 𝟙 W) ((f₃ ⊗ₘ 𝟙 W) ≫ ((f₄ ⊗ₘ 𝟙 W) ≫ ((f₅ ⊗ₘ 𝟙 W) ≫ (f₆ ⊗ₘ 𝟙 W)))) (f₇ ⊗ₘ 𝟙 W)).hom :=
      splitRight_assoc W (.of f₂) (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.of f₆)))) (.of f₇)
    have hw : (tensorFun B).map₂ ((f₂ ◁ ((α_ f₃ (f₄ ≫ (f₅ ≫ f₆)) f₇).hom ≫ f₃ ◁ ((α_ f₄ (f₅ ≫ f₆) f₇).hom ≫ f₄ ◁ (α_ f₅ f₆ f₇).hom))) ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.of f₂) (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇))))))).hom = (splitRight W (.comp (.of f₂) (.comp (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.of f₆)))) (.of f₇)))).hom ≫ (f₂ ⊗ₘ 𝟙 W) ◁ ((α_ (f₃ ⊗ₘ 𝟙 W) ((f₄ ⊗ₘ 𝟙 W) ≫ ((f₅ ⊗ₘ 𝟙 W) ≫ (f₆ ⊗ₘ 𝟙 W))) (f₇ ⊗ₘ 𝟙 W)).hom ≫ (f₃ ⊗ₘ 𝟙 W) ◁ ((α_ (f₄ ⊗ₘ 𝟙 W) ((f₅ ⊗ₘ 𝟙 W) ≫ (f₆ ⊗ₘ 𝟙 W)) (f₇ ⊗ₘ 𝟙 W)).hom ≫ (f₄ ⊗ₘ 𝟙 W) ◁ (α_ (f₅ ⊗ₘ 𝟙 W) (f₆ ⊗ₘ 𝟙 W) (f₇ ⊗ₘ 𝟙 W)).hom)) :=
      splitRight_whiskerLeft W (.of f₂) (w₂ := (.comp (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.of f₆)))) (.of f₇))) (w₂' := (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇)))))) ((α_ f₃ (f₄ ≫ (f₅ ≫ f₆)) f₇).hom ≫ f₃ ◁ ((α_ f₄ (f₅ ≫ f₆) f₇).hom ≫ f₄ ◁ (α_ f₅ f₆ f₇).hom)) ((α_ (f₃ ⊗ₘ 𝟙 W) ((f₄ ⊗ₘ 𝟙 W) ≫ ((f₅ ⊗ₘ 𝟙 W) ≫ (f₆ ⊗ₘ 𝟙 W))) (f₇ ⊗ₘ 𝟙 W)).hom ≫ (f₃ ⊗ₘ 𝟙 W) ◁ ((α_ (f₄ ⊗ₘ 𝟙 W) ((f₅ ⊗ₘ 𝟙 W) ≫ (f₆ ⊗ₘ 𝟙 W)) (f₇ ⊗ₘ 𝟙 W)).hom ≫ (f₄ ⊗ₘ 𝟙 W) ◁ (α_ (f₅ ⊗ₘ 𝟙 W) (f₆ ⊗ₘ 𝟙 W) (f₇ ⊗ₘ 𝟙 W)).hom)) H3
    exact splitRight_rot_comp W (w₀ := (.comp (.comp (.of f₂) (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.of f₆))))) (.of f₇))) (w₁ := (.comp (.of f₂) (.comp (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.of f₆)))) (.of f₇)))) (w₂ := (.comp (.of f₂) (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇))))))) ha hw
  have HA : (tensorFun B).map₂ ((f₁ ◁ ((α_ f₂ (f₃ ≫ (f₄ ≫ (f₅ ≫ f₆))) f₇).hom ≫ f₂ ◁ ((α_ f₃ (f₄ ≫ (f₅ ≫ f₆)) f₇).hom ≫ f₃ ◁ ((α_ f₄ (f₅ ≫ f₆) f₇).hom ≫ f₄ ◁ (α_ f₅ f₆ f₇).hom)))) ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.of f₁) (.comp (.of f₂) (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇)))))))).hom = (splitRight W (.comp (.of f₁) (.comp (.comp (.of f₂) (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.of f₆))))) (.of f₇)))).hom ≫ ((f₁ ⊗ₘ 𝟙 W) ◁ ((α_ (f₂ ⊗ₘ 𝟙 W) ((f₃ ⊗ₘ 𝟙 W) ≫ ((f₄ ⊗ₘ 𝟙 W) ≫ ((f₅ ⊗ₘ 𝟙 W) ≫ (f₆ ⊗ₘ 𝟙 W)))) (f₇ ⊗ₘ 𝟙 W)).hom ≫ (f₂ ⊗ₘ 𝟙 W) ◁ ((α_ (f₃ ⊗ₘ 𝟙 W) ((f₄ ⊗ₘ 𝟙 W) ≫ ((f₅ ⊗ₘ 𝟙 W) ≫ (f₆ ⊗ₘ 𝟙 W))) (f₇ ⊗ₘ 𝟙 W)).hom ≫ (f₃ ⊗ₘ 𝟙 W) ◁ ((α_ (f₄ ⊗ₘ 𝟙 W) ((f₅ ⊗ₘ 𝟙 W) ≫ (f₆ ⊗ₘ 𝟙 W)) (f₇ ⊗ₘ 𝟙 W)).hom ≫ (f₄ ⊗ₘ 𝟙 W) ◁ (α_ (f₅ ⊗ₘ 𝟙 W) (f₆ ⊗ₘ 𝟙 W) (f₇ ⊗ₘ 𝟙 W)).hom)))) :=
    splitRight_whiskerLeft W (.of f₁) (w₂ := (.comp (.comp (.of f₂) (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.of f₆))))) (.of f₇))) (w₂' := (.comp (.of f₂) (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇))))))) ((α_ f₂ (f₃ ≫ (f₄ ≫ (f₅ ≫ f₆))) f₇).hom ≫ f₂ ◁ ((α_ f₃ (f₄ ≫ (f₅ ≫ f₆)) f₇).hom ≫ f₃ ◁ ((α_ f₄ (f₅ ≫ f₆) f₇).hom ≫ f₄ ◁ (α_ f₅ f₆ f₇).hom))) ((α_ (f₂ ⊗ₘ 𝟙 W) ((f₃ ⊗ₘ 𝟙 W) ≫ ((f₄ ⊗ₘ 𝟙 W) ≫ ((f₅ ⊗ₘ 𝟙 W) ≫ (f₆ ⊗ₘ 𝟙 W)))) (f₇ ⊗ₘ 𝟙 W)).hom ≫ (f₂ ⊗ₘ 𝟙 W) ◁ ((α_ (f₃ ⊗ₘ 𝟙 W) ((f₄ ⊗ₘ 𝟙 W) ≫ ((f₅ ⊗ₘ 𝟙 W) ≫ (f₆ ⊗ₘ 𝟙 W))) (f₇ ⊗ₘ 𝟙 W)).hom ≫ (f₃ ⊗ₘ 𝟙 W) ◁ ((α_ (f₄ ⊗ₘ 𝟙 W) ((f₅ ⊗ₘ 𝟙 W) ≫ (f₆ ⊗ₘ 𝟙 W)) (f₇ ⊗ₘ 𝟙 W)).hom ≫ (f₄ ⊗ₘ 𝟙 W) ◁ (α_ (f₅ ⊗ₘ 𝟙 W) (f₆ ⊗ₘ 𝟙 W) (f₇ ⊗ₘ 𝟙 W)).hom))) H2
  have HB1 : (tensorFun B).map₂ ((f₁ ◁ (α_ f₂ f₃ (f₄ ≫ (f₅ ≫ (f₆ ≫ f₇)))).inv) ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.of f₁) (.comp (.comp (.of f₂) (.of f₃)) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇))))))).hom = (splitRight W (.comp (.of f₁) (.comp (.of f₂) (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇)))))))).hom ≫ ((f₁ ⊗ₘ 𝟙 W) ◁ (α_ (f₂ ⊗ₘ 𝟙 W) (f₃ ⊗ₘ 𝟙 W) ((f₄ ⊗ₘ 𝟙 W) ≫ ((f₅ ⊗ₘ 𝟙 W) ≫ ((f₆ ⊗ₘ 𝟙 W) ≫ (f₇ ⊗ₘ 𝟙 W))))).inv) :=
    splitRight_whiskerLeft W (.of f₁) (w₂ := (.comp (.of f₂) (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇))))))) (w₂' := (.comp (.comp (.of f₂) (.of f₃)) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇)))))) (α_ f₂ f₃ (f₄ ≫ (f₅ ≫ (f₆ ≫ f₇)))).inv
      (α_ (f₂ ⊗ₘ 𝟙 W) (f₃ ⊗ₘ 𝟙 W) ((f₄ ⊗ₘ 𝟙 W) ≫ ((f₅ ⊗ₘ 𝟙 W) ≫ ((f₆ ⊗ₘ 𝟙 W) ≫ (f₇ ⊗ₘ 𝟙 W))))).inv (splitRight_assoc_inv W (.of f₂) (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇)))))
  have HB2 : (tensorFun B).map₂ ((α_ f₁ (f₂ ≫ f₃) (f₄ ≫ (f₅ ≫ (f₆ ≫ f₇)))).inv ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.comp (.of f₁) (.comp (.of f₂) (.of f₃))) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇)))))).hom = (splitRight W (.comp (.of f₁) (.comp (.comp (.of f₂) (.of f₃)) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇))))))).hom ≫ (α_ (f₁ ⊗ₘ 𝟙 W) ((f₂ ⊗ₘ 𝟙 W) ≫ (f₃ ⊗ₘ 𝟙 W)) ((f₄ ⊗ₘ 𝟙 W) ≫ ((f₅ ⊗ₘ 𝟙 W) ≫ ((f₆ ⊗ₘ 𝟙 W) ≫ (f₇ ⊗ₘ 𝟙 W))))).inv := splitRight_assoc_inv W (.of f₁) (.comp (.of f₂) (.of f₃)) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇))))
  show (tensorFun B).map₂ (((f₁ ◁ ((α_ f₂ (f₃ ≫ (f₄ ≫ (f₅ ≫ f₆))) f₇).hom ≫ f₂ ◁ ((α_ f₃ (f₄ ≫ (f₅ ≫ f₆)) f₇).hom ≫ f₃ ◁ ((α_ f₄ (f₅ ≫ f₆) f₇).hom ≫ f₄ ◁ (α_ f₅ f₆ f₇).hom)))) ≫ (f₁ ◁ (α_ f₂ f₃ (f₄ ≫ (f₅ ≫ (f₆ ≫ f₇)))).inv) ≫ (α_ f₁ (f₂ ≫ f₃) (f₄ ≫ (f₅ ≫ (f₆ ≫ f₇)))).inv) ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.comp (.of f₁) (.comp (.of f₂) (.of f₃))) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇)))))).hom = (splitRight W (.comp (.of f₁) (.comp (.comp (.of f₂) (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.of f₆))))) (.of f₇)))).hom ≫ ((f₁ ⊗ₘ 𝟙 W) ◁ ((α_ (f₂ ⊗ₘ 𝟙 W) ((f₃ ⊗ₘ 𝟙 W) ≫ ((f₄ ⊗ₘ 𝟙 W) ≫ ((f₅ ⊗ₘ 𝟙 W) ≫ (f₆ ⊗ₘ 𝟙 W)))) (f₇ ⊗ₘ 𝟙 W)).hom ≫ (f₂ ⊗ₘ 𝟙 W) ◁ ((α_ (f₃ ⊗ₘ 𝟙 W) ((f₄ ⊗ₘ 𝟙 W) ≫ ((f₅ ⊗ₘ 𝟙 W) ≫ (f₆ ⊗ₘ 𝟙 W))) (f₇ ⊗ₘ 𝟙 W)).hom ≫ (f₃ ⊗ₘ 𝟙 W) ◁ ((α_ (f₄ ⊗ₘ 𝟙 W) ((f₅ ⊗ₘ 𝟙 W) ≫ (f₆ ⊗ₘ 𝟙 W)) (f₇ ⊗ₘ 𝟙 W)).hom ≫ (f₄ ⊗ₘ 𝟙 W) ◁ (α_ (f₅ ⊗ₘ 𝟙 W) (f₆ ⊗ₘ 𝟙 W) (f₇ ⊗ₘ 𝟙 W)).hom)))) ≫ ((f₁ ⊗ₘ 𝟙 W) ◁ (α_ (f₂ ⊗ₘ 𝟙 W) (f₃ ⊗ₘ 𝟙 W) ((f₄ ⊗ₘ 𝟙 W) ≫ ((f₅ ⊗ₘ 𝟙 W) ≫ ((f₆ ⊗ₘ 𝟙 W) ≫ (f₇ ⊗ₘ 𝟙 W))))).inv) ≫ (α_ (f₁ ⊗ₘ 𝟙 W) ((f₂ ⊗ₘ 𝟙 W) ≫ (f₃ ⊗ₘ 𝟙 W)) ((f₄ ⊗ₘ 𝟙 W) ≫ ((f₅ ⊗ₘ 𝟙 W) ≫ ((f₆ ⊗ₘ 𝟙 W) ≫ (f₇ ⊗ₘ 𝟙 W))))).inv
  exact splitRight_rot_comp W (w₀ := (.comp (.of f₁) (.comp (.comp (.of f₂) (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.of f₆))))) (.of f₇)))) (w₁ := (.comp (.of f₁) (.comp (.of f₂) (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇)))))))) (w₂ := (.comp (.comp (.of f₁) (.comp (.of f₂) (.of f₃))) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇)))))) HA (splitRight_rot_comp W (w₀ := (.comp (.of f₁) (.comp (.of f₂) (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇)))))))) (w₁ := (.comp (.of f₁) (.comp (.comp (.of f₂) (.of f₃)) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇))))))) (w₂ := (.comp (.comp (.of f₁) (.comp (.of f₂) (.of f₃))) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇)))))) HB1 HB2)

/-- `splitRight_pairShape_frontTail` read on the merges: the merge along the pair-word tree followed by the re-association in the slot is the
re-association of the factors followed by the merge along the front/tail tree. -/
theorem splitRight_pairShape_frontTail_inv :
    (splitRight W (wordPairShape f₁ f₂ f₃ f₄ f₅ f₆ f₇)).inv ≫ (tensorFun B).map₂ (treeReassoc f₁ f₂ f₃ f₄ f₅ f₆ f₇ ×ₘ 𝟙 (𝟙 W)) =
      treeReassocW f₁ f₂ f₃ f₄ f₅ f₆ f₇ W ≫ (splitRight W (wordFrontTail f₁ f₂ f₃ f₄ f₅ f₆ f₇)).inv :=
  splitRight_h_inv W (w₀ := wordPairShape f₁ f₂ f₃ f₄ f₅ f₆ f₇) (w₁ := wordFrontTail f₁ f₂ f₃ f₄ f₅ f₆ f₇)
    (splitRight_pairShape_frontTail f₁ f₂ f₃ f₄ f₅ f₆ f₇ W)

/-- `splitRight` along the front/tail tree, as the explicit tensorators: the root, the two of the front, the three of the tail. -/
theorem splitRight_frontTail_eq :
    splitRight W (wordFrontTail f₁ f₂ f₃ f₄ f₅ f₆ f₇) =
      (tensorRightComp (f₁ ≫ f₂ ≫ f₃) (f₄ ≫ f₅ ≫ f₆ ≫ f₇) W).symm ≪≫
        whiskerRightIso ((tensorRightComp f₁ (f₂ ≫ f₃) W).symm ≪≫ whiskerLeftIso (f₁ ⊗ₘ 𝟙 W) (tensorRightComp f₂ f₃ W).symm)
          ((f₄ ≫ f₅ ≫ f₆ ≫ f₇) ⊗ₘ 𝟙 W) ≪≫
        whiskerLeftIso ((f₁ ⊗ₘ 𝟙 W) ≫ (f₂ ⊗ₘ 𝟙 W) ≫ (f₃ ⊗ₘ 𝟙 W))
          ((tensorRightComp f₄ (f₅ ≫ f₆ ≫ f₇) W).symm ≪≫
            whiskerLeftIso (f₄ ⊗ₘ 𝟙 W) ((tensorRightComp f₅ (f₆ ≫ f₇) W).symm ≪≫ whiskerLeftIso (f₅ ⊗ₘ 𝟙 W) (tensorRightComp f₆ f₇ W).symm)) := by
  ext
  simp only [wordFrontTail, splitRight_comp_hom, splitRight_of, wordR_of, wordR_comp, Word.eval_comp, Word.eval_of, Iso.refl_hom,
    Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, id_whiskerRight, whiskerLeft_id, Category.id_comp,
    Category.comp_id]

end Tree7

end Generic

end Cattrace.MonoidalBicategory

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)


/-- `splitRight (S ⊗ R')` along the pair word of the letters at `S'` (the merge at `S ⊗ R'` of the seven `S'`-letters, inverted), boundary written out. -/
abbrev splitRightSR7 :
    (((N ⊗ₘ 𝟙 dS.dual) ≫ (triFive dS.dual dP ≫ (Q ⊗ₘ 𝟙 dS.dual))) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≅
      ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ (triFiveRR dS.dual (S ⊗ dR.dual) dP ≫ ((Q ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) :=
  splitRight (S ⊗ dR.dual) ((pairWord dP N Q).map (tensorRight dS.dual))

set_option backward.isDefEq.respectTransparency false in
/-- SB's `splitPairRR` (the split along the composite pseudofunctor `(− ⊗ 1_{S'}) ⊗ 1_{S⊗R'}`) is the split at `S'` inside the slot followed by the split
at `S ⊗ R'` of the `S'`-letters (`wordSplitIso_comp_pseudofunctor`; `wordSplitComp` is the identity on a concrete word). `Pseudofunctor.comp` is not
reducible, so the two spellings of its objects meet here; Mathlib's remedy `backward.isDefEq.respectTransparency false` (as in the kit's own proof). -/
theorem splitPairRR_hom_eq_comp :
    (splitPairRR dS.dual (S ⊗ dR.dual) dP N Q).hom =
      (tensorFun B).map₂ ((splitPairW dS.dual dP N Q).hom ×ₘ 𝟙 (𝟙 (S ⊗ dR.dual)) :
          ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) ×ₘ 𝟙 (S ⊗ dR.dual) ⟶ ((N ⊗ₘ 𝟙 dS.dual) ≫ (triFive dS.dual dP ≫ (Q ⊗ₘ 𝟙 dS.dual))) ×ₘ 𝟙 (S ⊗ dR.dual)) ≫
        (splitRightSR7 dR dS dP N Q).hom := by
  have h := congrArg Iso.hom (wordSplitIso_comp_pseudofunctor (tensorRight dS.dual) (tensorRight (S ⊗ dR.dual)) (pairWord dP N Q))
  have hc : (wordSplitComp (tensorRight dS.dual) (tensorRight (S ⊗ dR.dual)) (pairWord dP N Q)).inv = 𝟙 _ := by
    simp [pairWord, triangleWord]
  simp only [Iso.trans_hom, Iso.symm_hom, hc, Category.comp_id, PrelaxFunctor.map₂Iso_hom, tensorRight_map₂] at h
  exact h

/-- The merge of the seven letters (`splitPairRR⁻¹`) followed by the split `w1` in the slot `(−) ⊗ 1_{S⊗R'}` is the merge at `S ⊗ R'` of the
seven letters at `S'` followed by SB's flattening `flatPair` (the re-association of the word) in the slot. -/
theorem merge7_w1 :
    (splitPairRR dS.dual (S ⊗ dR.dual) dP N Q).inv ≫
        (tensorFun B).map₂ ((w1 dS dP N Q).hom ×ₘ 𝟙 (𝟙 (S ⊗ dR.dual)) :
          ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) ×ₘ 𝟙 (S ⊗ dR.dual) ⟶ ((N ⊗ₘ 𝟙 dS.dual) ≫ ((lunitInv P) ⊗ₘ 𝟙 dS.dual) ≫ ((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dS.dual) ≫ ((assoc P dP.dual P) ⊗ₘ 𝟙 dS.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ≫ ((runit P) ⊗ₘ 𝟙 dS.dual) ≫ (Q ⊗ₘ 𝟙 dS.dual)) ×ₘ 𝟙 (S ⊗ dR.dual)) =
      (splitRightSR7 dR dS dP N Q).inv ≫
        (tensorFun B).map₂ (flatPair dS.dual dP N Q ×ₘ 𝟙 (𝟙 (S ⊗ dR.dual)) :
          ((N ⊗ₘ 𝟙 dS.dual) ≫ (triFive dS.dual dP ≫ (Q ⊗ₘ 𝟙 dS.dual))) ×ₘ 𝟙 (S ⊗ dR.dual) ⟶ ((N ⊗ₘ 𝟙 dS.dual) ≫ ((lunitInv P) ⊗ₘ 𝟙 dS.dual) ≫ ((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dS.dual) ≫ ((assoc P dP.dual P) ⊗ₘ 𝟙 dS.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ≫ ((runit P) ⊗ₘ 𝟙 dS.dual) ≫ (Q ⊗ₘ 𝟙 dS.dual)) ×ₘ 𝟙 (S ⊗ dR.dual)) := by
  have hinv : (splitPairRR dS.dual (S ⊗ dR.dual) dP N Q).inv =
      (splitRightSR7 dR dS dP N Q).inv ≫
        (tensorFun B).map₂ ((splitPairW dS.dual dP N Q).inv ×ₘ 𝟙 (𝟙 (S ⊗ dR.dual)) :
          ((N ⊗ₘ 𝟙 dS.dual) ≫ (triFive dS.dual dP ≫ (Q ⊗ₘ 𝟙 dS.dual))) ×ₘ 𝟙 (S ⊗ dR.dual) ⟶ ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) ×ₘ 𝟙 (S ⊗ dR.dual)) := by
    apply Iso.inv_ext
    rw [splitPairRR_hom_eq_comp, Category.assoc, Iso.hom_inv_id_assoc, map₂_hom_inv_fst]
  rw [hinv, Category.assoc, w1_eq_w1Gen, w1Gen_hom_eq, map₂_comp_fst, ← Category.assoc ((tensorFun B).map₂ _) ((tensorFun B).map₂ _),
    map₂_inv_hom_fst, Category.id_comp]

set_option maxHeartbeats 1600000 in
/-- The split `w1` of the box inside the slot `(−) ⊗ C'_R` is the same split on the box factor `G ⊗ 1_{S'}` before `k13`: through
`compTensorRightId` (`compTensorRightId_natural`), `blockUnitMerge⁻¹` (`blockUnitMerge_inv_natural_left`) and `k13` (`unitBlockMerge_natural_left`). -/
theorem w1_transport :
    𝟙 (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ (((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((unitBlockMerge ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom)) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((blockUnitMerge ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).inv)) ⊗≫
      lunitInv (unitObj B) ◁ ((compTensorRightId dR.coev dS.coev ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual)).hom ▷ (𝟙 (R ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ⊗≫
      lunitInv (unitObj B) ◁ ((tensorFun B).map₂ ((dS.coev ◁ (w1 dS dP N Q).hom) ×ₘ 𝟙 dR.coev) ▷ (𝟙 (R ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ⊗≫
      𝟙 (lunitInv (unitObj B) ≫ ((dS.coev ≫ (N ⊗ₘ 𝟙 dS.dual) ≫ ((lunitInv P) ⊗ₘ 𝟙 dS.dual) ≫ ((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dS.dual) ≫ ((assoc P dP.dual P) ⊗ₘ 𝟙 dS.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ≫ ((runit P) ⊗ₘ 𝟙 dS.dual) ≫ (Q ⊗ₘ 𝟙 dS.dual)) ⊗ₘ dR.coev) ≫ (𝟙 (R ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) =
    𝟙 (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ (((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((tensorFun B).map₂ ((w1 dS dP N Q).hom ×ₘ 𝟙 (𝟙 (S ⊗ dR.dual)))))) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((unitBlockMerge ((N ⊗ₘ 𝟙 dS.dual) ≫ ((lunitInv P) ⊗ₘ 𝟙 dS.dual) ≫ ((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dS.dual) ≫ ((assoc P dP.dual P) ⊗ₘ 𝟙 dS.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ≫ ((runit P) ⊗ₘ 𝟙 dS.dual) ≫ (Q ⊗ₘ 𝟙 dS.dual)) (M ⊗ₘ 𝟙 dR.dual)).hom)) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((blockUnitMerge ((N ⊗ₘ 𝟙 dS.dual) ≫ ((lunitInv P) ⊗ₘ 𝟙 dS.dual) ≫ ((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dS.dual) ≫ ((assoc P dP.dual P) ⊗ₘ 𝟙 dS.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ≫ ((runit P) ⊗ₘ 𝟙 dS.dual) ≫ (Q ⊗ₘ 𝟙 dS.dual)) (M ⊗ₘ 𝟙 dR.dual)).inv)) ⊗≫
      lunitInv (unitObj B) ◁ ((compTensorRightId dR.coev dS.coev ((N ⊗ₘ 𝟙 dS.dual) ≫ ((lunitInv P) ⊗ₘ 𝟙 dS.dual) ≫ ((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dS.dual) ≫ ((assoc P dP.dual P) ⊗ₘ 𝟙 dS.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ≫ ((runit P) ⊗ₘ 𝟙 dS.dual) ≫ (Q ⊗ₘ 𝟙 dS.dual))).hom ▷ (𝟙 (R ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ⊗≫
      𝟙 (lunitInv (unitObj B) ≫ ((dS.coev ≫ (N ⊗ₘ 𝟙 dS.dual) ≫ ((lunitInv P) ⊗ₘ 𝟙 dS.dual) ≫ ((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dS.dual) ≫ ((assoc P dP.dual P) ⊗ₘ 𝟙 dS.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ≫ ((runit P) ⊗ₘ 𝟙 dS.dual) ≫ (Q ⊗ₘ 𝟙 dS.dual)) ⊗ₘ dR.coev) ≫ (𝟙 (R ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) := by
  calc _ = 𝟙 (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ (((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((unitBlockMerge ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom)) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((blockUnitMerge ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).inv)) ⊗≫
      lunitInv (unitObj B) ◁ (((compTensorRightId dR.coev dS.coev ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual)).hom ≫ (tensorFun B).map₂ ((dS.coev ◁ (w1 dS dP N Q).hom) ×ₘ 𝟙 dR.coev)) ▷ (𝟙 (R ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ⊗≫
      𝟙 (lunitInv (unitObj B) ≫ ((dS.coev ≫ (N ⊗ₘ 𝟙 dS.dual) ≫ ((lunitInv P) ⊗ₘ 𝟙 dS.dual) ≫ ((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dS.dual) ≫ ((assoc P dP.dual P) ⊗ₘ 𝟙 dS.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ≫ ((runit P) ⊗ₘ 𝟙 dS.dual) ≫ (Q ⊗ₘ 𝟙 dS.dual)) ⊗ₘ dR.coev) ≫ (𝟙 (R ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) := by
        bicategory
    _ = 𝟙 (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ (((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((unitBlockMerge ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom)) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ (((blockUnitMerge ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).inv ≫ (tensorFun B).map₂ ((w1 dS dP N Q).hom ×ₘ 𝟙 (𝟙 (R ⊗ dR.dual))) ▷ (𝟙 (R ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))))) ⊗≫
      lunitInv (unitObj B) ◁ ((compTensorRightId dR.coev dS.coev ((N ⊗ₘ 𝟙 dS.dual) ≫ ((lunitInv P) ⊗ₘ 𝟙 dS.dual) ≫ ((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dS.dual) ≫ ((assoc P dP.dual P) ⊗ₘ 𝟙 dS.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ≫ ((runit P) ⊗ₘ 𝟙 dS.dual) ≫ (Q ⊗ₘ 𝟙 dS.dual))).hom ▷ (𝟙 (R ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ⊗≫
      𝟙 (lunitInv (unitObj B) ≫ ((dS.coev ≫ (N ⊗ₘ 𝟙 dS.dual) ≫ ((lunitInv P) ⊗ₘ 𝟙 dS.dual) ≫ ((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dS.dual) ≫ ((assoc P dP.dual P) ⊗ₘ 𝟙 dS.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ≫ ((runit P) ⊗ₘ 𝟙 dS.dual) ≫ (Q ⊗ₘ 𝟙 dS.dual)) ⊗ₘ dR.coev) ≫ (𝟙 (R ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) := by
        rw [← compTensorRightId_natural]; bicategory
    _ = 𝟙 (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ (((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ (((unitBlockMerge ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom ≫ (tensorFun B).map₂ ((w1 dS dP N Q).hom ×ₘ 𝟙 (M ⊗ₘ 𝟙 dR.dual))))) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((blockUnitMerge ((N ⊗ₘ 𝟙 dS.dual) ≫ ((lunitInv P) ⊗ₘ 𝟙 dS.dual) ≫ ((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dS.dual) ≫ ((assoc P dP.dual P) ⊗ₘ 𝟙 dS.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ≫ ((runit P) ⊗ₘ 𝟙 dS.dual) ≫ (Q ⊗ₘ 𝟙 dS.dual)) (M ⊗ₘ 𝟙 dR.dual)).inv)) ⊗≫
      lunitInv (unitObj B) ◁ ((compTensorRightId dR.coev dS.coev ((N ⊗ₘ 𝟙 dS.dual) ≫ ((lunitInv P) ⊗ₘ 𝟙 dS.dual) ≫ ((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dS.dual) ≫ ((assoc P dP.dual P) ⊗ₘ 𝟙 dS.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ≫ ((runit P) ⊗ₘ 𝟙 dS.dual) ≫ (Q ⊗ₘ 𝟙 dS.dual))).hom ▷ (𝟙 (R ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ⊗≫
      𝟙 (lunitInv (unitObj B) ≫ ((dS.coev ≫ (N ⊗ₘ 𝟙 dS.dual) ≫ ((lunitInv P) ⊗ₘ 𝟙 dS.dual) ≫ ((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dS.dual) ≫ ((assoc P dP.dual P) ⊗ₘ 𝟙 dS.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ≫ ((runit P) ⊗ₘ 𝟙 dS.dual) ≫ (Q ⊗ₘ 𝟙 dS.dual)) ⊗ₘ dR.coev) ≫ (𝟙 (R ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) := by
        rw [blockUnitMerge_inv_natural_left]; bicategory
    _ = _ := by
        rw [← unitBlockMerge_natural_left]; bicategory

end Cattrace.ShadowDatum
