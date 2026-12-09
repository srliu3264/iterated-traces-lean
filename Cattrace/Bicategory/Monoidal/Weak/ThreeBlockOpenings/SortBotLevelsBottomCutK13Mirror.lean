import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBottomCutFlatMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBottomCutK13
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockUnitMergeComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.CompTensorLeftIdNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.CompTensorLeftIdComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPastingLeft
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SplitGenericCellsFlatMirror
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural

/-!
# MIRROR — `bottom_eq_cut_qhalf_mirror`, part C (k13): the box merged at `S'`, joined to `M`, and split again inside the slot

DAG node `lem_three_block_openings_sort_bot_upper_levels_bottom_cut` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of hb's
`SortBotLevelsBottomCutK13` (942092b3), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror; the `_fst` helpers on `⊗.map₂` become `_snd` helpers (the fixed factor is the first), `unitBlockMerge_comp_left ↦ blockUnitMerge_comp_right`, `blockUnitMerge_natural_left ↦ unitBlockMerge_natural_right`; the word shapes `wordPairShape`, `wordFrontTail`, `treeReassoc` have no tensor factor and are their own mirrors — cited from hb's module).
The Lean text is authoritative; the paragraph below is hb's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). PREPARED 2026-11-14 for the batch after G1's green.

DAG node `lem_three_block_openings_sort_bot_levels_bottom_cut` (G2 hand hb; the docstring's step (3), BOXES_WORDS §4). On the bottom route the
seven letters at the strand `S'` are merged into `G ⊗ 1_{S'}` (`splitPairLLMirror⁻¹`), `1 ⊗ M` is joined to the whole box (`k13 = blockUnitMerge`), the box is
moved to the front (`unitBlockMerge⁻¹`), `C'_S ⊙ (G ⊗ 1)` is isolated in the slot `C'_R ⊗ (−)` (`compTensorLeftId`) and `w1Mirror` splits the box again inside
the slot. This module has the pieces that read this on the seven letters:
* helpers on `⊗.map₂` in the first factor (`map₂_comp_snd`, `map₂_inv_hom_snd`, `map₂_hom_inv_snd`, `map₂_snd_cancel`, `map₂_snd_congr`,
  `map₂Iso_prod_trans_snd`) and `unitBlockMerge_inv_natural_right`;
* the kit's `h`-form (`⊗(θ) ; split(w') = split(w) ; θ'`) composed (`splitLeft_rot_comp`), inverted (`splitLeft_h_inv`, `splitLeft_assoc_inv`), and
  the seven-letter re-association from the pair-word tree to the front/tail tree (`wordPairShape`, `wordFrontTail`, `treeReassoc`, `treeReassocWMirror`,
  `splitLeft_pairShape_frontTail`, `_inv`), with `splitLeft` along the front/tail tree written out (`splitLeft_frontTail_eq`);
* at the instance: `splitLeftSR7Mirror` (the merge at `S ⊗ R'` of the seven `S'`-letters), `splitPairLLMirror_hom_eq_comp`, `merge7_w1` (merge, then `w1Mirror` in the slot
  = merge at `S ⊗ R'`, then SB's flattening `flatPairMirror`), `w1_transport` (the split `w1Mirror` inside the slot is the same split on the box factor before `k13`:
  `compTensorLeftId_natural`, `unitBlockMerge_inv_natural_right`, `blockUnitMerge_natural_right`).
The front identity itself is `boxFrontSeven` (`SortBotLevelsBottomCutFront`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

section Helpers

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- Mirror of `map₂Iso_prod_trans_fst` (`SortBotLevelsBottomCutK13`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `⊗.map₂Iso` of a composite in the first factor is the composite of the `map₂Iso`s. -/
theorem map₂Iso_prod_trans_snd {X X' Y Y' : B} {a₁ a₂ a₃ : X ⟶ X'} (e₁ : a₁ ≅ a₂) (e₂ : a₂ ≅ a₃) (k : Y ⟶ Y') :
    (tensorFun B).map₂Iso (a := (Y, X)) (b := (Y', X')) (f := k ×ₘ a₁) (g := k ×ₘ a₃) (Iso.prod (C := Y ⟶ Y') (D := X ⟶ X') (Iso.refl k) (e₁ ≪≫ e₂)) =
      (tensorFun B).map₂Iso (a := (Y, X)) (b := (Y', X')) (f := k ×ₘ a₁) (g := k ×ₘ a₂) (Iso.prod (C := Y ⟶ Y') (D := X ⟶ X') (Iso.refl k) e₁) ≪≫ (tensorFun B).map₂Iso (a := (Y, X)) (b := (Y', X')) (f := k ×ₘ a₂) (g := k ×ₘ a₃) (Iso.prod (C := Y ⟶ Y') (D := X ⟶ X') (Iso.refl k) e₂) := by
  ext
  simp only [PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.trans_hom, Iso.refl_hom, ← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) rfl

/-- Mirror of `blockUnitMerge_inv_natural_left` (`SortBotLevelsBottomCutK13`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `blockUnitMerge_natural_right` in inverse form: a 2-cell on the box passes `blockUnitMerge⁻¹`. -/
theorem unitBlockMerge_inv_natural_right {X X' Y Y' : B} {f f' : X ⟶ X'} (φ : f ⟶ f') (g : Y ⟶ Y') :
    (unitBlockMerge g f).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ φ) ▷ (g ⊗ₘ 𝟙 X') =
      (tensorFun B).map₂ (𝟙 g ×ₘ φ) ≫ (unitBlockMerge g f').inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← unitBlockMerge_natural_right, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Mirror of `map₂_comp_fst` (`SortBotLevelsBottomCutK13`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `⊗.map₂` of a composite in the first factor, the second factor `k` fixed. -/
theorem map₂_comp_snd {X X' Y Y' : B} {a₁ a₂ a₃ : X ⟶ X'} (θ₁ : a₁ ⟶ a₂) (θ₂ : a₂ ⟶ a₃) (k : Y ⟶ Y') :
    (tensorFun B).map₂ (𝟙 k ×ₘ (θ₁ ≫ θ₂) : (k ×ₘ a₁) ⟶ (k ×ₘ a₃)) =
      (tensorFun B).map₂ (𝟙 k ×ₘ θ₁ : (k ×ₘ a₁) ⟶ (k ×ₘ a₂)) ≫ (tensorFun B).map₂ (𝟙 k ×ₘ θ₂ : (k ×ₘ a₂) ⟶ (k ×ₘ a₃)) := by
  rw [← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) rfl

/-- Mirror of `map₂_inv_hom_fst` (`SortBotLevelsBottomCutK13`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `⊗.map₂` of an inverse pair in the first factor cancels. -/
theorem map₂_inv_hom_snd {X X' Y Y' : B} {a₁ a₂ : X ⟶ X'} (e : a₁ ≅ a₂) (k : Y ⟶ Y') :
    (tensorFun B).map₂ (𝟙 k ×ₘ e.inv : (k ×ₘ a₂) ⟶ (k ×ₘ a₁)) ≫ (tensorFun B).map₂ (𝟙 k ×ₘ e.hom : (k ×ₘ a₁) ⟶ (k ×ₘ a₂)) =
      𝟙 _ := by
  rw [← PrelaxFunctor.map₂_comp]
  have h : (𝟙 k ×ₘ e.inv : (k ×ₘ a₂) ⟶ (k ×ₘ a₁)) ≫ (𝟙 k ×ₘ e.hom : (k ×ₘ a₁) ⟶ (k ×ₘ a₂)) = 𝟙 _ := Prod.ext (by simp) (by simp)
  rw [h, PrelaxFunctor.map₂_id]

/-- Mirror of `map₂_hom_inv_fst` (`SortBotLevelsBottomCutK13`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `⊗.map₂` of an inverse pair in the first factor cancels (hom first). -/
theorem map₂_hom_inv_snd {X X' Y Y' : B} {a₁ a₂ : X ⟶ X'} (e : a₁ ≅ a₂) (k : Y ⟶ Y') :
    (tensorFun B).map₂ (𝟙 k ×ₘ e.hom : (k ×ₘ a₁) ⟶ (k ×ₘ a₂)) ≫ (tensorFun B).map₂ (𝟙 k ×ₘ e.inv : (k ×ₘ a₂) ⟶ (k ×ₘ a₁)) =
      𝟙 _ :=
  map₂_inv_hom_snd e.symm k

/-- Mirror of `map₂_fst_cancel` (`SortBotLevelsBottomCutK13`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). Two 2-cells of the first factor that compose to the identity give `⊗.map₂`s that cancel (the coherence of the first factor, `bicategory`). -/
theorem map₂_snd_cancel {X X' Y Y' : B} {a₁ a₂ : X ⟶ X'} {θ₁ : a₁ ⟶ a₂} {θ₂ : a₂ ⟶ a₁} (h : θ₁ ≫ θ₂ = 𝟙 a₁) (k : Y ⟶ Y') :
    (tensorFun B).map₂ (𝟙 k ×ₘ θ₁ : (k ×ₘ a₁) ⟶ (k ×ₘ a₂)) ≫ (tensorFun B).map₂ (𝟙 k ×ₘ θ₂ : (k ×ₘ a₂) ⟶ (k ×ₘ a₁)) =
      𝟙 _ := by
  rw [← map₂_comp_snd, h]
  exact PrelaxFunctor.map₂_id _ _

/-- Mirror of `map₂_fst_congr` (`SortBotLevelsBottomCutK13`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `⊗.map₂` respects an equation of the first factor. -/
theorem map₂_snd_congr {X X' Y Y' : B} {a₁ a₂ : X ⟶ X'} {θ₁ θ₂ : a₁ ⟶ a₂} (h : θ₁ = θ₂) (k : Y ⟶ Y') :
    (tensorFun B).map₂ (𝟙 k ×ₘ θ₁ : (k ×ₘ a₁) ⟶ (k ×ₘ a₂)) =
      (tensorFun B).map₂ (𝟙 k ×ₘ θ₂ : (k ×ₘ a₁) ⟶ (k ×ₘ a₂)) := by
  rw [h]

end Helpers

section Generic

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section Rot

variable (W : B) {X Y Z V : B}

set_option backward.isDefEq.respectTransparency false in
/-- Mirror of `splitRight_rot_comp` (`SortBotLevelsBottomCutK13`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). Two rotation steps in the `h`-form compose. -/
theorem splitLeft_rot_comp {w₀ w₁ w₂ : Word X Y} {θ₁ : w₀.eval ⟶ w₁.eval} {θ₂ : w₁.eval ⟶ w₂.eval} {θ₁' : wordL W w₀ ⟶ wordL W w₁} {θ₂' : wordL W w₁ ⟶ wordL W w₂} (h₁ : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ θ₁) ≫ (splitLeft W w₁).hom = (splitLeft W w₀).hom ≫ θ₁') (h₂ : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ θ₂) ≫ (splitLeft W w₂).hom = (splitLeft W w₁).hom ≫ θ₂') :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (θ₁ ≫ θ₂)) ≫ (splitLeft W w₂).hom =
      (splitLeft W w₀).hom ≫ θ₁' ≫ θ₂' := by
  rw [map₂_comp_snd, Category.assoc, h₂, ← Category.assoc, h₁, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Mirror of `splitRight_assoc_inv` (`SortBotLevelsBottomCutK13`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The inverse rotation `w₁ ⊙ (w₂ ⊙ w₃) → (w₁ ⊙ w₂) ⊙ w₃` in the `h`-form (`splitLeft_assoc` read backwards). -/
theorem splitLeft_assoc_inv (w₁ : Word X Y) (w₂ : Word Y Z) (w₃ : Word Z V) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (α_ w₁.eval w₂.eval w₃.eval).inv) ≫ (splitLeft W (.comp (.comp w₁ w₂) w₃)).hom =
      (splitLeft W (.comp w₁ (.comp w₂ w₃))).hom ≫ (α_ (wordL W w₁) (wordL W w₂) (wordL W w₃)).inv := by
  have h := splitLeft_assoc W w₁ w₂ w₃
  have e : (splitLeft W (.comp w₁ (.comp w₂ w₃))).hom = (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (α_ w₁.eval w₂.eval w₃.eval).inv) ≫ (splitLeft W (.comp (.comp w₁ w₂) w₃)).hom ≫ (α_ (wordL W w₁) (wordL W w₂) (wordL W w₃)).hom := by
    rw [← h, ← Category.assoc, map₂_inv_hom_snd, Category.id_comp]
  rw [e, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Mirror of `splitRight_h_inv` (`SortBotLevelsBottomCutK13`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The `h`-form read on the merges: `split(w₀)⁻¹ ; ⊗(θ) = θ' ; split(w₁)⁻¹`. -/
theorem splitLeft_h_inv {w₀ w₁ : Word X Y} {θ : w₀.eval ⟶ w₁.eval} {θ' : wordL W w₀ ⟶ wordL W w₁} (h : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ θ) ≫ (splitLeft W w₁).hom = (splitLeft W w₀).hom ≫ θ') :
    (splitLeft W w₀).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ θ) =
      θ' ≫ (splitLeft W w₁).inv := by
  rw [Iso.eq_comp_inv, Category.assoc, h, Iso.inv_hom_id_assoc]

end Rot

section Tree7
variable {A₀ A₁ A₂ A₃ A₄ A₅ A₆ A₇ : B} (f₁ : A₀ ⟶ A₁) (f₂ : A₁ ⟶ A₂) (f₃ : A₂ ⟶ A₃) (f₄ : A₃ ⟶ A₄) (f₅ : A₄ ⟶ A₅) (f₆ : A₅ ⟶ A₆) (f₇ : A₆ ⟶ A₇) (W : B)

-- `wordPairShape` is its own mirror (no tensor factor in its statement): cited from `SortBotLevelsBottomCutK13`, not re-stated.

-- `wordFrontTail` is its own mirror (no tensor factor in its statement): cited from `SortBotLevelsBottomCutK13`, not re-stated.

-- `treeReassoc` is its own mirror (no tensor factor in its statement): cited from `SortBotLevelsBottomCutK13`, not re-stated.

/-- Mirror of `treeReassocW` (`SortBotLevelsBottomCutK13`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The same re-association of the seven factors `fᵢ ⊗ 1_W`. -/
abbrev treeReassocWMirror :
    wordL W (wordPairShape f₁ f₂ f₃ f₄ f₅ f₆ f₇) ⟶
      wordL W (wordFrontTail f₁ f₂ f₃ f₄ f₅ f₆ f₇) :=
  ((𝟙 W ⊗ₘ f₁) ◁ ((α_ (𝟙 W ⊗ₘ f₂) ((𝟙 W ⊗ₘ f₃) ≫ ((𝟙 W ⊗ₘ f₄) ≫ ((𝟙 W ⊗ₘ f₅) ≫ (𝟙 W ⊗ₘ f₆)))) (𝟙 W ⊗ₘ f₇)).hom ≫ (𝟙 W ⊗ₘ f₂) ◁ ((α_ (𝟙 W ⊗ₘ f₃) ((𝟙 W ⊗ₘ f₄) ≫ ((𝟙 W ⊗ₘ f₅) ≫ (𝟙 W ⊗ₘ f₆))) (𝟙 W ⊗ₘ f₇)).hom ≫ (𝟙 W ⊗ₘ f₃) ◁ ((α_ (𝟙 W ⊗ₘ f₄) ((𝟙 W ⊗ₘ f₅) ≫ (𝟙 W ⊗ₘ f₆)) (𝟙 W ⊗ₘ f₇)).hom ≫ (𝟙 W ⊗ₘ f₄) ◁ (α_ (𝟙 W ⊗ₘ f₅) (𝟙 W ⊗ₘ f₆) (𝟙 W ⊗ₘ f₇)).hom)))) ≫ ((𝟙 W ⊗ₘ f₁) ◁ (α_ (𝟙 W ⊗ₘ f₂) (𝟙 W ⊗ₘ f₃) ((𝟙 W ⊗ₘ f₄) ≫ ((𝟙 W ⊗ₘ f₅) ≫ ((𝟙 W ⊗ₘ f₆) ≫ (𝟙 W ⊗ₘ f₇))))).inv) ≫ (α_ (𝟙 W ⊗ₘ f₁) ((𝟙 W ⊗ₘ f₂) ≫ (𝟙 W ⊗ₘ f₃)) ((𝟙 W ⊗ₘ f₄) ≫ ((𝟙 W ⊗ₘ f₅) ≫ ((𝟙 W ⊗ₘ f₆) ≫ (𝟙 W ⊗ₘ f₇))))).inv

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Mirror of `splitRight_pairShape_frontTail` (`SortBotLevelsBottomCutK13`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The split along the pair-word tree against the split along the front/tail tree: they differ by the re-association of the seven letters inside
the slot `(−) ⊗ 1_W` and the re-association of the seven factors outside (six rotations: `splitLeft_assoc` under `splitLeft_whiskerLeft`). -/
theorem splitLeft_pairShape_frontTail :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ treeReassoc f₁ f₂ f₃ f₄ f₅ f₆ f₇) ≫ (splitLeft W (wordFrontTail f₁ f₂ f₃ f₄ f₅ f₆ f₇)).hom =
      (splitLeft W (wordPairShape f₁ f₂ f₃ f₄ f₅ f₆ f₇)).hom ≫ treeReassocWMirror f₁ f₂ f₃ f₄ f₅ f₆ f₇ W := by
  have H5 : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (α_ f₅ f₆ f₇).hom) ≫ (splitLeft W (.comp (.of f₅) (.comp (.of f₆) (.of f₇)))).hom = (splitLeft W (.comp (.comp (.of f₅) (.of f₆)) (.of f₇))).hom ≫ (α_ (𝟙 W ⊗ₘ f₅) (𝟙 W ⊗ₘ f₆) (𝟙 W ⊗ₘ f₇)).hom := splitLeft_assoc W (.of f₅) (.of f₆) (.of f₇)
  have H4 : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ ((α_ f₄ (f₅ ≫ f₆) f₇).hom ≫ f₄ ◁ (α_ f₅ f₆ f₇).hom)) ≫ (splitLeft W (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇))))).hom = (splitLeft W (.comp (.comp (.of f₄) (.comp (.of f₅) (.of f₆))) (.of f₇))).hom ≫ ((α_ (𝟙 W ⊗ₘ f₄) ((𝟙 W ⊗ₘ f₅) ≫ (𝟙 W ⊗ₘ f₆)) (𝟙 W ⊗ₘ f₇)).hom ≫ (𝟙 W ⊗ₘ f₄) ◁ (α_ (𝟙 W ⊗ₘ f₅) (𝟙 W ⊗ₘ f₆) (𝟙 W ⊗ₘ f₇)).hom) := by
    have ha : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (α_ f₄ (f₅ ≫ f₆) f₇).hom) ≫ (splitLeft W (.comp (.of f₄) (.comp (.comp (.of f₅) (.of f₆)) (.of f₇)))).hom = (splitLeft W (.comp (.comp (.of f₄) (.comp (.of f₅) (.of f₆))) (.of f₇))).hom ≫ (α_ (𝟙 W ⊗ₘ f₄) ((𝟙 W ⊗ₘ f₅) ≫ (𝟙 W ⊗ₘ f₆)) (𝟙 W ⊗ₘ f₇)).hom :=
      splitLeft_assoc W (.of f₄) (.comp (.of f₅) (.of f₆)) (.of f₇)
    have hw : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (f₄ ◁ (α_ f₅ f₆ f₇).hom)) ≫ (splitLeft W (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇))))).hom = (splitLeft W (.comp (.of f₄) (.comp (.comp (.of f₅) (.of f₆)) (.of f₇)))).hom ≫ (𝟙 W ⊗ₘ f₄) ◁ (α_ (𝟙 W ⊗ₘ f₅) (𝟙 W ⊗ₘ f₆) (𝟙 W ⊗ₘ f₇)).hom :=
      splitLeft_whiskerLeft W (.of f₄) (w₂ := (.comp (.comp (.of f₅) (.of f₆)) (.of f₇))) (w₂' := (.comp (.of f₅) (.comp (.of f₆) (.of f₇)))) (α_ f₅ f₆ f₇).hom (α_ (𝟙 W ⊗ₘ f₅) (𝟙 W ⊗ₘ f₆) (𝟙 W ⊗ₘ f₇)).hom H5
    exact splitLeft_rot_comp W (w₀ := (.comp (.comp (.of f₄) (.comp (.of f₅) (.of f₆))) (.of f₇))) (w₁ := (.comp (.of f₄) (.comp (.comp (.of f₅) (.of f₆)) (.of f₇)))) (w₂ := (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇))))) ha hw
  have H3 : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ ((α_ f₃ (f₄ ≫ (f₅ ≫ f₆)) f₇).hom ≫ f₃ ◁ ((α_ f₄ (f₅ ≫ f₆) f₇).hom ≫ f₄ ◁ (α_ f₅ f₆ f₇).hom))) ≫ (splitLeft W (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇)))))).hom = (splitLeft W (.comp (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.of f₆)))) (.of f₇))).hom ≫ ((α_ (𝟙 W ⊗ₘ f₃) ((𝟙 W ⊗ₘ f₄) ≫ ((𝟙 W ⊗ₘ f₅) ≫ (𝟙 W ⊗ₘ f₆))) (𝟙 W ⊗ₘ f₇)).hom ≫ (𝟙 W ⊗ₘ f₃) ◁ ((α_ (𝟙 W ⊗ₘ f₄) ((𝟙 W ⊗ₘ f₅) ≫ (𝟙 W ⊗ₘ f₆)) (𝟙 W ⊗ₘ f₇)).hom ≫ (𝟙 W ⊗ₘ f₄) ◁ (α_ (𝟙 W ⊗ₘ f₅) (𝟙 W ⊗ₘ f₆) (𝟙 W ⊗ₘ f₇)).hom)) := by
    have ha : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (α_ f₃ (f₄ ≫ (f₅ ≫ f₆)) f₇).hom) ≫ (splitLeft W (.comp (.of f₃) (.comp (.comp (.of f₄) (.comp (.of f₅) (.of f₆))) (.of f₇)))).hom = (splitLeft W (.comp (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.of f₆)))) (.of f₇))).hom ≫ (α_ (𝟙 W ⊗ₘ f₃) ((𝟙 W ⊗ₘ f₄) ≫ ((𝟙 W ⊗ₘ f₅) ≫ (𝟙 W ⊗ₘ f₆))) (𝟙 W ⊗ₘ f₇)).hom :=
      splitLeft_assoc W (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.of f₆))) (.of f₇)
    have hw : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (f₃ ◁ ((α_ f₄ (f₅ ≫ f₆) f₇).hom ≫ f₄ ◁ (α_ f₅ f₆ f₇).hom))) ≫ (splitLeft W (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇)))))).hom = (splitLeft W (.comp (.of f₃) (.comp (.comp (.of f₄) (.comp (.of f₅) (.of f₆))) (.of f₇)))).hom ≫ (𝟙 W ⊗ₘ f₃) ◁ ((α_ (𝟙 W ⊗ₘ f₄) ((𝟙 W ⊗ₘ f₅) ≫ (𝟙 W ⊗ₘ f₆)) (𝟙 W ⊗ₘ f₇)).hom ≫ (𝟙 W ⊗ₘ f₄) ◁ (α_ (𝟙 W ⊗ₘ f₅) (𝟙 W ⊗ₘ f₆) (𝟙 W ⊗ₘ f₇)).hom) :=
      splitLeft_whiskerLeft W (.of f₃) (w₂ := (.comp (.comp (.of f₄) (.comp (.of f₅) (.of f₆))) (.of f₇))) (w₂' := (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇))))) ((α_ f₄ (f₅ ≫ f₆) f₇).hom ≫ f₄ ◁ (α_ f₅ f₆ f₇).hom) ((α_ (𝟙 W ⊗ₘ f₄) ((𝟙 W ⊗ₘ f₅) ≫ (𝟙 W ⊗ₘ f₆)) (𝟙 W ⊗ₘ f₇)).hom ≫ (𝟙 W ⊗ₘ f₄) ◁ (α_ (𝟙 W ⊗ₘ f₅) (𝟙 W ⊗ₘ f₆) (𝟙 W ⊗ₘ f₇)).hom) H4
    exact splitLeft_rot_comp W (w₀ := (.comp (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.of f₆)))) (.of f₇))) (w₁ := (.comp (.of f₃) (.comp (.comp (.of f₄) (.comp (.of f₅) (.of f₆))) (.of f₇)))) (w₂ := (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇)))))) ha hw
  have H2 : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ ((α_ f₂ (f₃ ≫ (f₄ ≫ (f₅ ≫ f₆))) f₇).hom ≫ f₂ ◁ ((α_ f₃ (f₄ ≫ (f₅ ≫ f₆)) f₇).hom ≫ f₃ ◁ ((α_ f₄ (f₅ ≫ f₆) f₇).hom ≫ f₄ ◁ (α_ f₅ f₆ f₇).hom)))) ≫ (splitLeft W (.comp (.of f₂) (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇))))))).hom = (splitLeft W (.comp (.comp (.of f₂) (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.of f₆))))) (.of f₇))).hom ≫ ((α_ (𝟙 W ⊗ₘ f₂) ((𝟙 W ⊗ₘ f₃) ≫ ((𝟙 W ⊗ₘ f₄) ≫ ((𝟙 W ⊗ₘ f₅) ≫ (𝟙 W ⊗ₘ f₆)))) (𝟙 W ⊗ₘ f₇)).hom ≫ (𝟙 W ⊗ₘ f₂) ◁ ((α_ (𝟙 W ⊗ₘ f₃) ((𝟙 W ⊗ₘ f₄) ≫ ((𝟙 W ⊗ₘ f₅) ≫ (𝟙 W ⊗ₘ f₆))) (𝟙 W ⊗ₘ f₇)).hom ≫ (𝟙 W ⊗ₘ f₃) ◁ ((α_ (𝟙 W ⊗ₘ f₄) ((𝟙 W ⊗ₘ f₅) ≫ (𝟙 W ⊗ₘ f₆)) (𝟙 W ⊗ₘ f₇)).hom ≫ (𝟙 W ⊗ₘ f₄) ◁ (α_ (𝟙 W ⊗ₘ f₅) (𝟙 W ⊗ₘ f₆) (𝟙 W ⊗ₘ f₇)).hom))) := by
    have ha : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (α_ f₂ (f₃ ≫ (f₄ ≫ (f₅ ≫ f₆))) f₇).hom) ≫ (splitLeft W (.comp (.of f₂) (.comp (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.of f₆)))) (.of f₇)))).hom = (splitLeft W (.comp (.comp (.of f₂) (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.of f₆))))) (.of f₇))).hom ≫ (α_ (𝟙 W ⊗ₘ f₂) ((𝟙 W ⊗ₘ f₃) ≫ ((𝟙 W ⊗ₘ f₄) ≫ ((𝟙 W ⊗ₘ f₅) ≫ (𝟙 W ⊗ₘ f₆)))) (𝟙 W ⊗ₘ f₇)).hom :=
      splitLeft_assoc W (.of f₂) (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.of f₆)))) (.of f₇)
    have hw : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (f₂ ◁ ((α_ f₃ (f₄ ≫ (f₅ ≫ f₆)) f₇).hom ≫ f₃ ◁ ((α_ f₄ (f₅ ≫ f₆) f₇).hom ≫ f₄ ◁ (α_ f₅ f₆ f₇).hom)))) ≫ (splitLeft W (.comp (.of f₂) (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇))))))).hom = (splitLeft W (.comp (.of f₂) (.comp (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.of f₆)))) (.of f₇)))).hom ≫ (𝟙 W ⊗ₘ f₂) ◁ ((α_ (𝟙 W ⊗ₘ f₃) ((𝟙 W ⊗ₘ f₄) ≫ ((𝟙 W ⊗ₘ f₅) ≫ (𝟙 W ⊗ₘ f₆))) (𝟙 W ⊗ₘ f₇)).hom ≫ (𝟙 W ⊗ₘ f₃) ◁ ((α_ (𝟙 W ⊗ₘ f₄) ((𝟙 W ⊗ₘ f₅) ≫ (𝟙 W ⊗ₘ f₆)) (𝟙 W ⊗ₘ f₇)).hom ≫ (𝟙 W ⊗ₘ f₄) ◁ (α_ (𝟙 W ⊗ₘ f₅) (𝟙 W ⊗ₘ f₆) (𝟙 W ⊗ₘ f₇)).hom)) :=
      splitLeft_whiskerLeft W (.of f₂) (w₂ := (.comp (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.of f₆)))) (.of f₇))) (w₂' := (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇)))))) ((α_ f₃ (f₄ ≫ (f₅ ≫ f₆)) f₇).hom ≫ f₃ ◁ ((α_ f₄ (f₅ ≫ f₆) f₇).hom ≫ f₄ ◁ (α_ f₅ f₆ f₇).hom)) ((α_ (𝟙 W ⊗ₘ f₃) ((𝟙 W ⊗ₘ f₄) ≫ ((𝟙 W ⊗ₘ f₅) ≫ (𝟙 W ⊗ₘ f₆))) (𝟙 W ⊗ₘ f₇)).hom ≫ (𝟙 W ⊗ₘ f₃) ◁ ((α_ (𝟙 W ⊗ₘ f₄) ((𝟙 W ⊗ₘ f₅) ≫ (𝟙 W ⊗ₘ f₆)) (𝟙 W ⊗ₘ f₇)).hom ≫ (𝟙 W ⊗ₘ f₄) ◁ (α_ (𝟙 W ⊗ₘ f₅) (𝟙 W ⊗ₘ f₆) (𝟙 W ⊗ₘ f₇)).hom)) H3
    exact splitLeft_rot_comp W (w₀ := (.comp (.comp (.of f₂) (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.of f₆))))) (.of f₇))) (w₁ := (.comp (.of f₂) (.comp (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.of f₆)))) (.of f₇)))) (w₂ := (.comp (.of f₂) (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇))))))) ha hw
  have HA : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (f₁ ◁ ((α_ f₂ (f₃ ≫ (f₄ ≫ (f₅ ≫ f₆))) f₇).hom ≫ f₂ ◁ ((α_ f₃ (f₄ ≫ (f₅ ≫ f₆)) f₇).hom ≫ f₃ ◁ ((α_ f₄ (f₅ ≫ f₆) f₇).hom ≫ f₄ ◁ (α_ f₅ f₆ f₇).hom))))) ≫ (splitLeft W (.comp (.of f₁) (.comp (.of f₂) (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇)))))))).hom = (splitLeft W (.comp (.of f₁) (.comp (.comp (.of f₂) (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.of f₆))))) (.of f₇)))).hom ≫ ((𝟙 W ⊗ₘ f₁) ◁ ((α_ (𝟙 W ⊗ₘ f₂) ((𝟙 W ⊗ₘ f₃) ≫ ((𝟙 W ⊗ₘ f₄) ≫ ((𝟙 W ⊗ₘ f₅) ≫ (𝟙 W ⊗ₘ f₆)))) (𝟙 W ⊗ₘ f₇)).hom ≫ (𝟙 W ⊗ₘ f₂) ◁ ((α_ (𝟙 W ⊗ₘ f₃) ((𝟙 W ⊗ₘ f₄) ≫ ((𝟙 W ⊗ₘ f₅) ≫ (𝟙 W ⊗ₘ f₆))) (𝟙 W ⊗ₘ f₇)).hom ≫ (𝟙 W ⊗ₘ f₃) ◁ ((α_ (𝟙 W ⊗ₘ f₄) ((𝟙 W ⊗ₘ f₅) ≫ (𝟙 W ⊗ₘ f₆)) (𝟙 W ⊗ₘ f₇)).hom ≫ (𝟙 W ⊗ₘ f₄) ◁ (α_ (𝟙 W ⊗ₘ f₅) (𝟙 W ⊗ₘ f₆) (𝟙 W ⊗ₘ f₇)).hom)))) :=
      splitLeft_whiskerLeft W (.of f₁) (w₂ := (.comp (.comp (.of f₂) (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.of f₆))))) (.of f₇))) (w₂' := (.comp (.of f₂) (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇))))))) ((α_ f₂ (f₃ ≫ (f₄ ≫ (f₅ ≫ f₆))) f₇).hom ≫ f₂ ◁ ((α_ f₃ (f₄ ≫ (f₅ ≫ f₆)) f₇).hom ≫ f₃ ◁ ((α_ f₄ (f₅ ≫ f₆) f₇).hom ≫ f₄ ◁ (α_ f₅ f₆ f₇).hom))) ((α_ (𝟙 W ⊗ₘ f₂) ((𝟙 W ⊗ₘ f₃) ≫ ((𝟙 W ⊗ₘ f₄) ≫ ((𝟙 W ⊗ₘ f₅) ≫ (𝟙 W ⊗ₘ f₆)))) (𝟙 W ⊗ₘ f₇)).hom ≫ (𝟙 W ⊗ₘ f₂) ◁ ((α_ (𝟙 W ⊗ₘ f₃) ((𝟙 W ⊗ₘ f₄) ≫ ((𝟙 W ⊗ₘ f₅) ≫ (𝟙 W ⊗ₘ f₆))) (𝟙 W ⊗ₘ f₇)).hom ≫ (𝟙 W ⊗ₘ f₃) ◁ ((α_ (𝟙 W ⊗ₘ f₄) ((𝟙 W ⊗ₘ f₅) ≫ (𝟙 W ⊗ₘ f₆)) (𝟙 W ⊗ₘ f₇)).hom ≫ (𝟙 W ⊗ₘ f₄) ◁ (α_ (𝟙 W ⊗ₘ f₅) (𝟙 W ⊗ₘ f₆) (𝟙 W ⊗ₘ f₇)).hom))) H2
  have HB1 : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (f₁ ◁ (α_ f₂ f₃ (f₄ ≫ (f₅ ≫ (f₆ ≫ f₇)))).inv)) ≫ (splitLeft W (.comp (.of f₁) (.comp (.comp (.of f₂) (.of f₃)) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇))))))).hom = (splitLeft W (.comp (.of f₁) (.comp (.of f₂) (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇)))))))).hom ≫ ((𝟙 W ⊗ₘ f₁) ◁ (α_ (𝟙 W ⊗ₘ f₂) (𝟙 W ⊗ₘ f₃) ((𝟙 W ⊗ₘ f₄) ≫ ((𝟙 W ⊗ₘ f₅) ≫ ((𝟙 W ⊗ₘ f₆) ≫ (𝟙 W ⊗ₘ f₇))))).inv) :=
      splitLeft_whiskerLeft W (.of f₁) (w₂ := (.comp (.of f₂) (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇))))))) (w₂' := (.comp (.comp (.of f₂) (.of f₃)) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇)))))) (α_ f₂ f₃ (f₄ ≫ (f₅ ≫ (f₆ ≫ f₇)))).inv (α_ (𝟙 W ⊗ₘ f₂) (𝟙 W ⊗ₘ f₃) ((𝟙 W ⊗ₘ f₄) ≫ ((𝟙 W ⊗ₘ f₅) ≫ ((𝟙 W ⊗ₘ f₆) ≫ (𝟙 W ⊗ₘ f₇))))).inv (splitLeft_assoc_inv W (.of f₂) (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇)))))
  have HB2 : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (α_ f₁ (f₂ ≫ f₃) (f₄ ≫ (f₅ ≫ (f₆ ≫ f₇)))).inv) ≫ (splitLeft W (.comp (.comp (.of f₁) (.comp (.of f₂) (.of f₃))) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇)))))).hom = (splitLeft W (.comp (.of f₁) (.comp (.comp (.of f₂) (.of f₃)) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇))))))).hom ≫ (α_ (𝟙 W ⊗ₘ f₁) ((𝟙 W ⊗ₘ f₂) ≫ (𝟙 W ⊗ₘ f₃)) ((𝟙 W ⊗ₘ f₄) ≫ ((𝟙 W ⊗ₘ f₅) ≫ ((𝟙 W ⊗ₘ f₆) ≫ (𝟙 W ⊗ₘ f₇))))).inv := splitLeft_assoc_inv W (.of f₁) (.comp (.of f₂) (.of f₃)) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇))))
  show (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ ((f₁ ◁ ((α_ f₂ (f₃ ≫ (f₄ ≫ (f₅ ≫ f₆))) f₇).hom ≫ f₂ ◁ ((α_ f₃ (f₄ ≫ (f₅ ≫ f₆)) f₇).hom ≫ f₃ ◁ ((α_ f₄ (f₅ ≫ f₆) f₇).hom ≫ f₄ ◁ (α_ f₅ f₆ f₇).hom)))) ≫ (f₁ ◁ (α_ f₂ f₃ (f₄ ≫ (f₅ ≫ (f₆ ≫ f₇)))).inv) ≫ (α_ f₁ (f₂ ≫ f₃) (f₄ ≫ (f₅ ≫ (f₆ ≫ f₇)))).inv)) ≫ (splitLeft W (.comp (.comp (.of f₁) (.comp (.of f₂) (.of f₃))) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇)))))).hom = (splitLeft W (.comp (.of f₁) (.comp (.comp (.of f₂) (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.of f₆))))) (.of f₇)))).hom ≫ ((𝟙 W ⊗ₘ f₁) ◁ ((α_ (𝟙 W ⊗ₘ f₂) ((𝟙 W ⊗ₘ f₃) ≫ ((𝟙 W ⊗ₘ f₄) ≫ ((𝟙 W ⊗ₘ f₅) ≫ (𝟙 W ⊗ₘ f₆)))) (𝟙 W ⊗ₘ f₇)).hom ≫ (𝟙 W ⊗ₘ f₂) ◁ ((α_ (𝟙 W ⊗ₘ f₃) ((𝟙 W ⊗ₘ f₄) ≫ ((𝟙 W ⊗ₘ f₅) ≫ (𝟙 W ⊗ₘ f₆))) (𝟙 W ⊗ₘ f₇)).hom ≫ (𝟙 W ⊗ₘ f₃) ◁ ((α_ (𝟙 W ⊗ₘ f₄) ((𝟙 W ⊗ₘ f₅) ≫ (𝟙 W ⊗ₘ f₆)) (𝟙 W ⊗ₘ f₇)).hom ≫ (𝟙 W ⊗ₘ f₄) ◁ (α_ (𝟙 W ⊗ₘ f₅) (𝟙 W ⊗ₘ f₆) (𝟙 W ⊗ₘ f₇)).hom)))) ≫ ((𝟙 W ⊗ₘ f₁) ◁ (α_ (𝟙 W ⊗ₘ f₂) (𝟙 W ⊗ₘ f₃) ((𝟙 W ⊗ₘ f₄) ≫ ((𝟙 W ⊗ₘ f₅) ≫ ((𝟙 W ⊗ₘ f₆) ≫ (𝟙 W ⊗ₘ f₇))))).inv) ≫ (α_ (𝟙 W ⊗ₘ f₁) ((𝟙 W ⊗ₘ f₂) ≫ (𝟙 W ⊗ₘ f₃)) ((𝟙 W ⊗ₘ f₄) ≫ ((𝟙 W ⊗ₘ f₅) ≫ ((𝟙 W ⊗ₘ f₆) ≫ (𝟙 W ⊗ₘ f₇))))).inv
  exact splitLeft_rot_comp W (w₀ := (.comp (.of f₁) (.comp (.comp (.of f₂) (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.of f₆))))) (.of f₇)))) (w₁ := (.comp (.of f₁) (.comp (.of f₂) (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇)))))))) (w₂ := (.comp (.comp (.of f₁) (.comp (.of f₂) (.of f₃))) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇)))))) HA (splitLeft_rot_comp W (w₀ := (.comp (.of f₁) (.comp (.of f₂) (.comp (.of f₃) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇)))))))) (w₁ := (.comp (.of f₁) (.comp (.comp (.of f₂) (.of f₃)) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇))))))) (w₂ := (.comp (.comp (.of f₁) (.comp (.of f₂) (.of f₃))) (.comp (.of f₄) (.comp (.of f₅) (.comp (.of f₆) (.of f₇)))))) HB1 HB2)

/-- Mirror of `splitRight_pairShape_frontTail_inv` (`SortBotLevelsBottomCutK13`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `splitLeft_pairShape_frontTail` read on the merges: the merge along the pair-word tree followed by the re-association in the slot is the
re-association of the factors followed by the merge along the front/tail tree. -/
theorem splitLeft_pairShape_frontTail_inv :
    (splitLeft W (wordPairShape f₁ f₂ f₃ f₄ f₅ f₆ f₇)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ treeReassoc f₁ f₂ f₃ f₄ f₅ f₆ f₇) =
      treeReassocWMirror f₁ f₂ f₃ f₄ f₅ f₆ f₇ W ≫ (splitLeft W (wordFrontTail f₁ f₂ f₃ f₄ f₅ f₆ f₇)).inv :=
  splitLeft_h_inv W (w₀ := wordPairShape f₁ f₂ f₃ f₄ f₅ f₆ f₇) (w₁ := wordFrontTail f₁ f₂ f₃ f₄ f₅ f₆ f₇) (splitLeft_pairShape_frontTail f₁ f₂ f₃ f₄ f₅ f₆ f₇ W)

/-- Mirror of `splitRight_frontTail_eq` (`SortBotLevelsBottomCutK13`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `splitLeft` along the front/tail tree, as the explicit tensorators: the root, the two of the front, the three of the tail. -/
theorem splitLeft_frontTail_eq :
    splitLeft W (wordFrontTail f₁ f₂ f₃ f₄ f₅ f₆ f₇) =
      (tensorLeftComp W (f₁ ≫ f₂ ≫ f₃) (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).symm ≪≫ whiskerRightIso ((tensorLeftComp W f₁ (f₂ ≫ f₃)).symm ≪≫ whiskerLeftIso (𝟙 W ⊗ₘ f₁) (tensorLeftComp W f₂ f₃).symm) (𝟙 W ⊗ₘ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)) ≪≫ whiskerLeftIso ((𝟙 W ⊗ₘ f₁) ≫ (𝟙 W ⊗ₘ f₂) ≫ (𝟙 W ⊗ₘ f₃)) ((tensorLeftComp W f₄ (f₅ ≫ f₆ ≫ f₇)).symm ≪≫ whiskerLeftIso (𝟙 W ⊗ₘ f₄) ((tensorLeftComp W f₅ (f₆ ≫ f₇)).symm ≪≫ whiskerLeftIso (𝟙 W ⊗ₘ f₅) (tensorLeftComp W f₆ f₇).symm)) := by
  ext
  simp only [wordFrontTail, splitLeft_comp_hom, splitLeft_of, wordL_of, wordL_comp, Word.eval_comp, Word.eval_of, Iso.refl_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]

end Tree7

end Generic

end Cattrace.MonoidalBicategory

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B} (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S)
  (dP : ShadowDatum .upper P) (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)


/-- Mirror of `splitRightSR7` (`SortBotLevelsBottomCutK13`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `splitLeft (S ⊗ R')` along the pair word of the letters at `S'` (the merge at `S ⊗ R'` of the seven `S'`-letters, inverted), boundary written out. -/
abbrev splitLeftSR7Mirror :
    (𝟙 (dR.dual ⊗ S) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ≫ (triFiveMirror dS.dual dP ≫ (𝟙 dS.dual ⊗ₘ Q)))) ≅
      (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ (triFiveLLMirror dS.dual (dR.dual ⊗ S) dP ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ Q))) :=
  splitLeft (dR.dual ⊗ S) ((pairWordMirror dP N Q).map (tensorLeft dS.dual))

set_option backward.isDefEq.respectTransparency false in
/-- Mirror of `splitPairRR_hom_eq_comp` (`SortBotLevelsBottomCutK13`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). su's `splitPairLLMirror` (the split along the composite pseudofunctor `(− ⊗ 1_{S'}) ⊗ 1_{S⊗R'}`) is the split at `S'` inside the slot followed by the split
at `S ⊗ R'` of the `S'`-letters (`wordSplitIso_comp_pseudofunctor`; `wordSplitComp` is the identity on a concrete word). `Pseudofunctor.comp` is not
reducible, so the two spellings of its objects meet here; Mathlib's remedy `backward.isDefEq.respectTransparency false` (as in the kit's own proof). -/
theorem splitPairLLMirror_hom_eq_comp :
    (splitPairLLMirror dS.dual (dR.dual ⊗ S) dP N Q).hom =
      (tensorFun B).map₂ (𝟙 (𝟙 (dR.dual ⊗ S)) ×ₘ (splitPairWMirror dS.dual dP N Q).hom : 𝟙 (dR.dual ⊗ S) ×ₘ (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q))) ⟶ 𝟙 (dR.dual ⊗ S) ×ₘ ((𝟙 dS.dual ⊗ₘ N) ≫ (triFiveMirror dS.dual dP ≫ (𝟙 dS.dual ⊗ₘ Q)))) ≫ (splitLeftSR7Mirror dR dS dP N Q).hom := by
  have h := congrArg Iso.hom (wordSplitIso_comp_pseudofunctor (tensorLeft dS.dual) (tensorLeft (dR.dual ⊗ S)) (pairWordMirror dP N Q))
  have hc : (wordSplitComp (tensorLeft dS.dual) (tensorLeft (dR.dual ⊗ S)) (pairWordMirror dP N Q)).inv = 𝟙 _ := by
    simp [pairWordMirror, triangleWordMirror]
  simp only [Iso.trans_hom, Iso.symm_hom, hc, Category.comp_id, PrelaxFunctor.map₂Iso_hom] at h
  exact h

/-- Mirror of `merge7_w1` (`SortBotLevelsBottomCutK13`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The merge of the seven letters (`splitPairLLMirror⁻¹`) followed by the split `w1Mirror` in the slot `(−) ⊗ 1_{S⊗R'}` is the merge at `S ⊗ R'` of the
seven letters at `S'` followed by su's flattening `flatPairMirror` (the re-association of the word) in the slot. -/
theorem merge7_w1_mirror :
    (splitPairLLMirror dS.dual (dR.dual ⊗ S) dP N Q).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 (dR.dual ⊗ S)) ×ₘ (w1Mirror dS dP N Q).hom : 𝟙 (dR.dual ⊗ S) ×ₘ (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q))) ⟶ 𝟙 (dR.dual ⊗ S) ×ₘ ((𝟙 dS.dual ⊗ₘ N) ≫ (𝟙 dS.dual ⊗ₘ (runitInv P)) ≫ (𝟙 dS.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dS.dual ⊗ₘ (assocInv P dP.dual P)) ≫ (𝟙 dS.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dS.dual ⊗ₘ (lunit P)) ≫ (𝟙 dS.dual ⊗ₘ Q))) =
      (splitLeftSR7Mirror dR dS dP N Q).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 (dR.dual ⊗ S)) ×ₘ flatPairMirror dS.dual dP N Q : 𝟙 (dR.dual ⊗ S) ×ₘ ((𝟙 dS.dual ⊗ₘ N) ≫ (triFiveMirror dS.dual dP ≫ (𝟙 dS.dual ⊗ₘ Q))) ⟶ 𝟙 (dR.dual ⊗ S) ×ₘ ((𝟙 dS.dual ⊗ₘ N) ≫ (𝟙 dS.dual ⊗ₘ (runitInv P)) ≫ (𝟙 dS.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dS.dual ⊗ₘ (assocInv P dP.dual P)) ≫ (𝟙 dS.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dS.dual ⊗ₘ (lunit P)) ≫ (𝟙 dS.dual ⊗ₘ Q))) := by
  have hinv : (splitPairLLMirror dS.dual (dR.dual ⊗ S) dP N Q).inv = (splitLeftSR7Mirror dR dS dP N Q).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 (dR.dual ⊗ S)) ×ₘ (splitPairWMirror dS.dual dP N Q).inv : 𝟙 (dR.dual ⊗ S) ×ₘ ((𝟙 dS.dual ⊗ₘ N) ≫ (triFiveMirror dS.dual dP ≫ (𝟙 dS.dual ⊗ₘ Q))) ⟶ 𝟙 (dR.dual ⊗ S) ×ₘ (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q)))) := by
    apply Iso.inv_ext
    rw [splitPairLLMirror_hom_eq_comp, Category.assoc, Iso.hom_inv_id_assoc, map₂_hom_inv_snd]
  rw [hinv, Category.assoc, w1Mirror_eq_w1MirrorGen, w1MirrorGen_hom_eq, map₂_comp_snd, ← Category.assoc ((tensorFun B).map₂ _) ((tensorFun B).map₂ _), map₂_inv_hom_snd, Category.id_comp]

set_option maxHeartbeats 1600000 in
/-- Mirror of `w1_transport` (`SortBotLevelsBottomCutK13`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The split `w1Mirror` of the box inside the slot `C'_R ⊗ (−)` is the same split on the box factor `G ⊗ 1_{S'}` before `k13`: through
`compTensorLeftId` (`compTensorLeftId_natural`), `blockUnitMerge⁻¹` (`blockUnitMerge_inv_natural_right`) and `k13` (`blockUnitMerge_natural_right`). -/
theorem w1_transport_mirror :
    𝟙 (runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q))))) ⊗≫ runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (blockUnitMerge (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q)))).hom) ⊗≫ runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (unitBlockMerge (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q)))).inv) ⊗≫ runitInv (unitObj B) ◁ ((compTensorLeftId dR.coev dS.coev (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q)))).hom ▷ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R))) ⊗≫ runitInv (unitObj B) ◁ ((tensorFun B).map₂ (𝟙 dR.coev ×ₘ (dS.coev ◁ (w1Mirror dS dP N Q).hom)) ▷ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R))) ⊗≫ 𝟙 (runitInv (unitObj B) ≫ (dR.coev ⊗ₘ (dS.coev ≫ (𝟙 dS.dual ⊗ₘ N) ≫ (𝟙 dS.dual ⊗ₘ (runitInv P)) ≫ (𝟙 dS.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dS.dual ⊗ₘ (assocInv P dP.dual P)) ≫ (𝟙 dS.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dS.dual ⊗ₘ (lunit P)) ≫ (𝟙 dS.dual ⊗ₘ Q))) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R))) =
      𝟙 (runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q))))) ⊗≫
      runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (dR.dual ⊗ S)) ×ₘ (w1Mirror dS dP N Q).hom)))) ⊗≫
      runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (blockUnitMerge (𝟙 dR.dual ⊗ₘ M) ((𝟙 dS.dual ⊗ₘ N) ≫ (𝟙 dS.dual ⊗ₘ (runitInv P)) ≫ (𝟙 dS.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dS.dual ⊗ₘ (assocInv P dP.dual P)) ≫ (𝟙 dS.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dS.dual ⊗ₘ (lunit P)) ≫ (𝟙 dS.dual ⊗ₘ Q))).hom) ⊗≫
      runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (unitBlockMerge (𝟙 dR.dual ⊗ₘ M) ((𝟙 dS.dual ⊗ₘ N) ≫ (𝟙 dS.dual ⊗ₘ (runitInv P)) ≫ (𝟙 dS.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dS.dual ⊗ₘ (assocInv P dP.dual P)) ≫ (𝟙 dS.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dS.dual ⊗ₘ (lunit P)) ≫ (𝟙 dS.dual ⊗ₘ Q))).inv) ⊗≫
      runitInv (unitObj B) ◁ ((compTensorLeftId dR.coev dS.coev ((𝟙 dS.dual ⊗ₘ N) ≫ (𝟙 dS.dual ⊗ₘ (runitInv P)) ≫ (𝟙 dS.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dS.dual ⊗ₘ (assocInv P dP.dual P)) ≫ (𝟙 dS.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dS.dual ⊗ₘ (lunit P)) ≫ (𝟙 dS.dual ⊗ₘ Q))).hom ▷ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R))) ⊗≫
      𝟙 (runitInv (unitObj B) ≫ (dR.coev ⊗ₘ (dS.coev ≫ (𝟙 dS.dual ⊗ₘ N) ≫ (𝟙 dS.dual ⊗ₘ (runitInv P)) ≫ (𝟙 dS.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dS.dual ⊗ₘ (assocInv P dP.dual P)) ≫ (𝟙 dS.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dS.dual ⊗ₘ (lunit P)) ≫ (𝟙 dS.dual ⊗ₘ Q))) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R))) := by
  calc _ = 𝟙 (runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q))))) ⊗≫
        runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (blockUnitMerge (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q)))).hom) ⊗≫
        runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (unitBlockMerge (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q)))).inv) ⊗≫
        runitInv (unitObj B) ◁ (((compTensorLeftId dR.coev dS.coev (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q)))).hom ≫ (tensorFun B).map₂ (𝟙 dR.coev ×ₘ (dS.coev ◁ (w1Mirror dS dP N Q).hom))) ▷ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R))) ⊗≫
        𝟙 (runitInv (unitObj B) ≫ (dR.coev ⊗ₘ (dS.coev ≫ (𝟙 dS.dual ⊗ₘ N) ≫ (𝟙 dS.dual ⊗ₘ (runitInv P)) ≫ (𝟙 dS.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dS.dual ⊗ₘ (assocInv P dP.dual P)) ≫ (𝟙 dS.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dS.dual ⊗ₘ (lunit P)) ≫ (𝟙 dS.dual ⊗ₘ Q))) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R))) := by
        bicategory
    _ = 𝟙 (runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q))))) ⊗≫
          runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (blockUnitMerge (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q)))).hom) ⊗≫
          runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((unitBlockMerge (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q)))).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 (dR.dual ⊗ R)) ×ₘ (w1Mirror dS dP N Q).hom) ▷ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R)))) ⊗≫
          runitInv (unitObj B) ◁ ((compTensorLeftId dR.coev dS.coev ((𝟙 dS.dual ⊗ₘ N) ≫ (𝟙 dS.dual ⊗ₘ (runitInv P)) ≫ (𝟙 dS.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dS.dual ⊗ₘ (assocInv P dP.dual P)) ≫ (𝟙 dS.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dS.dual ⊗ₘ (lunit P)) ≫ (𝟙 dS.dual ⊗ₘ Q))).hom ▷ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R))) ⊗≫
          𝟙 (runitInv (unitObj B) ≫ (dR.coev ⊗ₘ (dS.coev ≫ (𝟙 dS.dual ⊗ₘ N) ≫ (𝟙 dS.dual ⊗ₘ (runitInv P)) ≫ (𝟙 dS.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dS.dual ⊗ₘ (assocInv P dP.dual P)) ≫ (𝟙 dS.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dS.dual ⊗ₘ (lunit P)) ≫ (𝟙 dS.dual ⊗ₘ Q))) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R))) := by
        rw [← compTensorLeftId_natural]; bicategory
    _ = 𝟙 (runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q))))) ⊗≫
          runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((blockUnitMerge (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual ⊗ₘ M) ×ₘ (w1Mirror dS dP N Q).hom))) ⊗≫
          runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (unitBlockMerge (𝟙 dR.dual ⊗ₘ M) ((𝟙 dS.dual ⊗ₘ N) ≫ (𝟙 dS.dual ⊗ₘ (runitInv P)) ≫ (𝟙 dS.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dS.dual ⊗ₘ (assocInv P dP.dual P)) ≫ (𝟙 dS.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dS.dual ⊗ₘ (lunit P)) ≫ (𝟙 dS.dual ⊗ₘ Q))).inv) ⊗≫
          runitInv (unitObj B) ◁ ((compTensorLeftId dR.coev dS.coev ((𝟙 dS.dual ⊗ₘ N) ≫ (𝟙 dS.dual ⊗ₘ (runitInv P)) ≫ (𝟙 dS.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dS.dual ⊗ₘ (assocInv P dP.dual P)) ≫ (𝟙 dS.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dS.dual ⊗ₘ (lunit P)) ≫ (𝟙 dS.dual ⊗ₘ Q))).hom ▷ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R))) ⊗≫
          𝟙 (runitInv (unitObj B) ≫ (dR.coev ⊗ₘ (dS.coev ≫ (𝟙 dS.dual ⊗ₘ N) ≫ (𝟙 dS.dual ⊗ₘ (runitInv P)) ≫ (𝟙 dS.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dS.dual ⊗ₘ (assocInv P dP.dual P)) ≫ (𝟙 dS.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dS.dual ⊗ₘ (lunit P)) ≫ (𝟙 dS.dual ⊗ₘ Q))) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R))) := by
        rw [unitBlockMerge_inv_natural_right]; bicategory
    _ = _ := by
        rw [← blockUnitMerge_natural_right]; bicategory

end Cattrace.ShadowDatum
