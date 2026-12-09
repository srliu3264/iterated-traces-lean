import Cattrace.Bicategory.StrongTransNaturalityComposite
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The naturality 2-cell of a strong transformation at a composite 1-cell, flattened along the factors

(G3 hand MS; brick for the sorting lemmas `lem_three_block_openings_sort_top/bot`.) `StrongTransNaturalityComposite`
writes the naturality 2-cell `σ_{w}` of a strong transformation `σ : F ⟶ G` at a bracketed composite `w` of 1-cells
as the iterated pasting `iterNat σ w` of the cells at the factors, with the composition constraints of `F` and of
`G` inserted AT EVERY NODE of the tree. For the sorting (CANONICAL_FORMS.md §3, step S2) the cells at the factors are
wanted with the constraints COLLECTED at the two ends: `σ_{w} = (split_F w ▷ σ) ; flat σ w ; (σ ◁ split_G w⁻¹)`, where
`split_F w : F(w) ≅ F(f₁) ⊙ ⋯ ⊙ F(fₙ)` is the composite of all constraints of `F` along the tree (`wordSplitIso`),
`flat σ w` the pasting of the cells `σ_{fᵢ}` with associators of `⊙` only (`CompCells.flat`; the LAST factor's cell
first, as `naturality_comp` puts it), and nothing else. Claim `CompCells.cell_eval_hom`, by induction on the tree: the
constraints of the inner nodes move to the ends by `whisker_exchange` (they act on the factors of one half, the cells
they pass on the other half; `paste_naturality`).

Only the composition law of the transformation is used, so the claim is stated for a `CompCells F G`: components
`app a : F a ⟶ G a` and cells `cell f : F f ⊙ app b ≅ app a ⊙ G f` with the law `StrongTrans.naturality_comp_hom`
(no naturality in 2-cells, no unit law). A strong transformation gives one (`StrongTrans.toCompCells`); so does any
family of generic cells whose composition law is known from a toolkit lemma (`k2Gen`, `k3Gen`, `k8Gen` of
`Weak.ThreeBlockCells.KappaGenericCells`, laws in `KappaGenericCellsComp`), without building a transformation.

Generic over bicategories (`A`, `C`), no monoidal structure; the sorting instantiates the cells with the generic κ cells
in the slot `− ⊗ 𝟙 W` and `w` with the box words `F = M ⊙ (T_S ⊙ N)`; two consecutive S2 blocks share a pseudofunctor
(`G` of one is `F` of the next), so their collected constraints cancel.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory

namespace Cattrace.Pseudofunctor

open CategoryTheory.Pseudofunctor
open Cattrace.Pseudofunctor.StrongTrans (Word)

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {C : Type u₂} [Bicategory.{w₂, v₂} C]

namespace StrongTrans.Word

/-- The word mapped factor by factor by a pseudofunctor: `f₁ ⊙ ⋯ ⊙ fₙ ↦ F(f₁) ⊙ ⋯ ⊙ F(fₙ)`, same tree. -/
def map (F : A ⥤ᵖ C) : ∀ {a b : A}, Word a b → Word (F.obj a) (F.obj b)
  | _, _, .of f => .of (F.map f)
  | _, _, .comp w₁ w₂ => .comp (map F w₁) (map F w₂)

@[simp] theorem map_of (F : A ⥤ᵖ C) {a b : A} (f : a ⟶ b) : (Word.of f).map F = .of (F.map f) := rfl

@[simp] theorem map_comp (F : A ⥤ᵖ C) {a b c : A} (w₁ : Word a b) (w₂ : Word b c) :
    (Word.comp w₁ w₂).map F = .comp (w₁.map F) (w₂.map F) := rfl

end StrongTrans.Word

/-- The word `w` mapped factor by factor and evaluated: `F(f₁) ⊙ ⋯ ⊙ F(fₙ)`, bracketed as the tree says. -/
def wordSplit (F : A ⥤ᵖ C) {a b : A} (w : Word a b) : F.obj a ⟶ F.obj b :=
  (w.map F).eval

@[simp] theorem wordSplit_of (F : A ⥤ᵖ C) {a b : A} (f : a ⟶ b) : wordSplit F (.of f) = F.map f := rfl

@[simp] theorem wordSplit_comp (F : A ⥤ᵖ C) {a b c : A} (w₁ : Word a b) (w₂ : Word b c) :
    wordSplit F (.comp w₁ w₂) = wordSplit F w₁ ≫ wordSplit F w₂ := rfl

/-- The composition constraints of `F` collected along the tree: `F(w) ≅ F(f₁) ⊙ ⋯ ⊙ F(fₙ)`. -/
def wordSplitIso (F : A ⥤ᵖ C) : ∀ {a b : A} (w : Word a b), F.map w.eval ≅ wordSplit F w
  | _, _, .of _ => Iso.refl _
  | _, _, .comp w₁ w₂ =>
      F.mapComp w₁.eval w₂.eval ≪≫ whiskerRightIso (wordSplitIso F w₁) _ ≪≫
        whiskerLeftIso _ (wordSplitIso F w₂)

@[simp] theorem wordSplitIso_of (F : A ⥤ᵖ C) {a b : A} (f : a ⟶ b) :
    wordSplitIso F (.of f) = Iso.refl (F.map f) := rfl

theorem wordSplitIso_comp (F : A ⥤ᵖ C) {a b c : A} (w₁ : Word a b) (w₂ : Word b c) :
    wordSplitIso F (.comp w₁ w₂) =
      F.mapComp w₁.eval w₂.eval ≪≫ whiskerRightIso (wordSplitIso F w₁) _ ≪≫
        whiskerLeftIso _ (wordSplitIso F w₂) := rfl

section Paste

variable {p q r p' q' r' : C}

/-- The pasting `a° ; (X₁ ◁ φ₂) ; a°⁻¹ ; (φ₁ ▷ Y₂) ; a°` of two squares `φ₁ : X₁' ⊙ s_q ⟶ s_p ⊙ Y₁'`,
`φ₂ : X₂' ⊙ s_r ⟶ s_q ⊙ Y₂'` is natural in the four outer 1-cells: 2-cells `u₁, u₂` attached in front of the squares
and `v₁, v₂` attached behind them collect to `(u₁ ▷ X₂ ; X₁' ◁ u₂) ▷ s_r` in front of the pasting and
`s_p ◁ (Y₁' ◁ v₂ ; v₁ ▷ Y₂)` behind it (six `whisker_exchange`s and the naturality of the associators). -/
@[reassoc]
theorem paste_naturality (sp : p ⟶ p') (sq : q ⟶ q') (sr : r ⟶ r')
    {X₁ X₁' : p ⟶ q} {X₂ X₂' : q ⟶ r} {Y₁ Y₁' : p' ⟶ q'} {Y₂ Y₂' : q' ⟶ r'}
    (u₁ : X₁ ⟶ X₁') (u₂ : X₂ ⟶ X₂') (v₁ : Y₁' ⟶ Y₁) (v₂ : Y₂' ⟶ Y₂)
    (φ₁ : X₁' ≫ sq ⟶ sp ≫ Y₁') (φ₂ : X₂' ≫ sr ⟶ sq ≫ Y₂') :
    (α_ X₁ X₂ sr).hom ≫ X₁ ◁ (u₂ ▷ sr ≫ φ₂ ≫ sq ◁ v₂) ≫ (α_ X₁ sq Y₂).inv ≫
        (u₁ ▷ sq ≫ φ₁ ≫ sp ◁ v₁) ▷ Y₂ ≫ (α_ sp Y₁ Y₂).hom =
      (u₁ ▷ X₂ ≫ X₁' ◁ u₂) ▷ sr ≫
        ((α_ X₁' X₂' sr).hom ≫ X₁' ◁ φ₂ ≫ (α_ X₁' sq Y₂').inv ≫ φ₁ ▷ Y₂' ≫ (α_ sp Y₁' Y₂').hom) ≫
        sp ◁ (Y₁' ◁ v₂ ≫ v₁ ▷ Y₂) := by
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
    whisker_exchange_assoc, associator_naturality_right, associator_naturality_middle_assoc,
    ← whiskerLeft_comp sp (v₁ ▷ Y₂') (Y₁ ◁ v₂), ← whisker_exchange v₁ v₂, whiskerLeft_comp,
    ← associator_inv_naturality_left_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
    ← associator_naturality_left_assoc, ← associator_naturality_middle_assoc]

end Paste

/-- A family of cells `cell f : F f ⊙ app b ≅ app a ⊙ G f` with the composition law of a strong transformation
(`StrongTrans.naturality_comp_hom`): what the flattening uses. The naturality in 2-cells and the unit law are not
asked for, so a family of generic cells with a known composition law is one (`k2Gen`, `k3Gen`, `k8Gen`). -/
structure CompCells (F G : A ⥤ᵖ C) where
  /-- The component at an object. -/
  app : ∀ a : A, F.obj a ⟶ G.obj a
  /-- The cell at a 1-cell. -/
  cell : ∀ {a b : A} (f : a ⟶ b), F.map f ≫ app b ≅ app a ≫ G.map f
  /-- The composition law: the cell at `f ⊙ g` is the pasting of the cells at `g` and at `f` with the constraints. -/
  cell_comp : ∀ {a b c : A} (f : a ⟶ b) (g : b ⟶ c),
    (cell (f ≫ g)).hom =
      (F.mapComp f g).hom ▷ app c ≫ (α_ _ _ _).hom ≫ F.map f ◁ (cell g).hom ≫ (α_ _ _ _).inv ≫
        (cell f).hom ▷ G.map g ≫ (α_ _ _ _).hom ≫ app a ◁ (G.mapComp f g).inv

namespace CompCells

variable {F G : A ⥤ᵖ C} (σ : CompCells F G)

/-- The cells of `σ` at the factors of `w`, pasted with associators of `⊙` only (the last factor's cell first). -/
def flat : ∀ {a b : A} (w : Word a b), wordSplit F w ≫ σ.app b ⟶ σ.app a ≫ wordSplit G w
  | _, _, .of f => (σ.cell f).hom
  | _, _, .comp w₁ w₂ =>
      (α_ _ _ _).hom ≫ wordSplit F w₁ ◁ flat w₂ ≫ (α_ _ _ _).inv ≫ flat w₁ ▷ wordSplit G w₂ ≫ (α_ _ _ _).hom

@[simp] theorem flat_of {a b : A} (f : a ⟶ b) : σ.flat (.of f) = (σ.cell f).hom := rfl

theorem flat_comp {a b c : A} (w₁ : Word a b) (w₂ : Word b c) :
    σ.flat (.comp w₁ w₂) =
      (α_ _ _ _).hom ≫ wordSplit F w₁ ◁ σ.flat w₂ ≫ (α_ _ _ _).inv ≫ σ.flat w₁ ▷ wordSplit G w₂ ≫
        (α_ _ _ _).hom := rfl

/-- The cell of `σ` at the composite `w.eval`, flattened: the constraints of `F` collected in front, the cells at
the factors, the constraints of `G` collected behind. -/
theorem cell_eval_hom : ∀ {a b : A} (w : Word a b),
    (σ.cell w.eval).hom = (wordSplitIso F w).hom ▷ σ.app b ≫ σ.flat w ≫ σ.app a ◁ (wordSplitIso G w).inv
  | _, _, .of f => by simp
  | _, _, .comp w₁ w₂ => by
      show (σ.cell (w₁.eval ≫ w₂.eval)).hom = _
      rw [σ.cell_comp, cell_eval_hom w₁, cell_eval_hom w₂, wordSplitIso_comp, wordSplitIso_comp, flat_comp,
        paste_naturality_assoc]
      -- the rewrites leave `(w₁.comp w₂).eval` and `wordSplit F (.comp w₁ w₂)` in implicit arguments, where
      -- `simp` cannot see them; `dsimp` unfolds them before the whiskerings are distributed
      dsimp only [Word.eval_comp, wordSplit_comp]
      simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_hom, whiskerRightIso_inv,
        whiskerLeftIso_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc]

/-- The flattened cell as an isomorphism (`flat` is its `hom`): `cell f` at a factor, and at `w₁ ⊙ w₂` the pasting
`a° ≪≫ (X₁ ◁ flat w₂) ≪≫ a°⁻¹ ≪≫ (flat w₁ ▷ Y₂) ≪≫ a°` of the two halves. -/
def flatIso : ∀ {a b : A} (w : Word a b), wordSplit F w ≫ σ.app b ≅ σ.app a ≫ wordSplit G w
  | _, _, .of f => σ.cell f
  | _, _, .comp w₁ w₂ =>
      α_ _ _ _ ≪≫ whiskerLeftIso (wordSplit F w₁) (flatIso w₂) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (flatIso w₁) (wordSplit G w₂) ≪≫ α_ _ _ _

@[simp] theorem flatIso_of {a b : A} (f : a ⟶ b) : σ.flatIso (.of f) = σ.cell f := rfl

theorem flatIso_comp {a b c : A} (w₁ : Word a b) (w₂ : Word b c) :
    σ.flatIso (.comp w₁ w₂) =
      α_ _ _ _ ≪≫ whiskerLeftIso (wordSplit F w₁) (σ.flatIso w₂) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (σ.flatIso w₁) (wordSplit G w₂) ≪≫ α_ _ _ _ := rfl

@[simp] theorem flatIso_hom : ∀ {a b : A} (w : Word a b), (σ.flatIso w).hom = σ.flat w
  | _, _, .of _ => rfl
  | _, _, .comp w₁ w₂ => by
      rw [flatIso_comp, flat_comp]
      simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom, flatIso_hom w₁,
        flatIso_hom w₂]
      rfl  -- the two sides differ only in implicit 1-cells `wordSplit F (.comp w₁ w₂)` / `wordSplit F w₁ ≫ wordSplit F w₂`

/-- `cell_eval_hom` as an equality of isomorphisms: `σ_{w} = (split_F w ▷ σ) ≪≫ flat σ w ≪≫ (σ ◁ (split_G w)⁻¹)`. -/
theorem cell_eval {a b : A} (w : Word a b) :
    σ.cell w.eval =
      whiskerRightIso (wordSplitIso F w) (σ.app b) ≪≫ σ.flatIso w ≪≫
        whiskerLeftIso (σ.app a) (wordSplitIso G w).symm :=
  Iso.ext (by
    rw [cell_eval_hom]
    simp only [Iso.trans_hom, whiskerRightIso_hom, flatIso_hom, whiskerLeftIso_hom, Iso.symm_hom])

/-- The inverse cell flattened: `σ_{w}⁻¹ = (σ ◁ split_G w) ; (flat σ w)⁻¹ ; ((split_F w)⁻¹ ▷ σ)` — the form the cells
written as inverses of naturality cells (`k8Gen Z f W = (assocInvNat (𝟙 Z) f (𝟙 W)).symm`) take. -/
theorem cell_eval_inv {a b : A} (w : Word a b) :
    (σ.cell w.eval).inv =
      σ.app a ◁ (wordSplitIso G w).hom ≫ (σ.flatIso w).inv ≫ (wordSplitIso F w).inv ▷ σ.app b := by
  rw [cell_eval]
  simp only [Iso.trans_inv, whiskerLeftIso_inv, Iso.symm_inv, whiskerRightIso_inv, Category.assoc]

end CompCells

namespace StrongTrans

variable {F G : A ⥤ᵖ C} (σ : StrongTrans F G)

/-- A strong transformation as a family of cells with the composition law (`naturality_comp_hom`). -/
@[simps]
def toCompCells : CompCells F G where
  app := σ.app
  cell := σ.naturality
  cell_comp := σ.naturality_comp_hom

/-- The naturality 2-cell of `σ` at the composite `w.eval`, flattened. -/
theorem naturality_eval_hom {a b : A} (w : Word a b) :
    (σ.naturality w.eval).hom =
      (wordSplitIso F w).hom ▷ σ.app b ≫ (toCompCells σ).flat w ≫ σ.app a ◁ (wordSplitIso G w).inv :=
  (toCompCells σ).cell_eval_hom w

/-- `naturality_eval_hom` as an equality of isomorphisms. -/
theorem naturality_eval {a b : A} (w : Word a b) :
    σ.naturality w.eval =
      whiskerRightIso (wordSplitIso F w) (σ.app b) ≪≫ (toCompCells σ).flatIso w ≪≫
        whiskerLeftIso (σ.app a) (wordSplitIso G w).symm :=
  (toCompCells σ).cell_eval w

/-- The inverse naturality 2-cell of `σ` at `w.eval`, flattened. -/
theorem naturality_eval_inv {a b : A} (w : Word a b) :
    (σ.naturality w.eval).inv =
      σ.app a ◁ (wordSplitIso G w).hom ≫ ((toCompCells σ).flatIso w).inv ≫ (wordSplitIso F w).inv ▷ σ.app b :=
  (toCompCells σ).cell_eval_inv w

end StrongTrans

/-! ### The split along a composite pseudofunctor (addition for the slot lift of `lem_three_block_openings_sort_top`) -/

section CompPseudofunctor

variable {D : Type u₃} [Bicategory.{w₃, v₃} D] (F : A ⥤ᵖ C) (G : C ⥤ᵖ D)

/-- The object of a composite pseudofunctor (rfl; Mathlib's `@[simps]` on `Pseudofunctor.comp` stops at `toPrelaxFunctor`, and
`simp` refuses to rewrite across the two spellings of this 0-cell — `dsimp only [comp_obj, comp_map]` first). -/
@[simp] theorem comp_obj (a : A) : (F.comp G).obj a = G.obj (F.obj a) := rfl

/-- The 1-cell of a composite pseudofunctor (rfl). -/
@[simp] theorem comp_map {a b : A} (f : a ⟶ b) : (F.comp G).map f = G.map (F.map f) := rfl

/-- `(w.map F).map G` and `w.map (F.comp G)` are the same tree with the same factors `G (F fᵢ)`; the isomorphism between their
evaluations is `Iso.refl` at every leaf, whiskered along the tree (so `Iso.refl` at every concrete word, by `simp`). -/
def wordSplitComp : ∀ {a b : A} (w : Word a b), wordSplit (F.comp G) w ≅ wordSplit G (w.map F)
  | _, _, .of _ => Iso.refl _
  | _, _, .comp w₁ w₂ => whiskerRightIso (wordSplitComp w₁) _ ≪≫ whiskerLeftIso _ (wordSplitComp w₂)

@[simp] theorem wordSplitComp_of {a b : A} (f : a ⟶ b) : wordSplitComp F G (.of f) = Iso.refl (G.map (F.map f)) := rfl

@[simp] theorem wordSplitComp_comp {a b c : A} (w₁ : Word a b) (w₂ : Word b c) :
    wordSplitComp F G (.comp w₁ w₂) =
      whiskerRightIso (wordSplitComp F G w₁) _ ≪≫ whiskerLeftIso _ (wordSplitComp F G w₂) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The constraints of the composite `F ⋙ G` collected along `w` are `G` applied to the collected constraints of `F`, followed
by the collected constraints of `G` along the word `w.map F` of the images (`Pseudofunctor.comp_mapComp` at every node, moved past
the constraints of `G` by `map₂_whisker_left/right`, and `whisker_exchange`). `Pseudofunctor.comp` is not reducible, so the two
spellings `(F.comp G).map f` / `G.map (F.map f)` of its 1-cells meet in the proof; Mathlib's remedy
`backward.isDefEq.respectTransparency false` (as in `StrongTransWhisker`) lets `simp` see across them. -/
theorem wordSplitIso_comp_pseudofunctor : ∀ {a b : A} (w : Word a b),
    wordSplitIso (F.comp G) w = G.map₂Iso (wordSplitIso F w) ≪≫ wordSplitIso G (w.map F) ≪≫ (wordSplitComp F G w).symm
  | _, _, .of f => Iso.ext (show 𝟙 (G.map (F.map f)) =
      G.map₂ (𝟙 (F.map f)) ≫ 𝟙 (G.map (F.map f)) ≫ 𝟙 (G.map (F.map f)) by simp)
  | _, _, .comp w₁ w₂ => by
      show wordSplitIso (F.comp G) (.comp w₁ w₂) =
        G.map₂Iso (wordSplitIso F (.comp w₁ w₂)) ≪≫ wordSplitIso G (.comp (w₁.map F) (w₂.map F)) ≪≫
          (wordSplitComp F G (.comp w₁ w₂)).symm
      rw [wordSplitIso_comp (F.comp G) w₁ w₂, wordSplitIso_comp F w₁ w₂, wordSplitIso_comp G (w₁.map F) (w₂.map F),
        wordSplitComp_comp, wordSplitIso_comp_pseudofunctor w₁, wordSplitIso_comp_pseudofunctor w₂]
      ext
      simp only [wordSplit, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
        whiskerRightIso_inv, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_hom, Pseudofunctor.comp_mapComp,
        PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right, comp_whiskerRight,
        whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc]
      simp only [whisker_exchange_assoc, whisker_exchange]
      all_goals rfl  -- the two spellings of `(F.comp G).map w₂.eval`

end CompPseudofunctor

end Cattrace.Pseudofunctor
