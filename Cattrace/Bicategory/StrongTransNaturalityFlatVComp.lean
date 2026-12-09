import Cattrace.Bicategory.StrongTransNaturalityFlat

/-!
# The flattening of a vertical composite of cell families

(G2 hand hb; brick for `lem_three_block_openings_sort_bot_levels`, H-B.) MS's `CompCells F G` (`StrongTransNaturalityFlat`) is a family of
cells `cell f : F f ⊙ app b ≅ app a ⊙ G f` with the composition law of a strong transformation, and `flat σ w` pastes the cells at the
letters of a word `w`. Two such families `σ : F → G`, `τ : G → H` compose vertically (`vcomp`: components composed, the cell at `f` the
pasting of `σ`'s and `τ`'s), and the flattening of the composite is the pasting of the two flattenings (`flat_vcomp`, `flatIso_vcomp`):
`flat (σ ⋆ τ) w = a°⁻¹ ; (flat σ w ▷ τ) ; a° ; (σ ◁ flat τ w) ; a°⁻¹`. Read at a word of letters, the left side is COLUMN-major (every
letter passed by `σ` and `τ` before the next letter) and the right side ROW-major (`σ` passes every letter, then `τ`); the identity is the
regrouping by `whisker_exchange` the sorting lemmas need between the flat cells `k9FlatPair⁻¹ … k12FlatPair⁻¹` of the bottom route (row-major,
`BoxMoveGenericCellsFlat`) and the column cells of the canonical words. Generic over bicategories.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

namespace Cattrace.Pseudofunctor.CompCells

open Cattrace.Pseudofunctor.StrongTrans (Word)

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {C : Type u₂} [Bicategory.{w₂, v₂} C]
variable {F G H : A ⥤ᵖ C}

/-- The vertical composite of two families of cells: components `σ.app a ⊙ τ.app a`, cell at `f` the pasting
`a°⁻¹ ; (σ.cell f ▷ τ.app) ; a° ; (σ.app ◁ τ.cell f) ; a°⁻¹`. The composition law follows from the two laws: the constraints of `G` meet
in the middle and cancel, and `σ.cell f` passes `τ.cell g` by `whisker_exchange`. -/
def vcomp (σ : CompCells F G) (τ : CompCells G H) : CompCells F H where
  app a := σ.app a ≫ τ.app a
  cell f := (α_ _ _ _).symm ≪≫ whiskerRightIso (σ.cell f) (τ.app _) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (σ.app _) (τ.cell f) ≪≫ (α_ _ _ _).symm
  cell_comp {a b c} f g := by
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, σ.cell_comp, τ.cell_comp,
      comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    have hc : (σ.app a ◁ (G.mapComp f g).inv) ▷ τ.app c ≫ (α_ (σ.app a) (G.map (f ≫ g)) (τ.app c)).hom ≫
        σ.app a ◁ ((G.mapComp f g).hom ▷ τ.app c) = (α_ (σ.app a) (G.map f ≫ G.map g) (τ.app c)).hom := by
      rw [associator_naturality_middle_assoc, ← whiskerLeft_comp, inv_hom_whiskerRight, whiskerLeft_id, Category.comp_id]
    rw [reassoc_of% hc]
    calc _ = ((α_ (F.map (f ≫ g)) (σ.app c) (τ.app c)).inv ≫ ((F.mapComp f g).hom ▷ σ.app c) ▷ τ.app c ≫
            (α_ (F.map f) (F.map g) (σ.app c)).hom ▷ τ.app c ≫ (F.map f ◁ (σ.cell g).hom) ▷ τ.app c ≫
            (α_ (F.map f) (σ.app b) (G.map g)).inv ▷ τ.app c ≫ (α_ (F.map f ≫ σ.app b) (G.map g) (τ.app c)).hom) ≫
          ((σ.cell f).hom ▷ (G.map g ≫ τ.app c) ≫ (σ.app a ≫ G.map f) ◁ (τ.cell g).hom) ≫
          ((α_ (σ.app a) (G.map f) (τ.app b ≫ H.map g)).hom ≫ σ.app a ◁ (α_ (G.map f) (τ.app b) (H.map g)).inv ≫
            σ.app a ◁ ((τ.cell f).hom ▷ H.map g) ≫ σ.app a ◁ (α_ (τ.app a) (H.map f) (H.map g)).hom ≫
            σ.app a ◁ (τ.app a ◁ (H.mapComp f g).inv) ≫ (α_ (σ.app a) (τ.app a) (H.map (f ≫ g))).inv) := by
          bicategory
      _ = _ := by
          rw [← whisker_exchange]; bicategory

@[simp] theorem vcomp_app (σ : CompCells F G) (τ : CompCells G H) (a : A) : (σ.vcomp τ).app a = σ.app a ≫ τ.app a := rfl

theorem vcomp_cell (σ : CompCells F G) (τ : CompCells G H) {a b : A} (f : a ⟶ b) :
    (σ.vcomp τ).cell f =
      (α_ _ _ _).symm ≪≫ whiskerRightIso (σ.cell f) (τ.app b) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (σ.app a) (τ.cell f) ≪≫ (α_ _ _ _).symm := rfl

/-- The flattening of a vertical composite is the pasting of the flattenings: column-major equals row-major. -/
theorem flat_vcomp (σ : CompCells F G) (τ : CompCells G H) : ∀ {a b : A} (w : Word a b),
    (σ.vcomp τ).flat w =
      (α_ _ _ _).inv ≫ σ.flat w ▷ τ.app b ≫ (α_ _ _ _).hom ≫ σ.app a ◁ τ.flat w ≫ (α_ _ _ _).inv
  | _, _, .of f => by
      simp only [flat_of, vcomp_cell, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
      rfl
  | a, c, .comp (b := b) w₁ w₂ => by
      rw [flat_comp, flat_comp, flat_comp, flat_vcomp σ τ w₁, flat_vcomp σ τ w₂]
      dsimp only [wordSplit_comp, vcomp_app]
      calc _ = (α_ (wordSplit F w₁) (wordSplit F w₂) (σ.app c ≫ τ.app c)).hom ≫
            wordSplit F w₁ ◁ ((α_ (wordSplit F w₂) (σ.app c) (τ.app c)).inv ≫ σ.flat w₂ ▷ τ.app c ≫
              (α_ (σ.app b) (wordSplit G w₂) (τ.app c)).hom) ≫
            (α_ (wordSplit F w₁) (σ.app b) (wordSplit G w₂ ≫ τ.app c)).inv ≫
            ((wordSplit F w₁ ≫ σ.app b) ◁ τ.flat w₂ ≫ σ.flat w₁ ▷ (τ.app b ≫ wordSplit H w₂)) ≫
            (α_ (σ.app a) (wordSplit G w₁) (τ.app b ≫ wordSplit H w₂)).hom ≫
            σ.app a ◁ ((α_ (wordSplit G w₁) (τ.app b) (wordSplit H w₂)).inv ≫ τ.flat w₁ ▷ wordSplit H w₂ ≫
              (α_ (τ.app a) (wordSplit H w₁) (wordSplit H w₂)).hom) ≫
            (α_ (σ.app a) (τ.app a) (wordSplit H w₁ ≫ wordSplit H w₂)).inv := by
            bicategory
        _ = _ := by
            rw [whisker_exchange]; bicategory

/-- `flat_vcomp` as an equality of isomorphisms. -/
theorem flatIso_vcomp (σ : CompCells F G) (τ : CompCells G H) {a b : A} (w : Word a b) :
    (σ.vcomp τ).flatIso w =
      (α_ _ _ _).symm ≪≫ whiskerRightIso (σ.flatIso w) (τ.app b) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (σ.app a) (τ.flatIso w) ≪≫ (α_ _ _ _).symm :=
  Iso.ext (by
    simp only [flatIso_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
    exact flat_vcomp σ τ w)

end Cattrace.Pseudofunctor.CompCells
