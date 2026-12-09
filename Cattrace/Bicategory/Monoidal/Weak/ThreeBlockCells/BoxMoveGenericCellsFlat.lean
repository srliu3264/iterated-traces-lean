import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCellsComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCellsComp

/-!
# S2 toolkit (12): the box-moving cells `k9Gen`-`k12Gen` at a bracketed composite, flattened

The bottom-route analogue of `KappaGenericCellsComp` (bc/MS): the generic box-moving cells `k9Gen f W`, `k10Gen E f W`,
`k11Gen A' A f W`, `k12Gen A' A f W` (`BoxMoveGenericCells`) as families of cells with the composition law
(`Cattrace.Pseudofunctor.CompCells`, `StrongTransNaturalityFlat`), so that the kit's `cell_eval_inv` gives each cell at a bracketed
composite `w` (the seven factors of the box `G = N ⊙ (T_P ⊙ Q)` of `κ^{(b)}`, step S2 of `lem_three_block_openings_sort_bot`) in ONE
rewrite: the tensorators splitting the box behind, the cells at the factors (first factor first — `R`, `E'`, `a`, `a•` move RIGHT past the
box), the tensorators merging in front. The kit's cells have the orientation "`F f ⊙ app ≅ app ⊙ G f`" (the strand moves left), the
box-moving cells the opposite one, so the structures take `(k*Gen …).symm` as their cells and the laws are `k9Gen_comp` … `k12Gen_comp`
inverted (`BoxMoveGenericCells`, `BoxMoveGenericCellsComp`); the pseudofunctors are the slot composites `(tensorRight V).comp (tensorRight W)`
(`TensorWith`), whose constraints are `tensorRightComp` (`tensorRight_mapComp_eq`). Object-explicit word aliases as bc's `wordR`/`wordLR`.
Every cell genuine; `[MonoidalBicategoryStruct B]` (`k10` over `MonoidalBicategoryWeak`). G4 hand SB (text protocol for G2), 2026-11-14.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

section Words

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- `w` mapped factor by factor by `(− ⊗ 𝟙 V) ⊗ 𝟙 W` (`wordSplit ((tensorRight V).comp (tensorRight W)) w`), objects written out. -/
abbrev wordRR (V W : B) {X Y : B} (w : Word X Y) : (X ⊗ V) ⊗ W ⟶ (Y ⊗ V) ⊗ W :=
  wordSplit ((tensorRight V).comp (tensorRight W)) w

/-- `w` mapped factor by factor by `((− ⊗ 𝟙 A') ⊗ 𝟙 A) ⊗ 𝟙 W`, objects written out. -/
abbrev wordRRR (A' A W : B) {X Y : B} (w : Word X Y) : ((X ⊗ A') ⊗ A) ⊗ W ⟶ ((Y ⊗ A') ⊗ A) ⊗ W :=
  wordSplit (((tensorRight A').comp (tensorRight A)).comp (tensorRight W)) w

/-- The tensorators splitting `(w.eval ⊗ 𝟙 V) ⊗ 𝟙 W` along the tree, 1-cells written out. -/
abbrev splitRR (V W : B) {X Y : B} (w : Word X Y) : ((w.eval ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 W) ≅ wordRR V W w :=
  wordSplitIso ((tensorRight V).comp (tensorRight W)) w

/-- The tensorators splitting `((w.eval ⊗ 𝟙 A') ⊗ 𝟙 A) ⊗ 𝟙 W` along the tree, 1-cells written out. -/
abbrev splitRRR (A' A W : B) {X Y : B} (w : Word X Y) :
    (((w.eval ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≅ wordRRR A' A W w :=
  wordSplitIso (((tensorRight A').comp (tensorRight A)).comp (tensorRight W)) w

end Words

section K9

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- `k9Gen_comp` inverted, in the shape of the kit's composition law (the cell at `g` first, then the cell at `f`; the constraints of
`(− ⊗ U_I) ⊗ 𝟙 W` in front, of `− ⊗ 𝟙 W` behind). -/
theorem k9Gen_comp_inv {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) (W : B) :
    (k9Gen (f ≫ g) W).inv =
      ((tensorFun B).map₂ ((tensorRightComp f g (unitObj B)).inv ×ₘ 𝟙 (𝟙 W)) ≫
          (tensorRightComp (f ⊗ₘ 𝟙 (unitObj B)) (g ⊗ₘ 𝟙 (unitObj B)) W).inv) ▷ (runit Z ⊗ₘ 𝟙 W) ≫
        (α_ _ _ _).hom ≫ ((f ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ◁ (k9Gen g W).inv ≫ (α_ _ _ _).inv ≫
        (k9Gen f W).inv ▷ (g ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫ (runit X ⊗ₘ 𝟙 W) ◁ (tensorRightComp f g W).hom := by
  have hc : (tensorFun B).map₂ (((tensorRightComp f g (unitObj B)).hom ×ₘ 𝟙 (𝟙 W) :
        ((f ⊗ₘ 𝟙 (unitObj B)) ≫ (g ⊗ₘ 𝟙 (unitObj B))) ×ₘ 𝟙 W ⟶ ((f ≫ g) ⊗ₘ 𝟙 (unitObj B)) ×ₘ 𝟙 W)) ▷
          (runit Z ⊗ₘ 𝟙 W) ≫
      (tensorFun B).map₂ (((tensorRightComp f g (unitObj B)).inv ×ₘ 𝟙 (𝟙 W) :
        ((f ≫ g) ⊗ₘ 𝟙 (unitObj B)) ×ₘ 𝟙 W ⟶ ((f ⊗ₘ 𝟙 (unitObj B)) ≫ (g ⊗ₘ 𝟙 (unitObj B))) ×ₘ 𝟙 W)) ▷
          (runit Z ⊗ₘ 𝟙 W) = 𝟙 _ := by
    rw [← comp_whiskerRight, ← PrelaxFunctor.map₂_comp]
    have e : ((tensorRightComp f g (unitObj B)).hom ×ₘ 𝟙 (𝟙 W) :
          ((f ⊗ₘ 𝟙 (unitObj B)) ≫ (g ⊗ₘ 𝟙 (unitObj B))) ×ₘ 𝟙 W ⟶ ((f ≫ g) ⊗ₘ 𝟙 (unitObj B)) ×ₘ 𝟙 W) ≫
        ((tensorRightComp f g (unitObj B)).inv ×ₘ 𝟙 (𝟙 W) :
          ((f ≫ g) ⊗ₘ 𝟙 (unitObj B)) ×ₘ 𝟙 W ⟶ ((f ⊗ₘ 𝟙 (unitObj B)) ≫ (g ⊗ₘ 𝟙 (unitObj B))) ×ₘ 𝟙 W) = 𝟙 _ :=
      Prod.ext (by simp) (by simp)
    rw [e, PrelaxFunctor.map₂_id, id_whiskerRight]
  rw [← cancel_epi (k9Gen (f ≫ g) W).hom, Iso.hom_inv_id, k9Gen_comp]
  simp only [Category.assoc, comp_whiskerRight, reassoc_of% hc, hom_inv_whiskerRight_assoc,
    Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc, whiskerLeft_inv_hom]

/-- (k9) as a family of cells with the composition law: between `(− ⊗ U_I) ⊗ 𝟙 W` and `− ⊗ 𝟙 W`, components `R_X ⊗ 𝟙 W`, cells
`(k9Gen f W).symm` (the kit's orientation), law `k9Gen_comp_inv`. -/
@[reducible] def k9Cells (W : B) :
    Cattrace.Pseudofunctor.CompCells ((tensorRight (unitObj B)).comp (tensorRight W)) (tensorRight W) where
  app X := runit X ⊗ₘ 𝟙 W
  cell f := (k9Gen f W).symm
  cell_comp f g := by
    simp only [Pseudofunctor.comp_mapComp, tensorRight_mapComp_eq]
    exact k9Gen_comp_inv f g W

@[simp] theorem k9Cells_app (W X : B) : (k9Cells W).app X = runit X ⊗ₘ 𝟙 W := rfl

@[simp] theorem k9Cells_cell (W : B) {X Y : B} (f : X ⟶ Y) : (k9Cells W).cell f = (k9Gen f W).symm := rfl

/-- The cells `(k9Gen fᵢ W).symm` at the factors of `w`, pasted (`(k9Cells W).flatIso w`), 1-cells written out. -/
abbrev k9FlatB (W : B) {X Y : B} (w : Word X Y) :
    wordRR (unitObj B) W w ≫ (runit Y ⊗ₘ 𝟙 W) ≅ (runit X ⊗ₘ 𝟙 W) ≫ wordR W w :=
  (k9Cells W).flatIso w

/-- (k9) at a bracketed composite `w`, flattened (`CompCells.cell_eval_inv`): the tensorators splitting `w.eval ⊗ 𝟙 W` behind
`R_X ⊗ 𝟙 W`, the cells `k9Gen fᵢ W` at the factors (first factor first), the tensorators merging `(fᵢ ⊗ U_I) ⊗ 𝟙 W` in front of
`R_Y ⊗ 𝟙 W`. -/
theorem k9Gen_eval_hom {X Y : B} (w : Word X Y) (W : B) :
    (k9Gen w.eval W).hom =
      (runit X ⊗ₘ 𝟙 W) ◁ (splitRight W w).hom ≫ (k9FlatB W w).inv ≫
        (splitRR (unitObj B) W w).inv ▷ (runit Y ⊗ₘ 𝟙 W) :=
  (k9Cells W).cell_eval_inv w

end K9

section K10

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `k10Gen_comp` inverted, in the shape of the kit's composition law. -/
theorem k10Gen_comp_inv {V V' : B} (E : V ⟶ V') {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) (W : B) :
    (k10Gen E (f ≫ g) W).inv =
      ((tensorFun B).map₂ ((tensorRightComp f g V).inv ×ₘ 𝟙 (𝟙 W)) ≫
          (tensorRightComp (f ⊗ₘ 𝟙 V) (g ⊗ₘ 𝟙 V) W).inv) ▷ ((𝟙 Z ⊗ₘ E) ⊗ₘ 𝟙 W) ≫
        (α_ _ _ _).hom ≫ ((f ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 W) ◁ (k10Gen E g W).inv ≫ (α_ _ _ _).inv ≫
        (k10Gen E f W).inv ▷ ((g ⊗ₘ 𝟙 V') ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
        ((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ ((tensorRightComp (f ⊗ₘ 𝟙 V') (g ⊗ₘ 𝟙 V') W).hom ≫
          (tensorFun B).map₂ ((tensorRightComp f g V').hom ×ₘ 𝟙 (𝟙 W))) := by
  have hc : (tensorFun B).map₂ (((tensorRightComp f g V).hom ×ₘ 𝟙 (𝟙 W) :
        ((f ⊗ₘ 𝟙 V) ≫ (g ⊗ₘ 𝟙 V)) ×ₘ 𝟙 W ⟶ ((f ≫ g) ⊗ₘ 𝟙 V) ×ₘ 𝟙 W)) ▷ ((𝟙 Z ⊗ₘ E) ⊗ₘ 𝟙 W) ≫
      (tensorFun B).map₂ (((tensorRightComp f g V).inv ×ₘ 𝟙 (𝟙 W) :
        ((f ≫ g) ⊗ₘ 𝟙 V) ×ₘ 𝟙 W ⟶ ((f ⊗ₘ 𝟙 V) ≫ (g ⊗ₘ 𝟙 V)) ×ₘ 𝟙 W)) ▷ ((𝟙 Z ⊗ₘ E) ⊗ₘ 𝟙 W) = 𝟙 _ := by
    rw [← comp_whiskerRight, ← PrelaxFunctor.map₂_comp]
    have e : ((tensorRightComp f g V).hom ×ₘ 𝟙 (𝟙 W) :
          ((f ⊗ₘ 𝟙 V) ≫ (g ⊗ₘ 𝟙 V)) ×ₘ 𝟙 W ⟶ ((f ≫ g) ⊗ₘ 𝟙 V) ×ₘ 𝟙 W) ≫
        ((tensorRightComp f g V).inv ×ₘ 𝟙 (𝟙 W) :
          ((f ≫ g) ⊗ₘ 𝟙 V) ×ₘ 𝟙 W ⟶ ((f ⊗ₘ 𝟙 V) ≫ (g ⊗ₘ 𝟙 V)) ×ₘ 𝟙 W) = 𝟙 _ := Prod.ext (by simp) (by simp)
    rw [e, PrelaxFunctor.map₂_id, id_whiskerRight]
  have hc' : ((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ (tensorFun B).map₂ (((tensorRightComp f g V').inv ×ₘ 𝟙 (𝟙 W) :
        ((f ≫ g) ⊗ₘ 𝟙 V') ×ₘ 𝟙 W ⟶ ((f ⊗ₘ 𝟙 V') ≫ (g ⊗ₘ 𝟙 V')) ×ₘ 𝟙 W)) ≫
      ((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ (tensorFun B).map₂ (((tensorRightComp f g V').hom ×ₘ 𝟙 (𝟙 W) :
        ((f ⊗ₘ 𝟙 V') ≫ (g ⊗ₘ 𝟙 V')) ×ₘ 𝟙 W ⟶ ((f ≫ g) ⊗ₘ 𝟙 V') ×ₘ 𝟙 W)) = 𝟙 _ := by
    rw [← whiskerLeft_comp, ← PrelaxFunctor.map₂_comp]
    have e : ((tensorRightComp f g V').inv ×ₘ 𝟙 (𝟙 W) :
          ((f ≫ g) ⊗ₘ 𝟙 V') ×ₘ 𝟙 W ⟶ ((f ⊗ₘ 𝟙 V') ≫ (g ⊗ₘ 𝟙 V')) ×ₘ 𝟙 W) ≫
        ((tensorRightComp f g V').hom ×ₘ 𝟙 (𝟙 W) :
          ((f ⊗ₘ 𝟙 V') ≫ (g ⊗ₘ 𝟙 V')) ×ₘ 𝟙 W ⟶ ((f ≫ g) ⊗ₘ 𝟙 V') ×ₘ 𝟙 W) = 𝟙 _ := Prod.ext (by simp) (by simp)
    rw [e, PrelaxFunctor.map₂_id, whiskerLeft_id]
  rw [← cancel_epi (k10Gen E (f ≫ g) W).hom, Iso.hom_inv_id, k10Gen_comp]
  simp only [Category.assoc, comp_whiskerRight, whiskerLeft_comp, reassoc_of% hc, hom_inv_whiskerRight_assoc,
    Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc, whiskerLeft_inv_hom_assoc, hc']

/-- (k10) as a family of cells with the composition law: between `(− ⊗ U_V) ⊗ 𝟙 W` and `(− ⊗ U_{V'}) ⊗ 𝟙 W`, components
`(U_X ⊗ E) ⊗ 𝟙 W`, cells `(k10Gen E f W).symm`, law `k10Gen_comp_inv`. -/
@[reducible] def k10Cells {V V' : B} (E : V ⟶ V') (W : B) :
    Cattrace.Pseudofunctor.CompCells ((tensorRight V).comp (tensorRight W)) ((tensorRight V').comp (tensorRight W)) where
  app X := (𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 W
  cell f := (k10Gen E f W).symm
  cell_comp f g := by
    simp only [Pseudofunctor.comp_mapComp, tensorRight_mapComp_eq]
    exact k10Gen_comp_inv E f g W

@[simp] theorem k10Cells_app {V V' : B} (E : V ⟶ V') (W X : B) : (k10Cells E W).app X = (𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 W := rfl

@[simp] theorem k10Cells_cell {V V' : B} (E : V ⟶ V') (W : B) {X Y : B} (f : X ⟶ Y) :
    (k10Cells E W).cell f = (k10Gen E f W).symm := rfl

/-- The cells `(k10Gen E fᵢ W).symm` at the factors of `w`, pasted, 1-cells written out. -/
abbrev k10FlatB {V V' : B} (E : V ⟶ V') {X Y : B} (w : Word X Y) (W : B) :
    wordRR V W w ≫ ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) ≅ ((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ wordRR V' W w :=
  (k10Cells E W).flatIso w

/-- (k10) at a bracketed composite `w`, flattened (`CompCells.cell_eval_inv`). -/
theorem k10Gen_eval_hom {V V' : B} (E : V ⟶ V') {X Y : B} (w : Word X Y) (W : B) :
    (k10Gen E w.eval W).hom =
      ((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ (splitRR V' W w).hom ≫ (k10FlatB E w W).inv ≫
        (splitRR V W w).inv ▷ ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) :=
  (k10Cells E W).cell_eval_inv w

end K10

section K11K12

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- The slot-lift cancellation `⊗.map₂ (χ.hom ×ₘ 𝟙) ≫ ⊗.map₂ (χ.inv ×ₘ 𝟙) = 𝟙` for `χ = tensorRightComp f g V`, used below. -/
theorem map₂_tensorRightComp_hom_inv {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) (V : B) (U : B) :
    (tensorFun B).map₂ (((tensorRightComp f g V).hom ×ₘ 𝟙 (𝟙 U) :
        ((f ⊗ₘ 𝟙 V) ≫ (g ⊗ₘ 𝟙 V)) ×ₘ 𝟙 U ⟶ ((f ≫ g) ⊗ₘ 𝟙 V) ×ₘ 𝟙 U)) ≫
      (tensorFun B).map₂ (((tensorRightComp f g V).inv ×ₘ 𝟙 (𝟙 U) :
        ((f ≫ g) ⊗ₘ 𝟙 V) ×ₘ 𝟙 U ⟶ ((f ⊗ₘ 𝟙 V) ≫ (g ⊗ₘ 𝟙 V)) ×ₘ 𝟙 U)) = 𝟙 _ := by
  rw [← PrelaxFunctor.map₂_comp]
  have e : ((tensorRightComp f g V).hom ×ₘ 𝟙 (𝟙 U) :
        ((f ⊗ₘ 𝟙 V) ≫ (g ⊗ₘ 𝟙 V)) ×ₘ 𝟙 U ⟶ ((f ≫ g) ⊗ₘ 𝟙 V) ×ₘ 𝟙 U) ≫
      ((tensorRightComp f g V).inv ×ₘ 𝟙 (𝟙 U) :
        ((f ≫ g) ⊗ₘ 𝟙 V) ×ₘ 𝟙 U ⟶ ((f ⊗ₘ 𝟙 V) ≫ (g ⊗ₘ 𝟙 V)) ×ₘ 𝟙 U) = 𝟙 _ := Prod.ext (by simp) (by simp)
  rw [e, PrelaxFunctor.map₂_id]

/-- The inverse-first form of `map₂_tensorRightComp_hom_inv`. -/
theorem map₂_tensorRightComp_inv_hom {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) (V : B) (U : B) :
    (tensorFun B).map₂ (((tensorRightComp f g V).inv ×ₘ 𝟙 (𝟙 U) :
        ((f ≫ g) ⊗ₘ 𝟙 V) ×ₘ 𝟙 U ⟶ ((f ⊗ₘ 𝟙 V) ≫ (g ⊗ₘ 𝟙 V)) ×ₘ 𝟙 U)) ≫
      (tensorFun B).map₂ (((tensorRightComp f g V).hom ×ₘ 𝟙 (𝟙 U) :
        ((f ⊗ₘ 𝟙 V) ≫ (g ⊗ₘ 𝟙 V)) ×ₘ 𝟙 U ⟶ ((f ≫ g) ⊗ₘ 𝟙 V) ×ₘ 𝟙 U)) = 𝟙 _ := by
  rw [← PrelaxFunctor.map₂_comp]
  have e : ((tensorRightComp f g V).inv ×ₘ 𝟙 (𝟙 U) :
        ((f ≫ g) ⊗ₘ 𝟙 V) ×ₘ 𝟙 U ⟶ ((f ⊗ₘ 𝟙 V) ≫ (g ⊗ₘ 𝟙 V)) ×ₘ 𝟙 U) ≫
      ((tensorRightComp f g V).hom ×ₘ 𝟙 (𝟙 U) :
        ((f ⊗ₘ 𝟙 V) ≫ (g ⊗ₘ 𝟙 V)) ×ₘ 𝟙 U ⟶ ((f ≫ g) ⊗ₘ 𝟙 V) ×ₘ 𝟙 U) = 𝟙 _ := Prod.ext (by simp) (by simp)
  rw [e, PrelaxFunctor.map₂_id]

/-- `k11Gen_comp` inverted, in the shape of the kit's composition law. -/
theorem k11Gen_comp_inv (A' A : B) {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) (W : B) :
    (k11Gen A' A (f ≫ g) W).inv =
      ((tensorFun B).map₂ (((tensorFun B).map₂ ((tensorRightComp f g A').inv ×ₘ 𝟙 (𝟙 A)) ≫
            (tensorRightComp (f ⊗ₘ 𝟙 A') (g ⊗ₘ 𝟙 A') A).inv) ×ₘ 𝟙 (𝟙 W)) ≫
          (tensorRightComp ((f ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ((g ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) W).inv) ▷ (assoc Z A' A ⊗ₘ 𝟙 W) ≫
        (α_ _ _ _).hom ≫ (((f ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ◁ (k11Gen A' A g W).inv ≫ (α_ _ _ _).inv ≫
        (k11Gen A' A f W).inv ▷ ((g ⊗ₘ 𝟙 (A' ⊗ A)) ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
        (assoc X A' A ⊗ₘ 𝟙 W) ◁ ((tensorRightComp (f ⊗ₘ 𝟙 (A' ⊗ A)) (g ⊗ₘ 𝟙 (A' ⊗ A)) W).hom ≫
          (tensorFun B).map₂ ((tensorRightComp f g (A' ⊗ A)).hom ×ₘ 𝟙 (𝟙 W))) := by
  have hc : (tensorFun B).map₂ ((((tensorRightComp (f ⊗ₘ 𝟙 A') (g ⊗ₘ 𝟙 A') A).hom ≫
          (tensorFun B).map₂ ((tensorRightComp f g A').hom ×ₘ 𝟙 (𝟙 A))) ×ₘ 𝟙 (𝟙 W) :
          (((f ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ≫ ((g ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A)) ×ₘ 𝟙 W ⟶ (((f ≫ g) ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ×ₘ 𝟙 W)) ▷
          (assoc Z A' A ⊗ₘ 𝟙 W) ≫
      (tensorFun B).map₂ ((((tensorFun B).map₂ ((tensorRightComp f g A').inv ×ₘ 𝟙 (𝟙 A)) ≫
          (tensorRightComp (f ⊗ₘ 𝟙 A') (g ⊗ₘ 𝟙 A') A).inv) ×ₘ 𝟙 (𝟙 W) :
          (((f ≫ g) ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ×ₘ 𝟙 W ⟶ (((f ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ≫ ((g ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A)) ×ₘ 𝟙 W)) ▷
          (assoc Z A' A ⊗ₘ 𝟙 W) = 𝟙 _ := by
    rw [← comp_whiskerRight, ← PrelaxFunctor.map₂_comp]
    have e1 := map₂_tensorRightComp_hom_inv f g A' A
    have e : (((tensorRightComp (f ⊗ₘ 𝟙 A') (g ⊗ₘ 𝟙 A') A).hom ≫
          (tensorFun B).map₂ ((tensorRightComp f g A').hom ×ₘ 𝟙 (𝟙 A))) ×ₘ 𝟙 (𝟙 W) :
          (((f ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ≫ ((g ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A)) ×ₘ 𝟙 W ⟶ (((f ≫ g) ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ×ₘ 𝟙 W) ≫
        (((tensorFun B).map₂ ((tensorRightComp f g A').inv ×ₘ 𝟙 (𝟙 A)) ≫
          (tensorRightComp (f ⊗ₘ 𝟙 A') (g ⊗ₘ 𝟙 A') A).inv) ×ₘ 𝟙 (𝟙 W) :
          (((f ≫ g) ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ×ₘ 𝟙 W ⟶ (((f ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ≫ ((g ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A)) ×ₘ 𝟙 W) = 𝟙 _ := by
      refine Prod.ext ?_ (by simp)
      simp [reassoc_of% e1]
    rw [e, PrelaxFunctor.map₂_id, id_whiskerRight]
  have hc' : (assoc X A' A ⊗ₘ 𝟙 W) ◁ (tensorFun B).map₂ (((tensorRightComp f g (A' ⊗ A)).inv ×ₘ 𝟙 (𝟙 W) :
        ((f ≫ g) ⊗ₘ 𝟙 (A' ⊗ A)) ×ₘ 𝟙 W ⟶ ((f ⊗ₘ 𝟙 (A' ⊗ A)) ≫ (g ⊗ₘ 𝟙 (A' ⊗ A))) ×ₘ 𝟙 W)) ≫
      (assoc X A' A ⊗ₘ 𝟙 W) ◁ (tensorFun B).map₂ (((tensorRightComp f g (A' ⊗ A)).hom ×ₘ 𝟙 (𝟙 W) :
        ((f ⊗ₘ 𝟙 (A' ⊗ A)) ≫ (g ⊗ₘ 𝟙 (A' ⊗ A))) ×ₘ 𝟙 W ⟶ ((f ≫ g) ⊗ₘ 𝟙 (A' ⊗ A)) ×ₘ 𝟙 W)) = 𝟙 _ := by
    rw [← whiskerLeft_comp, map₂_tensorRightComp_inv_hom, whiskerLeft_id]
  rw [← cancel_epi (k11Gen A' A (f ≫ g) W).hom, Iso.hom_inv_id, k11Gen_comp]
  simp only [Category.assoc, comp_whiskerRight, whiskerLeft_comp, reassoc_of% hc, hom_inv_whiskerRight_assoc,
    Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc, whiskerLeft_inv_hom_assoc, hc']

/-- (k11) as a family of cells with the composition law: between `((− ⊗ U_{A'}) ⊗ U_A) ⊗ 𝟙 W` and `(− ⊗ U_{A'⊗A}) ⊗ 𝟙 W`, components
`a_{X,A',A} ⊗ 𝟙 W`, cells `(k11Gen A' A f W).symm`, law `k11Gen_comp_inv`. -/
@[reducible] def k11Cells (A' A W : B) :
    Cattrace.Pseudofunctor.CompCells (((tensorRight A').comp (tensorRight A)).comp (tensorRight W))
      ((tensorRight (A' ⊗ A)).comp (tensorRight W)) where
  app X := assoc X A' A ⊗ₘ 𝟙 W
  cell f := (k11Gen A' A f W).symm
  cell_comp f g := by
    simp only [Pseudofunctor.comp_mapComp, tensorRight_mapComp_eq]
    exact k11Gen_comp_inv A' A f g W

@[simp] theorem k11Cells_app (A' A W X : B) : (k11Cells A' A W).app X = assoc X A' A ⊗ₘ 𝟙 W := rfl

@[simp] theorem k11Cells_cell (A' A W : B) {X Y : B} (f : X ⟶ Y) : (k11Cells A' A W).cell f = (k11Gen A' A f W).symm := rfl

/-- The cells `(k11Gen A' A fᵢ W).symm` at the factors of `w`, pasted, 1-cells written out. -/
abbrev k11FlatB (A' A : B) {X Y : B} (w : Word X Y) (W : B) :
    wordRRR A' A W w ≫ (assoc Y A' A ⊗ₘ 𝟙 W) ≅ (assoc X A' A ⊗ₘ 𝟙 W) ≫ wordRR (A' ⊗ A) W w :=
  (k11Cells A' A W).flatIso w

/-- (k11) at a bracketed composite `w`, flattened (`CompCells.cell_eval_inv`). -/
theorem k11Gen_eval_hom (A' A : B) {X Y : B} (w : Word X Y) (W : B) :
    (k11Gen A' A w.eval W).hom =
      (assoc X A' A ⊗ₘ 𝟙 W) ◁ (splitRR (A' ⊗ A) W w).hom ≫ (k11FlatB A' A w W).inv ≫
        (splitRRR A' A W w).inv ▷ (assoc Y A' A ⊗ₘ 𝟙 W) :=
  (k11Cells A' A W).cell_eval_inv w

/-- `k12Gen_comp` inverted, in the shape of the kit's composition law. -/
theorem k12Gen_comp_inv (A' A : B) {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) (W : B) :
    (k12Gen A' A (f ≫ g) W).inv =
      ((tensorFun B).map₂ ((tensorRightComp f g A').inv ×ₘ 𝟙 (𝟙 (A ⊗ W))) ≫
          (tensorRightComp (f ⊗ₘ 𝟙 A') (g ⊗ₘ 𝟙 A') (A ⊗ W)).inv) ▷ assocInv (Z ⊗ A') A W ≫
        (α_ _ _ _).hom ≫ ((f ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 (A ⊗ W)) ◁ (k12Gen A' A g W).inv ≫ (α_ _ _ _).inv ≫
        (k12Gen A' A f W).inv ▷ (((g ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
        assocInv (X ⊗ A') A W ◁ ((tensorRightComp ((f ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ((g ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) W).hom ≫
          (tensorFun B).map₂ (((tensorRightComp (f ⊗ₘ 𝟙 A') (g ⊗ₘ 𝟙 A') A).hom ≫
            (tensorFun B).map₂ ((tensorRightComp f g A').hom ×ₘ 𝟙 (𝟙 A))) ×ₘ 𝟙 (𝟙 W))) := by
  have hc : (tensorFun B).map₂ (((tensorRightComp f g A').hom ×ₘ 𝟙 (𝟙 (A ⊗ W)) :
        ((f ⊗ₘ 𝟙 A') ≫ (g ⊗ₘ 𝟙 A')) ×ₘ 𝟙 (A ⊗ W) ⟶ ((f ≫ g) ⊗ₘ 𝟙 A') ×ₘ 𝟙 (A ⊗ W))) ▷ assocInv (Z ⊗ A') A W ≫
      (tensorFun B).map₂ (((tensorRightComp f g A').inv ×ₘ 𝟙 (𝟙 (A ⊗ W)) :
        ((f ≫ g) ⊗ₘ 𝟙 A') ×ₘ 𝟙 (A ⊗ W) ⟶ ((f ⊗ₘ 𝟙 A') ≫ (g ⊗ₘ 𝟙 A')) ×ₘ 𝟙 (A ⊗ W))) ▷ assocInv (Z ⊗ A') A W =
      𝟙 _ := by
    rw [← comp_whiskerRight, map₂_tensorRightComp_hom_inv, id_whiskerRight]
  have hc' : assocInv (X ⊗ A') A W ◁
        (tensorFun B).map₂ (((tensorFun B).map₂ ((tensorRightComp f g A').inv ×ₘ 𝟙 (𝟙 A)) ×ₘ 𝟙 (𝟙 W) :
          (((f ≫ g) ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ×ₘ 𝟙 W ⟶ (((f ⊗ₘ 𝟙 A') ≫ (g ⊗ₘ 𝟙 A')) ⊗ₘ 𝟙 A) ×ₘ 𝟙 W)) ≫
      assocInv (X ⊗ A') A W ◁
        (tensorFun B).map₂ (((tensorRightComp (f ⊗ₘ 𝟙 A') (g ⊗ₘ 𝟙 A') A).inv ×ₘ 𝟙 (𝟙 W) :
          (((f ⊗ₘ 𝟙 A') ≫ (g ⊗ₘ 𝟙 A')) ⊗ₘ 𝟙 A) ×ₘ 𝟙 W ⟶ (((f ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ≫ ((g ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A)) ×ₘ 𝟙 W)) ≫
      assocInv (X ⊗ A') A W ◁
        (tensorFun B).map₂ ((((tensorRightComp (f ⊗ₘ 𝟙 A') (g ⊗ₘ 𝟙 A') A).hom ≫
            (tensorFun B).map₂ ((tensorRightComp f g A').hom ×ₘ 𝟙 (𝟙 A))) ×ₘ 𝟙 (𝟙 W) :
          (((f ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ≫ ((g ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A)) ×ₘ 𝟙 W ⟶ (((f ≫ g) ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ×ₘ 𝟙 W)) = 𝟙 _ := by
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
    have e1 := map₂_tensorRightComp_inv_hom f g A' A
    have e : ((tensorFun B).map₂ ((tensorRightComp f g A').inv ×ₘ 𝟙 (𝟙 A)) ×ₘ 𝟙 (𝟙 W) :
          (((f ≫ g) ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ×ₘ 𝟙 W ⟶ (((f ⊗ₘ 𝟙 A') ≫ (g ⊗ₘ 𝟙 A')) ⊗ₘ 𝟙 A) ×ₘ 𝟙 W) ≫
        ((tensorRightComp (f ⊗ₘ 𝟙 A') (g ⊗ₘ 𝟙 A') A).inv ×ₘ 𝟙 (𝟙 W) :
          (((f ⊗ₘ 𝟙 A') ≫ (g ⊗ₘ 𝟙 A')) ⊗ₘ 𝟙 A) ×ₘ 𝟙 W ⟶ (((f ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ≫ ((g ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A)) ×ₘ 𝟙 W) ≫
        (((tensorRightComp (f ⊗ₘ 𝟙 A') (g ⊗ₘ 𝟙 A') A).hom ≫
            (tensorFun B).map₂ ((tensorRightComp f g A').hom ×ₘ 𝟙 (𝟙 A))) ×ₘ 𝟙 (𝟙 W) :
          (((f ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ≫ ((g ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A)) ×ₘ 𝟙 W ⟶ (((f ≫ g) ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ×ₘ 𝟙 W) = 𝟙 _ := by
      refine Prod.ext ?_ (by simp)
      simp [e1]
    rw [e, PrelaxFunctor.map₂_id, whiskerLeft_id]
  rw [← cancel_epi (k12Gen A' A (f ≫ g) W).hom, Iso.hom_inv_id, k12Gen_comp]
  simp only [Category.assoc, comp_whiskerRight, whiskerLeft_comp, reassoc_of% hc, hom_inv_whiskerRight_assoc,
    Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc, whiskerLeft_inv_hom_assoc, hc']

/-- (k12) as a family of cells with the composition law: between `(− ⊗ U_{A'}) ⊗ U_{A⊗W}` and `((− ⊗ U_{A'}) ⊗ U_A) ⊗ 𝟙 W`, components
`a•_{X⊗A',A,W}`, cells `(k12Gen A' A f W).symm`, law `k12Gen_comp_inv`. -/
@[reducible] def k12Cells (A' A W : B) :
    Cattrace.Pseudofunctor.CompCells ((tensorRight A').comp (tensorRight (A ⊗ W)))
      (((tensorRight A').comp (tensorRight A)).comp (tensorRight W)) where
  app X := assocInv (X ⊗ A') A W
  cell f := (k12Gen A' A f W).symm
  cell_comp f g := by
    simp only [Pseudofunctor.comp_mapComp, tensorRight_mapComp_eq]
    exact k12Gen_comp_inv A' A f g W

@[simp] theorem k12Cells_app (A' A W X : B) : (k12Cells A' A W).app X = assocInv (X ⊗ A') A W := rfl

@[simp] theorem k12Cells_cell (A' A W : B) {X Y : B} (f : X ⟶ Y) : (k12Cells A' A W).cell f = (k12Gen A' A f W).symm := rfl

/-- The cells `(k12Gen A' A fᵢ W).symm` at the factors of `w`, pasted, 1-cells written out. -/
abbrev k12FlatB (A' A : B) {X Y : B} (w : Word X Y) (W : B) :
    wordRR A' (A ⊗ W) w ≫ assocInv (Y ⊗ A') A W ≅ assocInv (X ⊗ A') A W ≫ wordRRR A' A W w :=
  (k12Cells A' A W).flatIso w

/-- (k12) at a bracketed composite `w`, flattened (`CompCells.cell_eval_inv`). -/
theorem k12Gen_eval_hom (A' A : B) {X Y : B} (w : Word X Y) (W : B) :
    (k12Gen A' A w.eval W).hom =
      assocInv (X ⊗ A') A W ◁ (splitRRR A' A W w).hom ≫ (k12FlatB A' A w W).inv ≫
        (splitRR A' (A ⊗ W) w).inv ▷ assocInv (Y ⊗ A') A W :=
  (k12Cells A' A W).cell_eval_inv w

end K11K12

end Cattrace.MonoidalBicategory
