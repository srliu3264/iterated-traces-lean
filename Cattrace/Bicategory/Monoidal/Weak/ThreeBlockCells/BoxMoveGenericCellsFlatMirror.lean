import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCells2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SplitGenericCellsFlatMirror

/-!
# S2° toolkit (upper): the box-moving cells `k9MirrorGen`-`k12MirrorGen` at a bracketed composite, flattened

The mirror of G4 hand SB's `BoxMoveGenericCellsFlat` under the dictionary of `def_shadow_functor_either_side` (the slot `− ⊗ 𝟙 W ↔ 𝟙 W ⊗ₘ −`,
`tensorRight ↔ tensorLeft`, `tensorRightComp ↔ tensorLeftComp`, `R ↔ L`, `a ↔ a•`): the generic mirror box-moving cells `k9MirrorGen W f`,
`k10MirrorGen W E f` (`KappaMirrorGenericCells2`), `k11MirrorGen W Y A f`, `k12MirrorGen W Y A f` (`KappaMirrorGenericCells`) as families of
cells with the composition law (`Cattrace.Pseudofunctor.CompCells`, MS's `StrongTransNaturalityFlat`), so that the kit's `cell_eval_inv`
gives each cell at a bracketed composite `w` (the seven factors of the box `G = N ⊙ (T_P ⊙ Q)` of `κ°^{(b)}`, step S2° of
`lem_three_block_openings_sort_bot_upper_levels`) in ONE rewrite: the tensorators splitting the box behind, the cells at the factors (first
factor first — `L`, `E'`, `a•`, `a` move RIGHT past the box), the tensorators merging in front. The kit's cells have the orientation
"`F f ⊙ app ≅ app ⊙ G f`", the box-moving cells the opposite one, so the structures take `(k*MirrorGen …).symm` as their cells and the laws
are the landed composite laws in the kit's shape: `k9MirrorGen_comp_inv`, `k10MirrorGen_comp_inv` (new here, from the whiskered strong
transformations' `postcomp_naturality_comp` as `UpperCellsComp.w9Mirror_comp_inv`/`k10Mirror_comp_inv`, with the strand `W` free and the
constraint solved to the right), `k11MirrorGen_comp_inv_kit` (the landed `KappaMirrorGenericCells.k11MirrorGen_comp_inv` with its two split
whiskerings regrouped) and the landed `k12MirrorGen_comp_inv` as it is. The pseudofunctors are the slot composites
`(tensorLeft V).comp (tensorLeft W)` (`TensorWith`), whose constraints are `tensorLeftComp` (`tensorLeft_mapComp_eq`). Object-explicit word
aliases `wordLL`, `wordLLL`, `splitLL`, `splitLLL` as SB's `wordRR`, `wordRRR`, `splitRR`, `splitRRR`; `wordL`, `splitLeft` are those of
`SplitGenericCellsFlatMirror`. Every cell genuine; `[MonoidalBicategoryStruct B]` (`k10°` over `MonoidalBicategoryWeak`). G2 hand su, 2026-11-14;
registry `lean/.sandbox/G2/residue_design/BRICKS.md`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

section Words

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- `w` mapped factor by factor by `𝟙 W ⊗ₘ (𝟙 V ⊗ₘ −)` (`wordSplit ((tensorLeft V).comp (tensorLeft W)) w`), objects written out. Mirror of
`wordRR`. -/
abbrev wordLL (V W : B) {X Y : B} (w : Word X Y) : W ⊗ (V ⊗ X) ⟶ W ⊗ (V ⊗ Y) :=
  wordSplit ((tensorLeft V).comp (tensorLeft W)) w

/-- `w` mapped factor by factor by `𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 A ⊗ₘ −))`, objects written out. Mirror of `wordRRR`. -/
abbrev wordLLL (A Y W : B) {X Z : B} (w : Word X Z) : W ⊗ (Y ⊗ (A ⊗ X)) ⟶ W ⊗ (Y ⊗ (A ⊗ Z)) :=
  wordSplit (((tensorLeft A).comp (tensorLeft Y)).comp (tensorLeft W)) w

/-- The tensorators splitting `𝟙 W ⊗ₘ (𝟙 V ⊗ₘ w.eval)` along the tree, 1-cells written out. Mirror of `splitRR`. -/
abbrev splitLL (V W : B) {X Y : B} (w : Word X Y) : (𝟙 W ⊗ₘ (𝟙 V ⊗ₘ w.eval)) ≅ wordLL V W w :=
  wordSplitIso ((tensorLeft V).comp (tensorLeft W)) w

/-- The tensorators splitting `𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 A ⊗ₘ w.eval))` along the tree, 1-cells written out. Mirror of `splitRRR`. -/
abbrev splitLLL (A Y W : B) {X Z : B} (w : Word X Z) :
    (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 A ⊗ₘ w.eval))) ≅ wordLLL A Y W w :=
  wordSplitIso (((tensorLeft A).comp (tensorLeft Y)).comp (tensorLeft W)) w

/-- The slot-lift cancellation `⊗.map₂ (𝟙 ×ₘ χ.hom) ≫ ⊗.map₂ (𝟙 ×ₘ χ.inv) = 𝟙` for `χ = tensorLeftComp V f g`. Mirror of
`map₂_tensorRightComp_hom_inv`. -/
theorem map₂_tensorLeftComp_hom_inv (U V : B) {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (tensorFun B).map₂ ((𝟙 (𝟙 U) ×ₘ (tensorLeftComp V f g).hom :
        𝟙 U ×ₘ ((𝟙 V ⊗ₘ f) ≫ (𝟙 V ⊗ₘ g)) ⟶ 𝟙 U ×ₘ (𝟙 V ⊗ₘ (f ≫ g)))) ≫
      (tensorFun B).map₂ ((𝟙 (𝟙 U) ×ₘ (tensorLeftComp V f g).inv :
        𝟙 U ×ₘ (𝟙 V ⊗ₘ (f ≫ g)) ⟶ 𝟙 U ×ₘ ((𝟙 V ⊗ₘ f) ≫ (𝟙 V ⊗ₘ g)))) = 𝟙 _ := by
  rw [← PrelaxFunctor.map₂_comp]
  have e : (𝟙 (𝟙 U) ×ₘ (tensorLeftComp V f g).hom :
        𝟙 U ×ₘ ((𝟙 V ⊗ₘ f) ≫ (𝟙 V ⊗ₘ g)) ⟶ 𝟙 U ×ₘ (𝟙 V ⊗ₘ (f ≫ g))) ≫
      (𝟙 (𝟙 U) ×ₘ (tensorLeftComp V f g).inv :
        𝟙 U ×ₘ (𝟙 V ⊗ₘ (f ≫ g)) ⟶ 𝟙 U ×ₘ ((𝟙 V ⊗ₘ f) ≫ (𝟙 V ⊗ₘ g))) = 𝟙 _ := Prod.ext (by simp) (by simp)
  rw [e, PrelaxFunctor.map₂_id]

/-- The inverse-first form of `map₂_tensorLeftComp_hom_inv`. -/
theorem map₂_tensorLeftComp_inv_hom (U V : B) {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (tensorFun B).map₂ ((𝟙 (𝟙 U) ×ₘ (tensorLeftComp V f g).inv :
        𝟙 U ×ₘ (𝟙 V ⊗ₘ (f ≫ g)) ⟶ 𝟙 U ×ₘ ((𝟙 V ⊗ₘ f) ≫ (𝟙 V ⊗ₘ g)))) ≫
      (tensorFun B).map₂ ((𝟙 (𝟙 U) ×ₘ (tensorLeftComp V f g).hom :
        𝟙 U ×ₘ ((𝟙 V ⊗ₘ f) ≫ (𝟙 V ⊗ₘ g)) ⟶ 𝟙 U ×ₘ (𝟙 V ⊗ₘ (f ≫ g)))) = 𝟙 _ := by
  rw [← PrelaxFunctor.map₂_comp]
  have e : (𝟙 (𝟙 U) ×ₘ (tensorLeftComp V f g).inv :
        𝟙 U ×ₘ (𝟙 V ⊗ₘ (f ≫ g)) ⟶ 𝟙 U ×ₘ ((𝟙 V ⊗ₘ f) ≫ (𝟙 V ⊗ₘ g))) ≫
      (𝟙 (𝟙 U) ×ₘ (tensorLeftComp V f g).hom :
        𝟙 U ×ₘ ((𝟙 V ⊗ₘ f) ≫ (𝟙 V ⊗ₘ g)) ⟶ 𝟙 U ×ₘ (𝟙 V ⊗ₘ (f ≫ g))) = 𝟙 _ := Prod.ext (by simp) (by simp)
  rw [e, PrelaxFunctor.map₂_id]

end Words

section K9

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- S2° for `k9MirrorGen` at a composite `f ≫ g`, the constraint on the left (`StrongTrans.naturality_comp` of the whiskered `L`,
`UpperCellsComp.w9Mirror_comp_inv` with the strand `W` free): the constraints of `U_I ⊗ −` (`leftUnitSource_mapComp`: `tensorLeftComp I f g`)
read through `tensorLeft W` (`tensorLeft_mapComp_eq`). -/
theorem k9MirrorGen_comp_inv_h (W : B) {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (k9MirrorGen W (f ≫ g)).inv ≫ (𝟙 W ⊗ₘ lunit X) ◁ (tensorLeftComp W f g).inv =
      ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorLeftComp (unitObj B) f g).inv) ≫
          (tensorLeftComp W (𝟙 (unitObj B) ⊗ₘ f) (𝟙 (unitObj B) ⊗ₘ g)).inv) ▷ (𝟙 W ⊗ₘ lunit Z) ≫
        (α_ _ _ _).hom ≫ (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ f)) ◁ (k9MirrorGen W g).inv ≫ (α_ _ _ _).inv ≫
        (k9MirrorGen W f).inv ▷ (𝟙 W ⊗ₘ g) ≫ (α_ _ _ _).hom := by
  simp only [k9MirrorGen, Iso.symm_inv]
  have h := postcomp_naturality_comp (lunitEquiv B).hom (tensorLeft W) f g
  simp only [postcompNaturality, tensorLeft_mapComp_eq]
  simp only [tensorLeft_mapComp_eq, Iso.symm_hom, Iso.symm_inv, leftUnitSource_mapComp, Pseudofunctor.id_mapComp,
    Iso.refl_hom, tensorLeft_map₂] at h
  erw [PrelaxFunctor.map₂_id, Category.id_comp] at h
  exact h

/-- S2° for `k9MirrorGen` at a composite, in the shape of the kit's composition law (the constraint solved to the right). Mirror of
`k9Gen_comp_inv`. -/
theorem k9MirrorGen_comp_inv (W : B) {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (k9MirrorGen W (f ≫ g)).inv =
      ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorLeftComp (unitObj B) f g).inv) ≫
          (tensorLeftComp W (𝟙 (unitObj B) ⊗ₘ f) (𝟙 (unitObj B) ⊗ₘ g)).inv) ▷ (𝟙 W ⊗ₘ lunit Z) ≫
        (α_ _ _ _).hom ≫ (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ f)) ◁ (k9MirrorGen W g).inv ≫ (α_ _ _ _).inv ≫
        (k9MirrorGen W f).inv ▷ (𝟙 W ⊗ₘ g) ≫ (α_ _ _ _).hom ≫ (𝟙 W ⊗ₘ lunit X) ◁ (tensorLeftComp W f g).hom := by
  calc (k9MirrorGen W (f ≫ g)).inv
      = (k9MirrorGen W (f ≫ g)).inv ≫ (𝟙 W ⊗ₘ lunit X) ◁ (tensorLeftComp W f g).inv ≫
          (𝟙 W ⊗ₘ lunit X) ◁ (tensorLeftComp W f g).hom := by
        rw [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]
    _ = _ := by rw [reassoc_of% (k9MirrorGen_comp_inv_h W f g)]

/-- (k9°) as a family of cells with the composition law: between `𝟙 W ⊗ₘ (U_I ⊗ −)` and `𝟙 W ⊗ₘ −`, components `𝟙 W ⊗ₘ L_X`, cells
`(k9MirrorGen W f).symm` (the kit's orientation), law `k9MirrorGen_comp_inv`. Mirror of `k9Cells`. -/
@[reducible] def k9CellsMirror (W : B) :
    Cattrace.Pseudofunctor.CompCells ((tensorLeft (unitObj B)).comp (tensorLeft W)) (tensorLeft W) where
  app X := 𝟙 W ⊗ₘ lunit X
  cell f := (k9MirrorGen W f).symm
  cell_comp f g := by
    simp only [Pseudofunctor.comp_mapComp, tensorLeft_mapComp_eq]
    exact k9MirrorGen_comp_inv W f g

@[simp] theorem k9CellsMirror_app (W X : B) : (k9CellsMirror W).app X = 𝟙 W ⊗ₘ lunit X := rfl

@[simp] theorem k9CellsMirror_cell (W : B) {X Y : B} (f : X ⟶ Y) : (k9CellsMirror W).cell f = (k9MirrorGen W f).symm := rfl

/-- The cells `(k9MirrorGen W fᵢ).symm` at the factors of `w`, pasted (`(k9CellsMirror W).flatIso w`), 1-cells written out. Mirror of
`k9FlatB`. -/
abbrev k9FlatBMirror (W : B) {X Y : B} (w : Word X Y) :
    wordLL (unitObj B) W w ≫ (𝟙 W ⊗ₘ lunit Y) ≅ (𝟙 W ⊗ₘ lunit X) ≫ wordL W w :=
  (k9CellsMirror W).flatIso w

/-- (k9°) at a bracketed composite `w`, flattened (`CompCells.cell_eval_inv`): the tensorators splitting `𝟙 W ⊗ₘ w.eval` behind
`𝟙 W ⊗ₘ L_X`, the cells `k9MirrorGen W fᵢ` at the factors (first factor first), the tensorators merging `𝟙 W ⊗ₘ (U_I ⊗ fᵢ)` in front of
`𝟙 W ⊗ₘ L_Y`. Mirror of `k9Gen_eval_hom`. -/
theorem k9MirrorGen_eval_hom (W : B) {X Y : B} (w : Word X Y) :
    (k9MirrorGen W w.eval).hom =
      (𝟙 W ⊗ₘ lunit X) ◁ (splitLeft W w).hom ≫ (k9FlatBMirror W w).inv ≫
        (splitLL (unitObj B) W w).inv ▷ (𝟙 W ⊗ₘ lunit Y) :=
  (k9CellsMirror W).cell_eval_inv w

end K9

section K10

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- S2° for `k10MirrorGen` at a composite `f ≫ g`, the constraint on the left (`StrongTrans.naturality_comp` of the whiskered
`blockInterchangeTrans E`, `UpperCellsComp.k10Mirror_comp_inv` with the strand `W` and the block `E : V ⟶ V'` free). -/
theorem k10MirrorGen_comp_inv_h (W : B) {V V' : B} (E : V ⟶ V') {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (k10MirrorGen W E (f ≫ g)).inv ≫
        (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 X)) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorLeftComp V' f g).inv) ≫
          (tensorLeftComp W (𝟙 V' ⊗ₘ f) (𝟙 V' ⊗ₘ g)).inv) =
      ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorLeftComp V f g).inv) ≫
          (tensorLeftComp W (𝟙 V ⊗ₘ f) (𝟙 V ⊗ₘ g)).inv) ▷ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Z)) ≫
        (α_ _ _ _).hom ≫ (𝟙 W ⊗ₘ (𝟙 V ⊗ₘ f)) ◁ (k10MirrorGen W E g).inv ≫ (α_ _ _ _).inv ≫
        (k10MirrorGen W E f).inv ▷ (𝟙 W ⊗ₘ (𝟙 V' ⊗ₘ g)) ≫ (α_ _ _ _).hom := by
  have h : (postcompNaturality (blockInterchangeTrans E) (tensorLeft W) (f ≫ g)).hom ≫
      (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 X)) ◁
        ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ ((tensorLeft V').mapComp f g).hom) ≫
          ((tensorLeft W).mapComp (𝟙 V' ⊗ₘ f) (𝟙 V' ⊗ₘ g)).hom) =
      ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ ((tensorLeft V).mapComp f g).hom) ≫
          ((tensorLeft W).mapComp (𝟙 V ⊗ₘ f) (𝟙 V ⊗ₘ g)).hom) ▷ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Z)) ≫ (α_ _ _ _).hom ≫
        (𝟙 W ⊗ₘ (𝟙 V ⊗ₘ f)) ◁ (postcompNaturality (blockInterchangeTrans E) (tensorLeft W) g).hom ≫ (α_ _ _ _).inv ≫
        (postcompNaturality (blockInterchangeTrans E) (tensorLeft W) f).hom ▷ (𝟙 W ⊗ₘ (𝟙 V' ⊗ₘ g)) ≫ (α_ _ _ _).hom :=
    postcomp_naturality_comp (blockInterchangeTrans E) (tensorLeft W) f g
  simp only [tensorLeft_mapComp_eq, Iso.symm_hom] at h
  exact h

/-- S2° for `k10MirrorGen` at a composite, in the shape of the kit's composition law. Mirror of `k10Gen_comp_inv`. -/
theorem k10MirrorGen_comp_inv (W : B) {V V' : B} (E : V ⟶ V') {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (k10MirrorGen W E (f ≫ g)).inv =
      ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorLeftComp V f g).inv) ≫
          (tensorLeftComp W (𝟙 V ⊗ₘ f) (𝟙 V ⊗ₘ g)).inv) ▷ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Z)) ≫
        (α_ _ _ _).hom ≫ (𝟙 W ⊗ₘ (𝟙 V ⊗ₘ f)) ◁ (k10MirrorGen W E g).inv ≫ (α_ _ _ _).inv ≫
        (k10MirrorGen W E f).inv ▷ (𝟙 W ⊗ₘ (𝟙 V' ⊗ₘ g)) ≫ (α_ _ _ _).hom ≫
        (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 X)) ◁ ((tensorLeftComp W (𝟙 V' ⊗ₘ f) (𝟙 V' ⊗ₘ g)).hom ≫
          (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorLeftComp V' f g).hom)) := by
  calc (k10MirrorGen W E (f ≫ g)).inv
      = (k10MirrorGen W E (f ≫ g)).inv ≫
          (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 X)) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorLeftComp V' f g).inv) ≫
            (tensorLeftComp W (𝟙 V' ⊗ₘ f) (𝟙 V' ⊗ₘ g)).inv) ≫
          (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 X)) ◁ ((tensorLeftComp W (𝟙 V' ⊗ₘ f) (𝟙 V' ⊗ₘ g)).hom ≫
            (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorLeftComp V' f g).hom)) := by
        rw [← whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc, map₂_tensorLeftComp_inv_hom, whiskerLeft_id,
          Category.comp_id]
    _ = _ := by rw [reassoc_of% (k10MirrorGen_comp_inv_h W E f g)]

/-- (k10°) as a family of cells with the composition law: between `𝟙 W ⊗ₘ (U_V ⊗ −)` and `𝟙 W ⊗ₘ (U_{V'} ⊗ −)`, components
`𝟙 W ⊗ₘ (E ⊗ U_X)`, cells `(k10MirrorGen W E f).symm`, law `k10MirrorGen_comp_inv`. Mirror of `k10Cells`. -/
@[reducible] def k10CellsMirror (W : B) {V V' : B} (E : V ⟶ V') :
    Cattrace.Pseudofunctor.CompCells ((tensorLeft V).comp (tensorLeft W)) ((tensorLeft V').comp (tensorLeft W)) where
  app X := 𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 X)
  cell f := (k10MirrorGen W E f).symm
  cell_comp f g := by
    simp only [Pseudofunctor.comp_mapComp, tensorLeft_mapComp_eq]
    exact k10MirrorGen_comp_inv W E f g

@[simp] theorem k10CellsMirror_app (W : B) {V V' : B} (E : V ⟶ V') (X : B) :
    (k10CellsMirror W E).app X = 𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 X) := rfl

@[simp] theorem k10CellsMirror_cell (W : B) {V V' : B} (E : V ⟶ V') {X Y : B} (f : X ⟶ Y) :
    (k10CellsMirror W E).cell f = (k10MirrorGen W E f).symm := rfl

/-- The cells `(k10MirrorGen W E fᵢ).symm` at the factors of `w`, pasted, 1-cells written out. Mirror of `k10FlatB`. -/
abbrev k10FlatBMirror (W : B) {V V' : B} (E : V ⟶ V') {X Y : B} (w : Word X Y) :
    wordLL V W w ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≅ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 X)) ≫ wordLL V' W w :=
  (k10CellsMirror W E).flatIso w

/-- (k10°) at a bracketed composite `w`, flattened (`CompCells.cell_eval_inv`). Mirror of `k10Gen_eval_hom`. -/
theorem k10MirrorGen_eval_hom (W : B) {V V' : B} (E : V ⟶ V') {X Y : B} (w : Word X Y) :
    (k10MirrorGen W E w.eval).hom =
      (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 X)) ◁ (splitLL V' W w).hom ≫ (k10FlatBMirror W E w).inv ≫
        (splitLL V W w).inv ▷ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) :=
  (k10CellsMirror W E).cell_eval_inv w

end K10

section K11K12

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- The landed `k11MirrorGen_comp_inv` (`KappaMirrorGenericCells`) in the shape of the kit's composition law: its two leading
`▷`-factors and two trailing `◁`-factors regrouped (`comp_whiskerRight`, `whiskerLeft_comp`). -/
theorem k11MirrorGen_comp_inv_kit (W Y A : B) {Z₀ Z₁ Z₂ : B} (f : Z₀ ⟶ Z₁) (g : Z₁ ⟶ Z₂) :
    (k11MirrorGen W Y A (f ≫ g)).inv =
      ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ ((tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ (tensorLeftComp A f g).inv) ≫
            (tensorLeftComp Y (𝟙 A ⊗ₘ f) (𝟙 A ⊗ₘ g)).inv)) ≫
          (tensorLeftComp W (𝟙 Y ⊗ₘ (𝟙 A ⊗ₘ f)) (𝟙 Y ⊗ₘ (𝟙 A ⊗ₘ g))).inv) ▷ (𝟙 W ⊗ₘ assocInv Y A Z₂) ≫
        (α_ _ _ _).hom ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 A ⊗ₘ f))) ◁ (k11MirrorGen W Y A g).inv ≫ (α_ _ _ _).inv ≫
        (k11MirrorGen W Y A f).inv ▷ (𝟙 W ⊗ₘ (𝟙 (Y ⊗ A) ⊗ₘ g)) ≫ (α_ _ _ _).hom ≫
        (𝟙 W ⊗ₘ assocInv Y A Z₀) ◁ ((tensorLeftComp W (𝟙 (Y ⊗ A) ⊗ₘ f) (𝟙 (Y ⊗ A) ⊗ₘ g)).hom ≫
          (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorLeftComp (Y ⊗ A) f g).hom)) := by
  rw [k11MirrorGen_comp_inv]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]

/-- (k11°) as a family of cells with the composition law: between `𝟙 W ⊗ₘ (U_Y ⊗ (U_A ⊗ −))` and `𝟙 W ⊗ₘ (U_{Y⊗A} ⊗ −)`, components
`𝟙 W ⊗ₘ a•_{Y,A,X}`, cells `(k11MirrorGen W Y A f).symm`, law `k11MirrorGen_comp_inv_kit`. Mirror of `k11Cells`. -/
@[reducible] def k11CellsMirror (W Y A : B) :
    Cattrace.Pseudofunctor.CompCells (((tensorLeft A).comp (tensorLeft Y)).comp (tensorLeft W))
      ((tensorLeft (Y ⊗ A)).comp (tensorLeft W)) where
  app X := 𝟙 W ⊗ₘ assocInv Y A X
  cell f := (k11MirrorGen W Y A f).symm
  cell_comp f g := by
    simp only [Pseudofunctor.comp_mapComp, tensorLeft_mapComp_eq]
    exact k11MirrorGen_comp_inv_kit W Y A f g

@[simp] theorem k11CellsMirror_app (W Y A X : B) : (k11CellsMirror W Y A).app X = 𝟙 W ⊗ₘ assocInv Y A X := rfl

@[simp] theorem k11CellsMirror_cell (W Y A : B) {X Z : B} (f : X ⟶ Z) :
    (k11CellsMirror W Y A).cell f = (k11MirrorGen W Y A f).symm := rfl

/-- The cells `(k11MirrorGen W Y A fᵢ).symm` at the factors of `w`, pasted, 1-cells written out. Mirror of `k11FlatB`. -/
abbrev k11FlatBMirror (W Y A : B) {X Z : B} (w : Word X Z) :
    wordLLL A Y W w ≫ (𝟙 W ⊗ₘ assocInv Y A Z) ≅ (𝟙 W ⊗ₘ assocInv Y A X) ≫ wordLL (Y ⊗ A) W w :=
  (k11CellsMirror W Y A).flatIso w

/-- (k11°) at a bracketed composite `w`, flattened (`CompCells.cell_eval_inv`). Mirror of `k11Gen_eval_hom`. -/
theorem k11MirrorGen_eval_hom (W Y A : B) {X Z : B} (w : Word X Z) :
    (k11MirrorGen W Y A w.eval).hom =
      (𝟙 W ⊗ₘ assocInv Y A X) ◁ (splitLL (Y ⊗ A) W w).hom ≫ (k11FlatBMirror W Y A w).inv ≫
        (splitLLL A Y W w).inv ▷ (𝟙 W ⊗ₘ assocInv Y A Z) :=
  (k11CellsMirror W Y A).cell_eval_inv w

/-- (k12°) as a family of cells with the composition law: between `𝟙 (W ⊗ Y) ⊗ₘ (U_A ⊗ −)` and `𝟙 W ⊗ₘ (U_Y ⊗ (U_A ⊗ −))`, components
`a_{W,Y,A⊗X}`, cells `(k12MirrorGen W Y A f).symm`, law the landed `k12MirrorGen_comp_inv` (already in the kit's shape). Mirror of
`k12Cells`. -/
@[reducible] def k12CellsMirror (W Y A : B) :
    Cattrace.Pseudofunctor.CompCells ((tensorLeft A).comp (tensorLeft (W ⊗ Y)))
      (((tensorLeft A).comp (tensorLeft Y)).comp (tensorLeft W)) where
  app X := assoc W Y (A ⊗ X)
  cell f := (k12MirrorGen W Y A f).symm
  cell_comp f g := by
    simp only [Pseudofunctor.comp_mapComp, tensorLeft_mapComp_eq]
    exact k12MirrorGen_comp_inv W Y A f g

@[simp] theorem k12CellsMirror_app (W Y A X : B) : (k12CellsMirror W Y A).app X = assoc W Y (A ⊗ X) := rfl

@[simp] theorem k12CellsMirror_cell (W Y A : B) {X Z : B} (f : X ⟶ Z) :
    (k12CellsMirror W Y A).cell f = (k12MirrorGen W Y A f).symm := rfl

/-- The cells `(k12MirrorGen W Y A fᵢ).symm` at the factors of `w`, pasted, 1-cells written out. Mirror of `k12FlatB`. -/
abbrev k12FlatBMirror (W Y A : B) {X Z : B} (w : Word X Z) :
    wordLL A (W ⊗ Y) w ≫ assoc W Y (A ⊗ Z) ≅ assoc W Y (A ⊗ X) ≫ wordLLL A Y W w :=
  (k12CellsMirror W Y A).flatIso w

/-- (k12°) at a bracketed composite `w`, flattened (`CompCells.cell_eval_inv`). Mirror of `k12Gen_eval_hom`. -/
theorem k12MirrorGen_eval_hom (W Y A : B) {X Z : B} (w : Word X Z) :
    (k12MirrorGen W Y A w.eval).hom =
      assoc W Y (A ⊗ X) ◁ (splitLLL A Y W w).hom ≫ (k12FlatBMirror W Y A w).inv ≫
        (splitLL A (W ⊗ Y) w).inv ▷ assoc W Y (A ⊗ Z) :=
  (k12CellsMirror W Y A).cell_eval_inv w

end K11K12

end Cattrace.MonoidalBicategory
