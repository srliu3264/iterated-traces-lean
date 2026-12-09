import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells

/-!
# S2° toolkit: the block-unit merge at a composite block (second argument)

The cell `k13° = blockUnitMerge (1 ⊗ M) (1' ⊗ N)` of `kappaMirror` (`ShadowRearrangementUpper`) joins the moved box to the other
block. At the composite box `G` of `κ°^{(b)}` (`lem_three_block_openings_sort_bot_upper`, step S2°) it is
`blockUnitMerge f (g₁ ⊙ g₂)` with the box split by `tensorLeftComp`: this module decomposes it — `blockUnitMerge f (g₁ ⊙ g₂)` is the
merge at `g₁` followed by `compTensorLeftId f g₁ g₂` (the tensorator absorbing `U_{X'} ⊗ g₂` into the block), the box split in front
by `tensorLeftComp X' g₁ g₂`. The mirror of G4 hand SB's `UnitBlockMergeComp.unitBlockMerge_comp_left` (the lower `k13` at the box
`G`, composite in the FIRST argument) under the dictionary of `def_shadow_functor_either_side` (`unitBlockMerge f g ↔ blockUnitMerge g f`,
`tensorRightComp ↔ tensorLeftComp`, `compTensorRightId ↔ compTensorLeftId`). Pure `⊗`-pseudofunctor coherence (`map₂_whisker_right`,
`map₂_whisker_left`, `mapComp_assoc_left_inv`), as `BlockInterchangeComp`. Binder `MonoidalBicategoryWeak` (that of `blockUnitMerge`
and `compTensorLeftId`). G2 hand su, 2026-11-14; registry `lean/.sandbox/G2/residue_design/BRICKS.md`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- S2° for the block-unit merge at a composite block in the SECOND argument (the upper `k13°` at the box `G`):
`blockUnitMerge f (g₁ ⊙ g₂) = ((f ⊗ U_Y) ◁ χ⁻¹_{g₁,g₂}) ; α⁻¹ ; (blockUnitMerge f g₁ ▷ (U_{X'} ⊗ g₂)) ; compTensorLeftId f g₁ g₂`,
`χ = tensorLeftComp X'`. Mirror of `unitBlockMerge_comp_left`. -/
theorem blockUnitMerge_comp_right {X X' Y Y₁ Y' : B} (f : X ⟶ X') (g₁ : Y ⟶ Y₁) (g₂ : Y₁ ⟶ Y') :
    (blockUnitMerge f (g₁ ≫ g₂)).hom =
      (f ⊗ₘ 𝟙 Y) ◁ (tensorLeftComp X' g₁ g₂).inv ≫ (α_ _ _ _).inv ≫
        (blockUnitMerge f g₁).hom ▷ (𝟙 X' ⊗ₘ g₂) ≫ (compTensorLeftId f g₁ g₂).hom := by
  have c1 : ∀ {a b c : B × B} {x y : a ⟶ b} (η : x ⟶ y) (z : b ⟶ c),
      (tensorFun B).map₂ η ▷ (tensorFun B).map z =
        ((tensorFun B).mapComp x z).inv ≫ (tensorFun B).map₂ (η ▷ z) ≫ ((tensorFun B).mapComp y z).hom := by
    intros; rw [(tensorFun B).map₂_whisker_right]; simp
  have c2 : ∀ {a b c : B × B} (x : a ⟶ b) {y z : b ⟶ c} (η : y ⟶ z),
      (tensorFun B).map x ◁ (tensorFun B).map₂ η =
        ((tensorFun B).mapComp x y).inv ≫ (tensorFun B).map₂ (x ◁ η) ≫ ((tensorFun B).mapComp x z).hom := by
    intros; rw [(tensorFun B).map₂_whisker_left]; simp
  simp only [blockUnitMerge, compTensorLeftId, tensorLeftComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  simp only [c1, Category.assoc]
  rw [reassoc_of% ((tensorFun B).mapComp_assoc_left_inv (f ×ₘ 𝟙 Y) (𝟙 X' ×ₘ g₁) (𝟙 X' ×ₘ g₂))]
  simp only [Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc]
  rw [c2]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  congr 1
  simp only [← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) (by simp)

end Cattrace.MonoidalBicategory
