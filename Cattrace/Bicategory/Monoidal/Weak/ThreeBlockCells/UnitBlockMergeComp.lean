import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells

/-!
# S2 toolkit (10): the unit-block merge at a composite block

The cell `k13 = unitBlockMerge (N ⊗ 1') (M ⊗ 1)` of `kappaLower` joins the moved box to the other block. At the composite box `G` of
`κ^{(b)}` (`lem_three_block_openings_sort_bot`, step S2) it is `unitBlockMerge ((f₁ ≫ f₂) …)` with the box split by `tensorRightComp`:
this module decomposes it — `unitBlockMerge (f₁ ⊙ f₂) g` is the merge at `f₁` followed by `compTensorRightId g f₁ f₂` (the tensorator
absorbing `f₂ ⊗ U_{Y'}` into the block), the box split in front by `tensorRightComp f₁ f₂ Y'`. Pure `⊗`-pseudofunctor coherence
(`map₂_whisker_right`, `mapComp_assoc_right_hom`), as `BlockInterchangeComp`. Binder `MonoidalBicategoryWeak` (that of `unitBlockMerge`
and `compTensorRightId`). G4 hand SB (text protocol for G2), 2026-11-14.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- S2 for the unit-block merge at a composite block in the FIRST argument (the lower `k13` at the box `G`):
`unitBlockMerge (f₁ ⊙ f₂) g = ((U_X ⊗ g) ◁ χ⁻¹_{f₁,f₂}) ; α⁻¹ ; (unitBlockMerge f₁ g ▷ (f₂ ⊗ U_{Y'})) ; compTensorRightId g f₁ f₂`,
`χ = tensorRightComp`. -/
theorem unitBlockMerge_comp_left {X X₁ X' Y Y' : B} (f₁ : X ⟶ X₁) (f₂ : X₁ ⟶ X') (g : Y ⟶ Y') :
    (unitBlockMerge (f₁ ≫ f₂) g).hom =
      (𝟙 X ⊗ₘ g) ◁ (tensorRightComp f₁ f₂ Y').inv ≫ (α_ _ _ _).inv ≫
        (unitBlockMerge f₁ g).hom ▷ (f₂ ⊗ₘ 𝟙 Y') ≫ (compTensorRightId g f₁ f₂).hom := by
  have c1 : ∀ {a b c : B × B} {x y : a ⟶ b} (η : x ⟶ y) (z : b ⟶ c),
      (tensorFun B).map₂ η ▷ (tensorFun B).map z =
        ((tensorFun B).mapComp x z).inv ≫ (tensorFun B).map₂ (η ▷ z) ≫ ((tensorFun B).mapComp y z).hom := by
    intros; rw [(tensorFun B).map₂_whisker_right]; simp
  have c2 : ∀ {a b c : B × B} (x : a ⟶ b) {y z : b ⟶ c} (η : y ⟶ z),
      (tensorFun B).map x ◁ (tensorFun B).map₂ η =
        ((tensorFun B).mapComp x y).inv ≫ (tensorFun B).map₂ (x ◁ η) ≫ ((tensorFun B).mapComp x z).hom := by
    intros; rw [(tensorFun B).map₂_whisker_left]; simp
  simp only [unitBlockMerge, compTensorRightId, tensorRightComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  simp only [c1, Category.assoc]
  rw [reassoc_of% ((tensorFun B).mapComp_assoc_left_inv (𝟙 X ×ₘ g) (f₁ ×ₘ 𝟙 Y') (f₂ ×ₘ 𝟙 Y'))]
  simp only [Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc]
  rw [c2]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  congr 1
  simp only [← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) (by simp)

end Cattrace.MonoidalBicategory
