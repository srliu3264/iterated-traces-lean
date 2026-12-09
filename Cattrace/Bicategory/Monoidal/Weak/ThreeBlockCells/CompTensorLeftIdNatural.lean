import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells

/-!
# S2° toolkit (6): the tensorator cells `compTensorLeftId`, `tensorIdCompLeft` are natural in their 1-cells

`compTensorLeftId f g h : (f ⊗ₘ g) ≫ (𝟙 X' ⊗ₘ h) ≅ f ⊗ₘ (g ≫ h)` and `tensorIdCompLeft f g h : (𝟙 X ⊗ₘ g) ≫ (f ⊗ₘ h) ≅
f ⊗ₘ (g ≫ h)` (`Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells`, the inverse tensorator and `ρ_ f`, resp. `λ_ f`)
are natural in the two composed 1-cells `g`, `h`: a 2-cell `θ : g ⇒ g'` or `η : h ⇒ h'` placed in its tensor slot and
whiskered into place, followed by the cell at the targets, is the cell at the sources followed by `𝟙 f ⊗ (θ ▷ h)`, resp.
`𝟙 f ⊗ (g ◁ η)`. These lift the cells of an opened block out of the slot `dP.coev ⊗ₘ (−)` — `innerOpen`'s cells acting
inside the second factor (`w1`, everything whiskered under `dX.coev ◁`: naturality in `h`) and on the first factor (`k5`,
`k6`/`unitBlockMerge`: naturality in `g`) in Part B of the sorting of the three-block openings
(`lem_three_block_openings_sort_top`), and `tensorIdCompLeft dP.coev (lunitInv I) _`, `tensorIdCompLeft dR.ev _ _` in its
Part C (`omegaTopOpen`, `omegaTopTail`); registry `BRICKS.md` — the way `TensorSlotLift` lifts out of `𝟙 X ⊗ₘ (−)` and
`TensoratorCellsNatural` states the naturality of `tensorRightComp`, `blockInterchange` (`tensorRightComp_natural_left/right`,
`blockInterchange_natural_left/right`: cited, not restated). Proofs: Mathlib's naturality of the tensorator in either
1-cell, `Pseudofunctor.map₂_whiskerRight_comp_mapComp_inv`, `Pseudofunctor.whiskerLeft_map₂_comp_mapComp_inv`
(`lem_tensorator_natural`, `mathlib_pseudofunctor`), the functoriality `map₂_comp` of `⊗` on 2-cells and an equation of
2-cells of `B × B` checked componentwise (`Prod.ext`) by the naturality of `ρ_`, `λ_` and the whisker identities
(`mathlib_associator_unitor_naturality`); the inverse forms by `Iso.comp_inv_eq`. Binder `[MonoidalBicategoryWeak B]`, the
binder of the two cells; every cell genuine, no cast.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `compTensorLeftId f g h` is natural in `h`: `((f ⊗ g) ◁ (𝟙 ⊗ η)) ; c_{f,g,h'} = c_{f,g,h} ; (𝟙 f ⊗ (g ◁ η))`. -/
@[reassoc]
theorem compTensorLeftId_natural {X X' Y Y' Y'' : B} (f : X ⟶ X') (g : Y ⟶ Y') {h h' : Y' ⟶ Y''} (η : h ⟶ h') :
    (f ⊗ₘ g) ◁ (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ η) ≫ (compTensorLeftId f g h').hom =
      (compTensorLeftId f g h).hom ≫ (tensorFun B).map₂ (𝟙 f ×ₘ (g ◁ η)) := by
  simp only [compTensorLeftId, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc]
  rw [(tensorFun B).whiskerLeft_map₂_comp_mapComp_inv_assoc, ← (tensorFun B).map₂_comp,
    ← (tensorFun B).map₂_comp]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- `(compTensorLeftId f g h).inv` is natural in `h` (the inverse form of `compTensorLeftId_natural`). -/
@[reassoc]
theorem compTensorLeftId_inv_natural {X X' Y Y' Y'' : B} (f : X ⟶ X') (g : Y ⟶ Y') {h h' : Y' ⟶ Y''}
    (η : h ⟶ h') :
    (tensorFun B).map₂ (𝟙 f ×ₘ (g ◁ η)) ≫ (compTensorLeftId f g h').inv =
      (compTensorLeftId f g h).inv ≫ (f ⊗ₘ g) ◁ (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ η) := by
  rw [Iso.comp_inv_eq, Category.assoc, compTensorLeftId_natural, Iso.inv_hom_id_assoc]

/-- `compTensorLeftId f g h` is natural in `g`: `((𝟙 f ⊗ θ) ▷ (𝟙 ⊗ h)) ; c_{f,g',h} = c_{f,g,h} ; (𝟙 f ⊗ (θ ▷ h))`. -/
@[reassoc]
theorem compTensorLeftId_natural_left {X X' Y Y' Y'' : B} (f : X ⟶ X') {g g' : Y ⟶ Y'} (θ : g ⟶ g')
    (h : Y' ⟶ Y'') :
    (tensorFun B).map₂ (𝟙 f ×ₘ θ) ▷ (𝟙 X' ⊗ₘ h) ≫ (compTensorLeftId f g' h).hom =
      (compTensorLeftId f g h).hom ≫ (tensorFun B).map₂ (𝟙 f ×ₘ (θ ▷ h)) := by
  simp only [compTensorLeftId, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc]
  rw [(tensorFun B).map₂_whiskerRight_comp_mapComp_inv_assoc, ← (tensorFun B).map₂_comp,
    ← (tensorFun B).map₂_comp]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- `(compTensorLeftId f g h).inv` is natural in `g`. -/
@[reassoc]
theorem compTensorLeftId_inv_natural_left {X X' Y Y' Y'' : B} (f : X ⟶ X') {g g' : Y ⟶ Y'} (θ : g ⟶ g')
    (h : Y' ⟶ Y'') :
    (tensorFun B).map₂ (𝟙 f ×ₘ (θ ▷ h)) ≫ (compTensorLeftId f g' h).inv =
      (compTensorLeftId f g h).inv ≫ (tensorFun B).map₂ (𝟙 f ×ₘ θ) ▷ (𝟙 X' ⊗ₘ h) := by
  rw [Iso.comp_inv_eq, Category.assoc, compTensorLeftId_natural_left, Iso.inv_hom_id_assoc]

/-- `tensorIdCompLeft f g h` is natural in `h`: `((𝟙 ⊗ g) ◁ (𝟙 f ⊗ η)) ; c_{f,g,h'} = c_{f,g,h} ; (𝟙 f ⊗ (g ◁ η))`. -/
@[reassoc]
theorem tensorIdCompLeft_natural {X X' Y Y' Y'' : B} (f : X ⟶ X') (g : Y ⟶ Y') {h h' : Y' ⟶ Y''} (η : h ⟶ h') :
    (𝟙 X ⊗ₘ g) ◁ (tensorFun B).map₂ (𝟙 f ×ₘ η) ≫ (tensorIdCompLeft f g h').hom =
      (tensorIdCompLeft f g h).hom ≫ (tensorFun B).map₂ (𝟙 f ×ₘ (g ◁ η)) := by
  simp only [tensorIdCompLeft, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc]
  rw [(tensorFun B).whiskerLeft_map₂_comp_mapComp_inv_assoc, ← (tensorFun B).map₂_comp,
    ← (tensorFun B).map₂_comp]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- `(tensorIdCompLeft f g h).inv` is natural in `h`. -/
@[reassoc]
theorem tensorIdCompLeft_inv_natural {X X' Y Y' Y'' : B} (f : X ⟶ X') (g : Y ⟶ Y') {h h' : Y' ⟶ Y''}
    (η : h ⟶ h') :
    (tensorFun B).map₂ (𝟙 f ×ₘ (g ◁ η)) ≫ (tensorIdCompLeft f g h').inv =
      (tensorIdCompLeft f g h).inv ≫ (𝟙 X ⊗ₘ g) ◁ (tensorFun B).map₂ (𝟙 f ×ₘ η) := by
  rw [Iso.comp_inv_eq, Category.assoc, tensorIdCompLeft_natural, Iso.inv_hom_id_assoc]

/-- `tensorIdCompLeft f g h` is natural in `g`: `((𝟙 ⊗ θ) ▷ (f ⊗ h)) ; c_{f,g',h} = c_{f,g,h} ; (𝟙 f ⊗ (θ ▷ h))`. -/
@[reassoc]
theorem tensorIdCompLeft_natural_left {X X' Y Y' Y'' : B} (f : X ⟶ X') {g g' : Y ⟶ Y'} (θ : g ⟶ g')
    (h : Y' ⟶ Y'') :
    (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ θ) ▷ (f ⊗ₘ h) ≫ (tensorIdCompLeft f g' h).hom =
      (tensorIdCompLeft f g h).hom ≫ (tensorFun B).map₂ (𝟙 f ×ₘ (θ ▷ h)) := by
  simp only [tensorIdCompLeft, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc]
  rw [(tensorFun B).map₂_whiskerRight_comp_mapComp_inv_assoc, ← (tensorFun B).map₂_comp,
    ← (tensorFun B).map₂_comp]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- `(tensorIdCompLeft f g h).inv` is natural in `g`. -/
@[reassoc]
theorem tensorIdCompLeft_inv_natural_left {X X' Y Y' Y'' : B} (f : X ⟶ X') {g g' : Y ⟶ Y'} (θ : g ⟶ g')
    (h : Y' ⟶ Y'') :
    (tensorFun B).map₂ (𝟙 f ×ₘ (θ ▷ h)) ≫ (tensorIdCompLeft f g' h).inv =
      (tensorIdCompLeft f g h).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ θ) ▷ (f ⊗ₘ h) := by
  rw [Iso.comp_inv_eq, Category.assoc, tensorIdCompLeft_natural_left, Iso.inv_hom_id_assoc]

end Cattrace.MonoidalBicategory
