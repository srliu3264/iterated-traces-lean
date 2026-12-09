import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells

/-!
# S2 toolkit (11): the tensorator cells `compTensorRightId`, `tensorIdCompRight` are natural in their 1-cells

The right-slot twins of `CompTensorLeftIdNatural` (G3's hand MF): `compTensorRightId f g h : (g ⊗ₘ f) ≫ (h ⊗ₘ 𝟙 X') ≅ (g ≫ h) ⊗ₘ f` and
`tensorIdCompRight f g h : (g ⊗ₘ 𝟙 X) ≫ (h ⊗ₘ f) ≅ (g ≫ h) ⊗ₘ f` (`Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells`, the inverse
tensorator and `ρ_ f`, resp. `λ_ f`) are natural in the two composed 1-cells `g`, `h`: a 2-cell `θ : g ⇒ g'` or `η : h ⇒ h'` placed in its
tensor slot and whiskered into place, followed by the cell at the targets, is the cell at the sources followed by `(θ ▷ h) ⊗ 𝟙 f`,
resp. `(g ◁ η) ⊗ 𝟙 f`. These lift the cells of the opened bottom block out of the slot `(−) ⊗ C'_R` of `omegaBotOpen` —
`innerOpen dS dP N Q`'s cells acting inside the FIRST factor (`w1`, everything whiskered under `dS.coev ◁`: naturality in `h`) and
on the first factor's head (`k5`, `k6`/`unitBlockMerge`: naturality in `g`), and `tensorIdCompRight dR.coev (lunitInv I) _`,
`tensorIdCompRight dS.ev _ _` of `omegaBotOpen`/`omegaBotTail` — step S3 of `lem_three_block_openings_sort_bot`. Proofs as MF's:
`Pseudofunctor.whiskerLeft_map₂_comp_mapComp_inv`, `Pseudofunctor.map₂_whiskerRight_comp_mapComp_inv`, `map₂_comp` and `Prod.ext`
(the naturality of `ρ_`, `λ_` and the whisker identities); inverse forms by `Iso.comp_inv_eq`. Binder `[MonoidalBicategoryWeak B]`.
G4 hand SB (text protocol for G2), 2026-11-14.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `compTensorRightId f g h` is natural in `h`: `((g ⊗ f) ◁ (η ⊗ 𝟙)) ; c_{f,g,h'} = c_{f,g,h} ; ((g ◁ η) ⊗ 𝟙 f)`. -/
@[reassoc]
theorem compTensorRightId_natural {X X' Y Y' Y'' : B} (f : X ⟶ X') (g : Y ⟶ Y') {h h' : Y' ⟶ Y''} (η : h ⟶ h') :
    (g ⊗ₘ f) ◁ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 X')) ≫ (compTensorRightId f g h').hom =
      (compTensorRightId f g h).hom ≫ (tensorFun B).map₂ ((g ◁ η) ×ₘ 𝟙 f) := by
  simp only [compTensorRightId, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc]
  rw [(tensorFun B).whiskerLeft_map₂_comp_mapComp_inv_assoc, ← (tensorFun B).map₂_comp,
    ← (tensorFun B).map₂_comp]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- `(compTensorRightId f g h).inv` is natural in `h`. -/
@[reassoc]
theorem compTensorRightId_inv_natural {X X' Y Y' Y'' : B} (f : X ⟶ X') (g : Y ⟶ Y') {h h' : Y' ⟶ Y''}
    (η : h ⟶ h') :
    (tensorFun B).map₂ ((g ◁ η) ×ₘ 𝟙 f) ≫ (compTensorRightId f g h').inv =
      (compTensorRightId f g h).inv ≫ (g ⊗ₘ f) ◁ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 X')) := by
  rw [Iso.comp_inv_eq, Category.assoc, compTensorRightId_natural, Iso.inv_hom_id_assoc]

/-- `compTensorRightId f g h` is natural in `g`: `((θ ⊗ 𝟙 f) ▷ (h ⊗ 𝟙)) ; c_{f,g',h} = c_{f,g,h} ; ((θ ▷ h) ⊗ 𝟙 f)`. -/
@[reassoc]
theorem compTensorRightId_natural_left {X X' Y Y' Y'' : B} (f : X ⟶ X') {g g' : Y ⟶ Y'} (θ : g ⟶ g')
    (h : Y' ⟶ Y'') :
    (tensorFun B).map₂ (θ ×ₘ 𝟙 f) ▷ (h ⊗ₘ 𝟙 X') ≫ (compTensorRightId f g' h).hom =
      (compTensorRightId f g h).hom ≫ (tensorFun B).map₂ ((θ ▷ h) ×ₘ 𝟙 f) := by
  simp only [compTensorRightId, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc]
  rw [(tensorFun B).map₂_whiskerRight_comp_mapComp_inv_assoc, ← (tensorFun B).map₂_comp,
    ← (tensorFun B).map₂_comp]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- `(compTensorRightId f g h).inv` is natural in `g`. -/
@[reassoc]
theorem compTensorRightId_inv_natural_left {X X' Y Y' Y'' : B} (f : X ⟶ X') {g g' : Y ⟶ Y'} (θ : g ⟶ g')
    (h : Y' ⟶ Y'') :
    (tensorFun B).map₂ ((θ ▷ h) ×ₘ 𝟙 f) ≫ (compTensorRightId f g' h).inv =
      (compTensorRightId f g h).inv ≫ (tensorFun B).map₂ (θ ×ₘ 𝟙 f) ▷ (h ⊗ₘ 𝟙 X') := by
  rw [Iso.comp_inv_eq, Category.assoc, compTensorRightId_natural_left, Iso.inv_hom_id_assoc]

/-- `tensorIdCompRight f g h` is natural in `h`: `((g ⊗ 𝟙) ◁ (η ⊗ 𝟙 f)) ; c_{f,g,h'} = c_{f,g,h} ; ((g ◁ η) ⊗ 𝟙 f)`. -/
@[reassoc]
theorem tensorIdCompRight_natural {X X' Y Y' Y'' : B} (f : X ⟶ X') (g : Y ⟶ Y') {h h' : Y' ⟶ Y''} (η : h ⟶ h') :
    (g ⊗ₘ 𝟙 X) ◁ (tensorFun B).map₂ (η ×ₘ 𝟙 f) ≫ (tensorIdCompRight f g h').hom =
      (tensorIdCompRight f g h).hom ≫ (tensorFun B).map₂ ((g ◁ η) ×ₘ 𝟙 f) := by
  simp only [tensorIdCompRight, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc]
  rw [(tensorFun B).whiskerLeft_map₂_comp_mapComp_inv_assoc, ← (tensorFun B).map₂_comp,
    ← (tensorFun B).map₂_comp]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- `(tensorIdCompRight f g h).inv` is natural in `h`. -/
@[reassoc]
theorem tensorIdCompRight_inv_natural {X X' Y Y' Y'' : B} (f : X ⟶ X') (g : Y ⟶ Y') {h h' : Y' ⟶ Y''}
    (η : h ⟶ h') :
    (tensorFun B).map₂ ((g ◁ η) ×ₘ 𝟙 f) ≫ (tensorIdCompRight f g h').inv =
      (tensorIdCompRight f g h).inv ≫ (g ⊗ₘ 𝟙 X) ◁ (tensorFun B).map₂ (η ×ₘ 𝟙 f) := by
  rw [Iso.comp_inv_eq, Category.assoc, tensorIdCompRight_natural, Iso.inv_hom_id_assoc]

/-- `tensorIdCompRight f g h` is natural in `g`: `((θ ⊗ 𝟙) ▷ (h ⊗ f)) ; c_{f,g',h} = c_{f,g,h} ; ((θ ▷ h) ⊗ 𝟙 f)`. -/
@[reassoc]
theorem tensorIdCompRight_natural_left {X X' Y Y' Y'' : B} (f : X ⟶ X') {g g' : Y ⟶ Y'} (θ : g ⟶ g')
    (h : Y' ⟶ Y'') :
    (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 X)) ▷ (h ⊗ₘ f) ≫ (tensorIdCompRight f g' h).hom =
      (tensorIdCompRight f g h).hom ≫ (tensorFun B).map₂ ((θ ▷ h) ×ₘ 𝟙 f) := by
  simp only [tensorIdCompRight, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc]
  rw [(tensorFun B).map₂_whiskerRight_comp_mapComp_inv_assoc, ← (tensorFun B).map₂_comp,
    ← (tensorFun B).map₂_comp]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- `(tensorIdCompRight f g h).inv` is natural in `g`. -/
@[reassoc]
theorem tensorIdCompRight_inv_natural_left {X X' Y Y' Y'' : B} (f : X ⟶ X') {g g' : Y ⟶ Y'} (θ : g ⟶ g')
    (h : Y' ⟶ Y'') :
    (tensorFun B).map₂ ((θ ▷ h) ×ₘ 𝟙 f) ≫ (tensorIdCompRight f g' h).inv =
      (tensorIdCompRight f g h).inv ≫ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 X)) ▷ (h ⊗ₘ f) := by
  rw [Iso.comp_inv_eq, Category.assoc, tensorIdCompRight_natural_left, Iso.inv_hom_id_assoc]

end Cattrace.MonoidalBicategory
