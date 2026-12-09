import Cattrace.Bicategory.Monoidal.Basic
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural

/-!
# The tensorator against the unit 1-cells: five identities

DAG node `lem_tensorator_unit_cells`. Not stated in the paper: these are consequences of the pseudofunctor axioms of
`⊗ = tensorFun B` (Mathlib `Pseudofunctor.map₂_whisker_left`, `map₂_whisker_right`, `map₂_left_unitor`,
`map₂_right_unitor`, through `whiskerLeft_mapId_inv`, `whiskerRight_mapId_inv`) and `unitors_equal`, which the
paper's "naturality of the unit maps" (line 1111) uses tacitly when a unit box `U ⊗ 1` or `1 ⊗ U` is inserted into or
removed from a tensor word (the cells `Σ^±` of `lem_shadow_zigzag_transport_eq_rearrangement_lower/_upper`, step 2/4).

Let `B` be a monoidal bicategory (only the data `MonoidalBicategoryStruct` is used), `χ` the tensorator
`(tensorFun B).mapComp`, `ι_{X,Y} = (tensorFun B).mapId (X, Y) : U_X ⊗ U_Y ≅ U_{X ⊗ Y}` the unit constraint, and
`tensorLeftComp X s₁ s₂ : (U_X ⊗ s₁) ⊙ (U_X ⊗ s₂) ≅ U_X ⊗ (s₁ ⊙ s₂)`,
`tensorRightComp s₁ s₂ W : (s₁ ⊗ U_W) ⊙ (s₂ ⊗ U_W) ≅ (s₁ ⊙ s₂) ⊗ U_W` the tensorator cells of
`Cattrace.Bicategory.Monoidal.Basic` (`χ⁻¹` followed by the unit `l°` of `B` in the idle component). Composition is
diagrammatic (`f ≫ g` = "`f` then `g`"); `η ×ₘ θ` is a 2-cell of `B × B`.

* `tensorLeftComp_inv_natural_right`: `tensorLeftComp X s₁ −` is natural in its second 1-cell,
  `(U_X ⊗ (s₁ ◁ η)) ; (tensorLeftComp X s₁ s₂')⁻¹ = (tensorLeftComp X s₁ s₂)⁻¹ ; ((U_X ⊗ s₁) ◁ (U_X ⊗ η))`.
  (The right-hand twins, `tensorRightComp_natural_left/right` and their inverse forms, are G4's
  `Cattrace.Bicategory.Monoidal.TensoratorCellsNatural`, node `lem_tensorator_cells_natural`; the left naturality in the
  first 1-cell is not needed by any node.)
* `tensorLeftComp_inv_unit`: the unit box on the right, `(U_X ⊗ r°_s⁻¹) ; (tensorLeftComp X s U_Z)⁻¹ = r°_{U_X ⊗ s}⁻¹ ;
  ((U_X ⊗ s) ◁ ι_{X,Z}⁻¹)`.
* `tensorLeftComp_inv_unit_left`: the unit box on the left, `(U_X ⊗ l°_s⁻¹) ; (tensorLeftComp X U_Y s)⁻¹ =
  l°_{U_X ⊗ s}⁻¹ ; (ι_{X,Y}⁻¹ ▷ (U_X ⊗ s))`.
* `tensorRightComp_inv_unit`: `(l°_s⁻¹ ⊗ U_W) ; (tensorRightComp U_Y s W)⁻¹ = l°_{s ⊗ U_W}⁻¹ ; (ι_{Y,W}⁻¹ ▷ (s ⊗ U_W))`.
* `tensorRightComp_inv_unit_right`: `(r°_s⁻¹ ⊗ U_W) ; (tensorRightComp s U_Z W)⁻¹ = r°_{s ⊗ U_W}⁻¹ ;
  ((s ⊗ U_W) ◁ ι_{Z,W}⁻¹)`.

The first three were the private lemmas of `Cattrace.Paper.ShadowZigzagTransportUpper` (G3), published here at G1's
request for the lower reduction (`coord/changes/tensorator_unit_cells.md`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- `tensorLeftComp X s₁ −` is natural in its second 1-cell (inverse form): for `η : s₂ ⟶ s₂'`,
`(U_X ⊗ (s₁ ◁ η)) ; (tensorLeftComp X s₁ s₂')⁻¹ = (tensorLeftComp X s₁ s₂)⁻¹ ; ((U_X ⊗ s₁) ◁ (U_X ⊗ η))`.
Proof: `tensorLeftComp = χ⁻¹ ; ⊗(l°_{U_X} ×ₘ 1)`; the two `⊗`-images of pairs compose componentwise
(`map₂_comp`, `Prod.ext`), and `⊗((U_X ⊙ U_X) ◁ (s₁ ◁ η))` passes `χ` by `Pseudofunctor.map₂_whisker_left`. -/
theorem tensorLeftComp_inv_natural_right (X : B) {Y Z W : B} (s₁ : Y ⟶ Z) {s₂ s₂' : Z ⟶ W}
    (η : s₂ ⟶ s₂') :
    (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (s₁ ◁ η)) ≫ (tensorLeftComp X s₁ s₂').inv =
      (tensorLeftComp X s₁ s₂).inv ≫ (𝟙 X ⊗ₘ s₁) ◁ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ η) := by
  have hw : Bicategory.whiskerLeft (𝟙 X ×ₘ s₁) (g := 𝟙 X ×ₘ s₂) (h := 𝟙 X ×ₘ s₂')
      (𝟙 (𝟙 X) ×ₘ η) = 𝟙 (𝟙 X ≫ 𝟙 X) ×ₘ (s₁ ◁ η) := by
    refine Prod.ext ?_ ?_
    · simp
    · rfl
  have h1 : (tensorFun B).map₂ (a := (X, Y)) (b := (X, W)) (𝟙 (𝟙 X) ×ₘ (s₁ ◁ η)) ≫
        (tensorFun B).map₂ (a := (X, Y)) (b := (X, W)) ((λ_ (𝟙 X)).inv ×ₘ 𝟙 (s₁ ≫ s₂')) =
      (tensorFun B).map₂ (a := (X, Y)) (b := (X, W)) ((λ_ (𝟙 X)).inv ×ₘ 𝟙 (s₁ ≫ s₂)) ≫
        (tensorFun B).map₂ (a := (X, Y)) (b := (X, W)) (𝟙 (𝟙 X ≫ 𝟙 X) ×ₘ (s₁ ◁ η)) := by
    rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
    congr 1
    exact Prod.ext (by simp) (by simp)
  simp only [tensorLeftComp, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv,
    Iso.refl_inv, Category.assoc]
  rw [← Category.assoc, h1, Category.assoc, ← hw, Pseudofunctor.map₂_whisker_left]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The unit box on the right: `(U_X ⊗ r°_s⁻¹) ; (tensorLeftComp X s U_Z)⁻¹ = r°_{U_X ⊗ s}⁻¹ ; ((U_X ⊗ s) ◁ ι_{X,Z}⁻¹)`.
Proof: `whiskerLeft_mapId_inv` writes `(U_X ⊗ s) ◁ ι⁻¹` as `r° ; ⊗(r°_{(U_X, s)}⁻¹) ; χ`; the pair
`r°_{(U_X, s)}⁻¹ = (r°_{U_X}⁻¹, r°_s⁻¹)` is `(l°_{U_X}⁻¹, r°_s⁻¹)` by `unitors_equal`, and the two `⊗`-images compose
componentwise (`map₂_comp`, `Prod.ext`). -/
theorem tensorLeftComp_inv_unit (X : B) {Y Z : B} (s : Y ⟶ Z) :
    (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (ρ_ s).inv) ≫ (tensorLeftComp X s (𝟙 Z)).inv =
      (ρ_ (𝟙 X ⊗ₘ s)).inv ≫ (𝟙 X ⊗ₘ s) ◁ ((tensorFun B).mapId (X, Z)).inv := by
  have hρ : (ρ_ (𝟙 X ×ₘ s)).inv = (λ_ (𝟙 X)).inv ×ₘ (ρ_ s).inv := by
    have : λ_ (𝟙 X) = ρ_ (𝟙 X) := Iso.ext unitors_equal
    rw [this]; rfl
  rw [Pseudofunctor.whiskerLeft_mapId_inv, Iso.inv_hom_id_assoc]
  simp only [tensorLeftComp, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv,
    Iso.refl_inv]
  rw [← Category.assoc, ← PrelaxFunctor.map₂_comp]
  congr 2
  rw [hρ]
  exact Prod.ext (by simp) (by simp)

/-- The unit box on the left: `(U_X ⊗ l°_s⁻¹) ; (tensorLeftComp X U_Y s)⁻¹ = l°_{U_X ⊗ s}⁻¹ ; (ι_{X,Y}⁻¹ ▷ (U_X ⊗ s))`.
Proof: `whiskerRight_mapId_inv` and `l°_{(U_X, s)}⁻¹ = (l°_{U_X}⁻¹, l°_s⁻¹)` (no `unitors_equal` needed). -/
theorem tensorLeftComp_inv_unit_left (X : B) {Y Z : B} (s : Y ⟶ Z) :
    (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (λ_ s).inv) ≫ (tensorLeftComp X (𝟙 Y) s).inv =
      (λ_ (𝟙 X ⊗ₘ s)).inv ≫ ((tensorFun B).mapId (X, Y)).inv ▷ (𝟙 X ⊗ₘ s) := by
  have hlam : (λ_ (𝟙 X ×ₘ s)).inv = (λ_ (𝟙 X)).inv ×ₘ (λ_ s).inv := rfl
  rw [Pseudofunctor.whiskerRight_mapId_inv, Iso.inv_hom_id_assoc]
  simp only [tensorLeftComp, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv,
    Iso.refl_inv]
  rw [← Category.assoc, ← PrelaxFunctor.map₂_comp]
  congr 2
  rw [hlam]
  exact Prod.ext (by simp) (by simp)

/-- The right-hand twin of `tensorLeftComp_inv_unit_left`: `(l°_s⁻¹ ⊗ U_W) ; (tensorRightComp U_Y s W)⁻¹ =
l°_{s ⊗ U_W}⁻¹ ; (ι_{Y,W}⁻¹ ▷ (s ⊗ U_W))`. Proof: `whiskerRight_mapId_inv` and `l°_{(s, U_W)}⁻¹ = (l°_s⁻¹, l°_{U_W}⁻¹)`,
which is the idle component `l°_{U_W}` of `tensorRightComp`. -/
theorem tensorRightComp_inv_unit {Y Z : B} (s : Y ⟶ Z) (W : B) :
    (tensorFun B).map₂ ((λ_ s).inv ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp (𝟙 Y) s W).inv =
      (λ_ (s ⊗ₘ 𝟙 W)).inv ≫ ((tensorFun B).mapId (Y, W)).inv ▷ (s ⊗ₘ 𝟙 W) := by
  have hlam : (λ_ (s ×ₘ 𝟙 W)).inv = (λ_ s).inv ×ₘ (λ_ (𝟙 W)).inv := rfl
  rw [Pseudofunctor.whiskerRight_mapId_inv, Iso.inv_hom_id_assoc]
  simp only [tensorRightComp, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv,
    Iso.refl_inv]
  rw [← Category.assoc, ← PrelaxFunctor.map₂_comp]
  congr 2
  rw [hlam]
  exact Prod.ext (by simp) (by simp)

/-- The right-hand twin of `tensorLeftComp_inv_unit`: `(r°_s⁻¹ ⊗ U_W) ; (tensorRightComp s U_Z W)⁻¹ =
r°_{s ⊗ U_W}⁻¹ ; ((s ⊗ U_W) ◁ ι_{Z,W}⁻¹)`. Proof: `whiskerLeft_mapId_inv` and `r°_{(s, U_W)}⁻¹ = (r°_s⁻¹, r°_{U_W}⁻¹)`
with `r°_{U_W} = l°_{U_W}` (`unitors_equal`), the idle component of `tensorRightComp`. -/
theorem tensorRightComp_inv_unit_right {Y Z : B} (s : Y ⟶ Z) (W : B) :
    (tensorFun B).map₂ ((ρ_ s).inv ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp s (𝟙 Z) W).inv =
      (ρ_ (s ⊗ₘ 𝟙 W)).inv ≫ (s ⊗ₘ 𝟙 W) ◁ ((tensorFun B).mapId (Z, W)).inv := by
  have hρ : (ρ_ (s ×ₘ 𝟙 W)).inv = (ρ_ s).inv ×ₘ (λ_ (𝟙 W)).inv := by
    have : λ_ (𝟙 W) = ρ_ (𝟙 W) := Iso.ext unitors_equal
    rw [this]; rfl
  rw [Pseudofunctor.whiskerLeft_mapId_inv, Iso.inv_hom_id_assoc]
  simp only [tensorRightComp, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv,
    Iso.refl_inv]
  rw [← Category.assoc, ← PrelaxFunctor.map₂_comp]
  congr 2
  rw [hρ]
  exact Prod.ext (by simp) (by simp)

end Cattrace.MonoidalBicategory
