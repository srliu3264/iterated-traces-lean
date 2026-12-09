import Cattrace.Bicategory.Monoidal.ShadowRearrangement

/-!
# The tensorator cells of a monoidal bicategory are natural in their 1-cells

DAG node `lem_tensorator_cells_natural` (an agent's lemma, split off from step 1 of
`lem_shadow_rearrangement_natural_lower`). Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz
theorems*: not stated; the paper uses these naturalities tacitly ("commute by the naturality of the monoidal
symmetry map and the unit maps", line 1111).

Let `B` be a monoidal bicategory (`Cattrace.MonoidalBicategory`), `⊗ = tensorFun B`, with the composite cells of
`Cattrace.Bicategory.Monoidal.Basic` and `Cattrace.Bicategory.Monoidal.ShadowRearrangement`:
`tensorRightComp s₁ s₂ W : (s₁ ⊗ U_W) ⊙ (s₂ ⊗ U_W) ≅ (s₁ ⊙ s₂) ⊗ U_W` (the inverse tensorator and `⊗` applied to
`(1, λ)`), `tensorIdRight s X Y : s ⊗ (U_X ⊗ U_Y) ≅ s ⊗ U_{X⊗Y}` (the unit constraint of `⊗`),
`unitBlockMerge f g : (U_X ⊗ g) ⊙ (f ⊗ U_{Y'}) ≅ f ⊗ g`, `blockUnitMerge f g : (f ⊗ U_Y) ⊙ (U_{X'} ⊗ g) ≅ f ⊗ g`,
`blockInterchange f g = unitBlockMerge f g ≪≫ (blockUnitMerge f g).symm`, and the pseudonaturality 2-cells
`((lunitEquiv B).inv.naturality f).hom : (f ⊙ L•_Y) ⇒ (L•_X ⊙ (U_I ⊗ f))`, `(runitNat f).hom : ((f ⊗ U_I) ⊙ R_Y) ⇒
(R_X ⊙ f)` of the unitors. Composition is diagrammatic (`f ≫ g` is the paper's `f ⊙ g`); a 2-cell of `B × B` with
components `η`, `θ` is `η ×ₘ θ`, and `(tensorFun B).map₂ (η ×ₘ θ)` is the paper's `η ⊗ θ`.

## Statements

Every one of these cells is natural in the 1-cells it is built on: for 2-cells `η : s₁ ⇒ s₁'`, `θ : s₂ ⇒ s₂'`,
`φ : f ⇒ f'`, `ψ : g ⇒ g'`, the 2-cell placed on the source of the cell, whiskered into place, followed by the cell at
the targets, equals the cell at the sources followed by the 2-cell placed on the target:

* `tensorRightComp_natural_left`: `((η ⊗ 1) ▷ (s₂ ⊗ U_W)) ; χ⁻¹_{s₁', s₂} = χ⁻¹_{s₁, s₂} ; ((η ▷ s₂) ⊗ 1)`;
  `tensorRightComp_natural_right`: the same in `s₂`; `tensorRightComp_inv_natural_left/right`: the inverse forms;
* `map₂_mkHom_comp_id`, `map₂_id_mkHom_comp`: `(η ⊗ 1) ; (θ ⊗ 1) = (η ; θ) ⊗ 1` and its mirror (functoriality of
  `⊗` on 2-cells);
* `lunitInvNat_natural`, `runitNat_natural`, `runitNat_inv_natural`: the pseudonaturality cells of `L•` and `R` are
  natural in the 1-cell;
* `tensorIdRight_natural`, `tensorIdRight_inv_natural`: the unit constraint cell is natural in `s`;
* `unitBlockMerge_natural` (both blocks, `ψ` first), `unitBlockMerge_natural'` (both blocks, `φ` first),
  `unitBlockMerge_natural_left/right`, `blockUnitMerge_natural_left/right`, `blockInterchange_natural_left/right`:
  the block cells are natural in each block.

## Proofs

Each is Mathlib's naturality of the tensorator in either 1-cell, `Pseudofunctor.map₂_whiskerRight_comp_mapComp_inv`
and `Pseudofunctor.whiskerLeft_map₂_comp_mapComp_inv` (`lem_tensorator_natural`, `mathlib_pseudofunctor`), the
functoriality `map₂_comp` of `⊗` on 2-cells together with an equation of 2-cells of `B × B` checked componentwise
(`Prod.ext`) by the naturality of `λ_`, `ρ_` in `B` (`mathlib_associator_unitor_naturality`), or the axiom
`StrongTrans.naturality_naturality` of the pseudonatural transformations `L•`, `R`
(`mathlib_pseudonatural_transformation`); the inverse forms by `Iso.comp_inv_eq`; `blockInterchange` by composing
the two block cells; the whisker interchange `whisker_exchange` (`mathlib_whisker_exchange`) for the primed form.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `tensorRightComp x y W` is natural in `x`. -/
@[reassoc]
theorem tensorRightComp_natural_left {X Y Z : B} {x x' : X ⟶ Y} (η : x ⟶ x') (y : Y ⟶ Z) (W : B) :
    (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 W)) ▷ (y ⊗ₘ 𝟙 W) ≫ (tensorRightComp x' y W).hom =
      (tensorRightComp x y W).hom ≫ (tensorFun B).map₂ ((η ▷ y) ×ₘ 𝟙 (𝟙 W)) := by
  simp only [tensorRightComp, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc]
  rw [(tensorFun B).map₂_whiskerRight_comp_mapComp_inv_assoc, ← (tensorFun B).map₂_comp,
    ← (tensorFun B).map₂_comp]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- `tensorRightComp x y W` is natural in `y`. -/
@[reassoc]
theorem tensorRightComp_natural_right {X Y Z : B} (x : X ⟶ Y) {y y' : Y ⟶ Z} (η : y ⟶ y') (W : B) :
    (x ⊗ₘ 𝟙 W) ◁ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp x y' W).hom =
      (tensorRightComp x y W).hom ≫ (tensorFun B).map₂ ((x ◁ η) ×ₘ 𝟙 (𝟙 W)) := by
  simp only [tensorRightComp, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc]
  rw [(tensorFun B).whiskerLeft_map₂_comp_mapComp_inv_assoc, ← (tensorFun B).map₂_comp,
    ← (tensorFun B).map₂_comp]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- `(tensorRightComp x y W).inv` is natural in `x`. -/
@[reassoc]
theorem tensorRightComp_inv_natural_left {X Y Z : B} {x x' : X ⟶ Y} (η : x ⟶ x') (y : Y ⟶ Z) (W : B) :
    (tensorFun B).map₂ ((η ▷ y) ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp x' y W).inv =
      (tensorRightComp x y W).inv ≫ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 W)) ▷ (y ⊗ₘ 𝟙 W) := by
  rw [Iso.comp_inv_eq, Category.assoc, tensorRightComp_natural_left, Iso.inv_hom_id_assoc]

/-- `(tensorRightComp x y W).inv` is natural in `y`. -/
@[reassoc]
theorem tensorRightComp_inv_natural_right {X Y Z : B} (x : X ⟶ Y) {y y' : Y ⟶ Z} (η : y ⟶ y') (W : B) :
    (tensorFun B).map₂ ((x ◁ η) ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp x y' W).inv =
      (tensorRightComp x y W).inv ≫ (x ⊗ₘ 𝟙 W) ◁ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 W)) := by
  rw [Iso.comp_inv_eq, Category.assoc, tensorRightComp_natural_right, Iso.inv_hom_id_assoc]

/-- The pseudonaturality 2-cell of `L•` is natural in the 1-cell. -/
@[reassoc]
theorem lunitInvNat_natural {X Y : B} {M M' : X ⟶ Y} (α : M ⟶ M') :
    α ▷ lunitInv Y ≫ ((lunitEquiv B).inv.naturality M').hom =
      ((lunitEquiv B).inv.naturality M).hom ≫
        lunitInv X ◁ (tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ α) := by
  have h := (lunitEquiv B).inv.naturality_naturality (a := X) (b := Y) (f := M) (g := M') α
  exact h

/-- The pseudonaturality 2-cell of `R` is natural in the 1-cell. -/
@[reassoc]
theorem runitNat_natural {X Y : B} {M M' : X ⟶ Y} (α : M ⟶ M') :
    (tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 (unitObj B))) ▷ runit Y ≫ (runitNat M').hom =
      (runitNat M).hom ≫ runit X ◁ α := by
  have h := (runitEquiv B).hom.naturality_naturality (a := X) (b := Y) (f := M) (g := M') α
  exact h

/-- `⊗` on two 2-cells of `B × B` whose second components are identities, composed. -/
@[reassoc]
theorem map₂_mkHom_comp_id {X Y Z W : B} {x y z : X ⟶ Y} (η : x ⟶ y) (θ : y ⟶ z) (w : Z ⟶ W) :
    (tensorFun B).map₂ (a := (X, Z)) (b := (Y, W)) (η ×ₘ 𝟙 w) ≫
        (tensorFun B).map₂ (a := (X, Z)) (b := (Y, W)) (θ ×ₘ 𝟙 w) =
      (tensorFun B).map₂ (a := (X, Z)) (b := (Y, W)) ((η ≫ θ) ×ₘ 𝟙 w) := by
  rw [← (tensorFun B).map₂_comp]
  congr 1
  exact Prod.ext rfl (by simp)

/-- `⊗` on two 2-cells of `B × B` whose first components are identities, composed. -/
@[reassoc]
theorem map₂_id_mkHom_comp {X Y Z W : B} (w : Z ⟶ W) {x y z : X ⟶ Y} (η : x ⟶ y) (θ : y ⟶ z) :
    (tensorFun B).map₂ (a := (Z, X)) (b := (W, Y)) (𝟙 w ×ₘ η) ≫
        (tensorFun B).map₂ (a := (Z, X)) (b := (W, Y)) (𝟙 w ×ₘ θ) =
      (tensorFun B).map₂ (a := (Z, X)) (b := (W, Y)) (𝟙 w ×ₘ (η ≫ θ)) := by
  rw [← (tensorFun B).map₂_comp]
  congr 1
  exact Prod.ext (by simp) rfl

/-- The inverse pseudonaturality 2-cell of `R` is natural in the 1-cell. -/
@[reassoc]
theorem runitNat_inv_natural {X Y : B} {M M' : X ⟶ Y} (α : M ⟶ M') :
    runit X ◁ α ≫ (runitNat M').inv =
      (runitNat M).inv ≫ (tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 (unitObj B))) ▷ runit Y := by
  rw [Iso.comp_inv_eq, Category.assoc, runitNat_natural, Iso.inv_hom_id_assoc]

/-- `tensorIdRight s X Y` is natural in `s`. -/
@[reassoc]
theorem tensorIdRight_natural {Z W : B} {s s' : Z ⟶ W} (η : s ⟶ s') (X Y : B) :
    (tensorFun B).map₂ (a := (Z, X ⊗ Y)) (b := (W, X ⊗ Y)) (η ×ₘ 𝟙 (𝟙 X ⊗ₘ 𝟙 Y)) ≫
        (tensorIdRight s' X Y).hom =
      (tensorIdRight s X Y).hom ≫
        (tensorFun B).map₂ (a := (Z, X ⊗ Y)) (b := (W, X ⊗ Y)) (η ×ₘ 𝟙 (𝟙 (X ⊗ Y))) := by
  simp only [tensorIdRight, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [← (tensorFun B).map₂_comp, ← (tensorFun B).map₂_comp]
  congr 1
  exact Prod.ext (by simp) (by simp)

/-- The inverse of `tensorIdRight s X Y` is natural in `s`. -/
@[reassoc]
theorem tensorIdRight_inv_natural {Z W : B} {s s' : Z ⟶ W} (η : s ⟶ s') (X Y : B) :
    (tensorFun B).map₂ (a := (Z, X ⊗ Y)) (b := (W, X ⊗ Y)) (η ×ₘ 𝟙 (𝟙 (X ⊗ Y))) ≫
        (tensorIdRight s' X Y).inv =
      (tensorIdRight s X Y).inv ≫
        (tensorFun B).map₂ (a := (Z, X ⊗ Y)) (b := (W, X ⊗ Y)) (η ×ₘ 𝟙 (𝟙 X ⊗ₘ 𝟙 Y)) := by
  rw [Iso.comp_inv_eq, Category.assoc, tensorIdRight_natural, Iso.inv_hom_id_assoc]

/-- `unitBlockMerge f g` is natural in both blocks. -/
@[reassoc]
theorem unitBlockMerge_natural {X X' Y Y' : B} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} (φ : f ⟶ f')
    (ψ : g ⟶ g') :
    (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ ψ) ▷ (f ⊗ₘ 𝟙 Y') ≫
        (𝟙 X ⊗ₘ g') ◁ (tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 Y')) ≫ (unitBlockMerge f' g').hom =
      (unitBlockMerge f g).hom ≫ (tensorFun B).map₂ (φ ×ₘ ψ) := by
  simp only [unitBlockMerge, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Category.assoc]
  rw [(tensorFun B).whiskerLeft_map₂_comp_mapComp_inv_assoc,
    (tensorFun B).map₂_whiskerRight_comp_mapComp_inv_assoc, ← (tensorFun B).map₂_comp,
    ← (tensorFun B).map₂_comp, ← (tensorFun B).map₂_comp]
  congr 2
  exact Prod.ext (by simp) (by simp)


/-- `unitBlockMerge f g` is natural in both blocks, with the 2-cell of the first block applied first. -/
@[reassoc]
theorem unitBlockMerge_natural' {X X' Y Y' : B} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} (φ : f ⟶ f')
    (ψ : g ⟶ g') :
    (𝟙 X ⊗ₘ g) ◁ (tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 Y')) ≫
        (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ ψ) ▷ (f' ⊗ₘ 𝟙 Y') ≫ (unitBlockMerge f' g').hom =
      (unitBlockMerge f g).hom ≫ (tensorFun B).map₂ (φ ×ₘ ψ) := by
  rw [whisker_exchange_assoc, unitBlockMerge_natural]

/-- `unitBlockMerge f g` is natural in the second block. -/
@[reassoc]
theorem unitBlockMerge_natural_right {X X' Y Y' : B} (f : X ⟶ X') {g g' : Y ⟶ Y'} (ψ : g ⟶ g') :
    (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ ψ) ▷ (f ⊗ₘ 𝟙 Y') ≫ (unitBlockMerge f g').hom =
      (unitBlockMerge f g).hom ≫ (tensorFun B).map₂ (𝟙 f ×ₘ ψ) := by
  simp only [unitBlockMerge, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Category.assoc]
  rw [(tensorFun B).map₂_whiskerRight_comp_mapComp_inv_assoc, ← (tensorFun B).map₂_comp,
    ← (tensorFun B).map₂_comp]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- `unitBlockMerge f g` is natural in the first block. -/
@[reassoc]
theorem unitBlockMerge_natural_left {X X' Y Y' : B} {f f' : X ⟶ X'} (φ : f ⟶ f') (g : Y ⟶ Y') :
    (𝟙 X ⊗ₘ g) ◁ (tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 Y')) ≫ (unitBlockMerge f' g).hom =
      (unitBlockMerge f g).hom ≫ (tensorFun B).map₂ (φ ×ₘ 𝟙 g) := by
  simp only [unitBlockMerge, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Category.assoc]
  rw [(tensorFun B).whiskerLeft_map₂_comp_mapComp_inv_assoc, ← (tensorFun B).map₂_comp,
    ← (tensorFun B).map₂_comp]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- `blockUnitMerge f g` is natural in the second block. -/
@[reassoc]
theorem blockUnitMerge_natural_right {X X' Y Y' : B} (f : X ⟶ X') {g g' : Y ⟶ Y'} (ψ : g ⟶ g') :
    (f ⊗ₘ 𝟙 Y) ◁ (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ ψ) ≫ (blockUnitMerge f g').hom =
      (blockUnitMerge f g).hom ≫ (tensorFun B).map₂ (𝟙 f ×ₘ ψ) := by
  simp only [blockUnitMerge, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Category.assoc]
  rw [(tensorFun B).whiskerLeft_map₂_comp_mapComp_inv_assoc, ← (tensorFun B).map₂_comp,
    ← (tensorFun B).map₂_comp]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- `blockUnitMerge f g` is natural in the first block. -/
@[reassoc]
theorem blockUnitMerge_natural_left {X X' Y Y' : B} {f f' : X ⟶ X'} (φ : f ⟶ f') (g : Y ⟶ Y') :
    (tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 Y)) ▷ (𝟙 X' ⊗ₘ g) ≫ (blockUnitMerge f' g).hom =
      (blockUnitMerge f g).hom ≫ (tensorFun B).map₂ (φ ×ₘ 𝟙 g) := by
  simp only [blockUnitMerge, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Category.assoc]
  rw [(tensorFun B).map₂_whiskerRight_comp_mapComp_inv_assoc, ← (tensorFun B).map₂_comp,
    ← (tensorFun B).map₂_comp]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- `blockInterchange f g` is natural in the second block. -/
@[reassoc]
theorem blockInterchange_natural_right {X X' Y Y' : B} (f : X ⟶ X') {g g' : Y ⟶ Y'} (ψ : g ⟶ g') :
    (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ ψ) ▷ (f ⊗ₘ 𝟙 Y') ≫ (blockInterchange f g').hom =
      (blockInterchange f g).hom ≫ (f ⊗ₘ 𝟙 Y) ◁ (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ ψ) := by
  simp only [blockInterchange, Iso.trans_hom, Iso.symm_hom]
  rw [unitBlockMerge_natural_right_assoc, Category.assoc]
  congr 1
  rw [Iso.comp_inv_eq, Category.assoc, blockUnitMerge_natural_right, Iso.inv_hom_id_assoc]

/-- `blockInterchange f g` is natural in the first block. -/
@[reassoc]
theorem blockInterchange_natural_left {X X' Y Y' : B} {f f' : X ⟶ X'} (φ : f ⟶ f') (g : Y ⟶ Y') :
    (𝟙 X ⊗ₘ g) ◁ (tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 Y')) ≫ (blockInterchange f' g).hom =
      (blockInterchange f g).hom ≫ (tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 Y)) ▷ (𝟙 X' ⊗ₘ g) := by
  simp only [blockInterchange, Iso.trans_hom, Iso.symm_hom]
  rw [unitBlockMerge_natural_left_assoc, Category.assoc]
  congr 1
  rw [Iso.comp_inv_eq, Category.assoc, blockUnitMerge_natural_left, Iso.inv_hom_id_assoc]

end Cattrace.MonoidalBicategory
