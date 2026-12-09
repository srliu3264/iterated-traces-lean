import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.SlotUnitForms

/-!
# BRK-N, region 1: `braidInterchange` as `blockInterchange`, and the unit interchange solved

Helpers for the brick BRK-N (`BrickKillInterchange`; G1 hand LA, 2026-11-18): the interchanger of two braidings is the inverse of the landed generic
`blockInterchange` (`ShadowRearrangement`) at the two braidings, and `blockInterchange_id_unit` solved for the whiskered unit constraint — the form
in which the kill's `mapId` passes the interchange of the identity letter. Binder `[BraidedMonoidalBicategoryStructWeak B]`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- `braidInterchange X Y Z W = (blockInterchange b_{X,Z} b_{Y,W})⁻¹`: both are the tensorator sandwich of the unitors `(ρ, λ)`, `(λ⁻¹, ρ⁻¹)`. -/
theorem braidInterchange_eq_blockInterchange_symm (X Y Z W : B) :
    braidInterchange X Y Z W = (blockInterchange (braid X Z) (braid Y W)).symm := by
  ext
  simp only [braidInterchange, blockInterchange, unitBlockMerge, blockUnitMerge, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Category.assoc]

/-- `blockInterchange_id_unit` solved for `(U_X ⊗ g) ◁ ι_{X,Y'}`: the unit constraint of `⊗` passes the interchange of the identity letter
`(U_X ⊗ g) ⊙ (U_X ⊗ U_{Y'}) ≅ (U_X ⊗ U_Y) ⊙ (U_X ⊗ g)` and comes out as `ι_{X,Y} ▷ (U_X ⊗ g)`, up to the unitors. -/
theorem whiskerLeft_mapId_eq_blockInterchange_id {X Y Y' : B} (g : Y ⟶ Y') :
    (𝟙 X ⊗ₘ g) ◁ ((tensorFun B).mapId (X, Y')).hom =
      (blockInterchange (𝟙 X) g).hom ≫ ((tensorFun B).mapId (X, Y)).hom ▷ (𝟙 X ⊗ₘ g) ≫
        (λ_ (𝟙 X ⊗ₘ g)).hom ≫ (ρ_ (𝟙 X ⊗ₘ g)).inv := by
  have h := blockInterchange_id_unit (X := X) g
  rw [Iso.inv_comp_eq, ← whiskerLeftIso_inv, Iso.inv_comp_eq] at h
  rw [h]
  simp

end BraidedMonoidalBicategory
end Cattrace
