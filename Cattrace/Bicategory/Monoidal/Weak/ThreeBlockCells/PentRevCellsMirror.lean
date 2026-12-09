import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentRevCells
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracket
import Cattrace.Bicategory.Monoidal.TensorWith

/-!
# `pentagonator` as the mate of `pentShiftRight` (the mirror of PentRevCells' mate lemmas)

Three declarations moved byte-identical out of `ThreeBlockOpenings.EvalLinkPreCellsMirror` (G2 hand et) so that `ThreeBlockCells.PentagonCellPentRevMirror`
no longer imports an Openings module (in-place layering set, G2 hand et for G1's set, 2026-11-15): `tensorLeft_mapAdjunction_unit_mapId`
(the `tensorLeft` twin of `AdjunctionTransport.tensorRight_mapAdjunction_unit`), `pentShiftLeft_hom_mate_mirror`, `pentRev_hom_eq_pentShiftLeft_mirror`
(the generic mate lemmas come from PentRevCells).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section AdjUnitLeft

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- The unit of an adjunction carried by `W ⊗ −`, on the tensor 1-cells, with the unit constraint as `(tensorFun B).mapId (W, X)` (the
`tensorLeft` twin of `AdjunctionTransport.tensorRight_mapAdjunction_unit`; the Paper-level `TwoDualizableData.tensorLeft_mapAdjunction_unit`
states it with `tensorIdIso` under the strict binder). -/
theorem tensorLeft_mapAdjunction_unit_mapId (W : B) {X Y : B} {f : X ⟶ Y} {g : Y ⟶ X} (adj : f ⊣ g) :
    ((tensorLeft W).mapAdjunction adj).unit =
      ((tensorFun B).mapId (W, X)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ adj.unit) ≫ (tensorLeftComp W f g).inv := by
  rw [Pseudofunctor.mapAdjunction_unit, tensorLeft_mapId, tensorLeft_mapComp_eq, Iso.symm_hom]
  rfl

end AdjUnitLeft

section PentRevShift

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `pentShiftRight` is the mate of `pentagonator` along `a•_{X,Y,Z} ⊗ U_W ⊣ a_{X,Y,Z} ⊗ U_W`: insert the unit of the whiskered pair
(`whiskerLeftEquivCounit (assocUnit X Y Z) W` inverted), then `pentagonator ▷ (a ⊗ U_W)`. -/
theorem pentShiftLeft_hom_mate_mirror (X Y Z W : B) :
    (pentShiftRight W Z Y X).hom =
      𝟙 _ ⊗≫
        ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ assoc W (Z ⊗ Y) X) ◁
          (((tensorFun B).mapId (W, (Z ⊗ Y) ⊗ X)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (assocUnit Z Y X).hom) ≫
            (tensorLeftComp W (assoc Z Y X) (assocInv Z Y X)).inv) ⊗≫
        (pentagonator W Z Y X).hom ▷ (𝟙 W ⊗ₘ assocInv Z Y X) ⊗≫ 𝟙 _ := by
  have g2 := mate_of_mate_shift ((tensorLeft W).mapAdjunction (assocAdj Z Y X)) (assocAdj (W ⊗ Z) Y X)
    (assoc W Z Y ⊗ₘ 𝟙 X) (assoc W (Z ⊗ Y) X) (assoc W Z (Y ⊗ X)) (pentagonator W Z Y X).hom
  rw [tensorLeft_mapAdjunction_unit_mapId] at g2
  simp only [assocAdj_unit, assocAdj_counit, tensorLeft_map, tensorLeft_obj] at g2
  refine Eq.trans ?_ g2
  simp only [pentShiftRight, pentVar₂, varTgtLast, varSrcFirst, whiskerLeftEquivUnit, bicategoricalIsoComp, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, Iso.refl_hom, Iso.refl_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    Category.assoc]
  bicategory

/-- `pentagonator` is `pentShiftRight ▷ (a• ⊗ U_W)` closed by the counit of `a ⊗ U_W` against `a• ⊗ U_W` (the cells of
`prefixRegroupMirror` that `rebracketPreMirror` carries as one `pentagonator`). -/
theorem pentRev_hom_eq_pentShiftLeft_mirror (X Y Z W : B) :
    (pentagonator W Z Y X).hom =
      𝟙 _ ⊗≫ (pentShiftRight W Z Y X).hom ▷ (𝟙 W ⊗ₘ assoc Z Y X) ⊗≫
        (assoc (W ⊗ Z) Y X ≫ assoc W Z (Y ⊗ X)) ◁
          ((tensorLeftComp W (assocInv Z Y X) (assoc Z Y X)).hom ≫
            (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (assocCounit Z Y X).hom) ≫ ((tensorFun B).mapId (W, Z ⊗ (Y ⊗ X))).hom) ⊗≫ 𝟙 _ := by
  have g1 := mate_counit_cancel ((tensorLeft W).mapAdjunction (assocAdj Z Y X)) (assoc W Z Y ⊗ₘ 𝟙 X)
    (assoc W (Z ⊗ Y) X) (pentagonator W Z Y X).hom
  rw [tensorLeft_mapAdjunction_unit_mapId, tensorLeft_mapAdjunction_counit] at g1
  simp only [assocAdj_unit, assocAdj_counit, tensorLeft_map, tensorLeft_obj] at g1
  rw [pentShiftLeft_hom_mate_mirror]
  refine g1.symm.trans ?_
  bicategory

end PentRevShift

end Cattrace.MonoidalBicategory
