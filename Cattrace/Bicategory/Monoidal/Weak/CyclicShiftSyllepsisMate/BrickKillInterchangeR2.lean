import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.SlotUnitForms

/-!
# BRK-N, region 2: the second-slot twin of `blockInterchange_id_unit`

Helpers for the brick BRK-N (`BrickKillInterchange`; G1 hand LA, 2026-11-18). The landed `blockInterchange_id_unit` (`ShadowRearrangement`) treats the
FIRST block of `blockInterchange f g : (U_X ⊗ g) ⊙ (f ⊗ U_{Y'}) ≅ (f ⊗ U_Y) ⊙ (U_{X'} ⊗ g)` being the identity `U_X`; the right-factor orientation of BRK-N
needs the same fact for the SECOND block (`g = U_Y`), proved letter for letter as the landed one with the slots exchanged, and its solved form. (The
composite case in the second block is the landed `blockInterchange_comp_right`, `Weak/ThreeBlockCells/BlockInterchangeComp`.) Generic over
`[MonoidalBicategoryWeak B]`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace Cattrace
namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The right unit axiom of `⊗` at the 1-cell `(f, U_Y)`, solved for the removal of the unit block (the twin of `runitInv_whiskerLeft_mapId_inv`). -/
theorem runitInv_whiskerLeft_mapId_inv' {X X' Y : B} (f : X ⟶ X') :
    (ρ_ (f ⊗ₘ 𝟙 Y)).inv ≫ (f ⊗ₘ 𝟙 Y) ◁ ((tensorFun B).mapId (X', Y)).inv =
      (tensorFun B).map₂ (ρ_ (f ×ₘ 𝟙 Y)).inv ≫ ((tensorFun B).mapComp (f ×ₘ 𝟙 Y) (𝟙 (X', Y))).hom := by
  have h' : (tensorFun B).map₂ (ρ_ (f ×ₘ 𝟙 Y)).inv =
      (ρ_ (f ⊗ₘ 𝟙 Y)).inv ≫ (f ⊗ₘ 𝟙 Y) ◁ ((tensorFun B).mapId (X', Y)).inv ≫
        ((tensorFun B).mapComp (f ×ₘ 𝟙 Y) (𝟙 (X', Y))).inv := by
    rw [← cancel_epi ((tensorFun B).map₂ (ρ_ (f ×ₘ 𝟙 Y)).hom), ← PrelaxFunctor.map₂_comp,
      Iso.hom_inv_id, PrelaxFunctor.map₂_id, (tensorFun B).map₂_right_unitor]
    simp
  rw [h']
  simp

/-- The left unit axiom of `⊗` at the 1-cell `(f, U_Y)`, solved for the removal of the unit block (the twin of `lunitInv_mapId_inv_whiskerRight`). -/
theorem lunitInv_mapId_inv_whiskerRight' {X X' Y : B} (f : X ⟶ X') :
    (λ_ (f ⊗ₘ 𝟙 Y)).inv ≫ ((tensorFun B).mapId (X, Y)).inv ▷ (f ⊗ₘ 𝟙 Y) =
      (tensorFun B).map₂ (λ_ (f ×ₘ 𝟙 Y)).inv ≫ ((tensorFun B).mapComp (𝟙 (X, Y)) (f ×ₘ 𝟙 Y)).hom := by
  have h' : (tensorFun B).map₂ (λ_ (f ×ₘ 𝟙 Y)).inv =
      (λ_ (f ⊗ₘ 𝟙 Y)).inv ≫ ((tensorFun B).mapId (X, Y)).inv ▷ (f ⊗ₘ 𝟙 Y) ≫
        ((tensorFun B).mapComp (𝟙 (X, Y)) (f ×ₘ 𝟙 Y)).inv := by
    rw [← cancel_epi ((tensorFun B).map₂ (λ_ (f ×ₘ 𝟙 Y)).hom), ← PrelaxFunctor.map₂_comp,
      Iso.hom_inv_id, PrelaxFunctor.map₂_id, (tensorFun B).map₂_left_unitor]
    simp
  rw [h']
  simp

/-- **The unit case of the block interchange, second block.** With the second block the identity `U_Y`,
`blockInterchange f (U_Y) : (U_X ⊗ U_Y) ⊙ (f ⊗ U_Y) ≅ (f ⊗ U_Y) ⊙ (U_{X'} ⊗ U_Y)` is the unit constraint `ι` of `⊗` carried across
(the twin of `blockInterchange_id_unit`). -/
theorem blockInterchange_unit_id {X X' : B} (f : X ⟶ X') (Y : B) :
    (λ_ (f ⊗ₘ 𝟙 Y)).inv ≫ ((tensorFun B).mapId (X, Y)).inv ▷ (f ⊗ₘ 𝟙 Y) ≫ (blockInterchange f (𝟙 Y)).hom =
      (ρ_ (f ⊗ₘ 𝟙 Y)).inv ≫ (f ⊗ₘ 𝟙 Y) ◁ ((tensorFun B).mapId (X', Y)).inv := by
  rw [← Category.assoc, lunitInv_mapId_inv_whiskerRight', runitInv_whiskerLeft_mapId_inv']
  simp only [blockInterchange, unitBlockMerge, blockUnitMerge, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Category.assoc]
  erw [Iso.hom_inv_id_assoc]
  simp only [← Category.assoc, ← PrelaxFunctor.map₂_comp]
  congr 2
  exact Prod.ext (by simp) (by simp [unitors_inv_equal])

/-- `blockInterchange_unit_id` solved for `ι_{X,Y} ▷ (f ⊗ U_Y)`: the unit constraint passes the interchange of the identity second block and
comes out as `(f ⊗ U_Y) ◁ ι_{X',Y}`, up to the unitors (the twin of `whiskerLeft_mapId_eq_blockInterchange_id`). -/
theorem whiskerRight_mapId_eq_blockInterchange_unit {X X' : B} (f : X ⟶ X') (Y : B) :
    ((tensorFun B).mapId (X, Y)).hom ▷ (f ⊗ₘ 𝟙 Y) =
      (blockInterchange f (𝟙 Y)).hom ≫ (f ⊗ₘ 𝟙 Y) ◁ ((tensorFun B).mapId (X', Y)).hom ≫
        (ρ_ (f ⊗ₘ 𝟙 Y)).hom ≫ (λ_ (f ⊗ₘ 𝟙 Y)).inv := by
  have h := blockInterchange_unit_id f Y
  rw [Iso.inv_comp_eq, ← whiskerRightIso_inv, Iso.inv_comp_eq] at h
  rw [h]
  simp

end MonoidalBicategory
end Cattrace
