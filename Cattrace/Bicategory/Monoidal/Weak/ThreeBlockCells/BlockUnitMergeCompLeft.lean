import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitBlockMergeComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeCompFirst

/-!
# S2 toolkit: the block-unit merge at a composite block (first argument)

The cell `blockUnitMerge (f₁ ⊙ f₂) g : ((f₁ ⊙ f₂) ⊗ U_Y) ⊙ (U_{X'} ⊗ g) ≅ (f₁ ⊙ f₂) ⊗ g` at a composite block (the join of the box
`x ⊙ Q''` with `M ⊗ 1` in `lem_three_block_openings_sort_bot_levels_bottom_cut`, step (5)) decomposes: the box split in front by
`tensorRightComp f₁ f₂ Y`, the second letter `f₂` interchanged backwards with `g` (`blockInterchange f₂ g`, inverted), the merge at `f₁`, and
`compTensorRightId g f₁ f₂` absorbing `f₂ ⊗ U_{Y'}` into the block. Derived from `blockInterchange_comp_hom` (`BlockInterchangeCompFirst`)
and SB's `unitBlockMerge_comp_left` (`UnitBlockMergeComp`) through `blockUnitMerge f g = (blockInterchange f g).symm ≪≫ unitBlockMerge f g`
(`blockInterchange = unitBlockMerge ≪≫ blockUnitMerge.symm`). The mirror of su's `blockUnitMerge_comp_right` (composite in the SECOND argument).
Binder `MonoidalBicategoryWeak` (that of `blockUnitMerge` and `compTensorRightId`). G2 hand hb, 2026-11-14; registry
`lean/.sandbox/G2/residue_design/BRICKS.md`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `blockUnitMerge f g` is the interchange read backwards followed by the unit-block merge. -/
theorem blockUnitMerge_hom_eq_interchange_inv {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (blockUnitMerge f g).hom = (blockInterchange f g).inv ≫ (unitBlockMerge f g).hom := by
  simp only [blockInterchange, Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- S2 for the block-unit merge at a composite block in the FIRST argument:
`blockUnitMerge (f₁ ⊙ f₂) g = (χ⁻¹_{f₁,f₂} ▷ (U_{X'} ⊗ g)) ; α ; ((f₁ ⊗ U_Y) ◁ (blockInterchange f₂ g)⁻¹) ; α⁻¹ ;
(blockUnitMerge f₁ g ▷ (f₂ ⊗ U_{Y'})) ; compTensorRightId g f₁ f₂`, `χ = tensorRightComp`. -/
theorem blockUnitMerge_comp_left {X X₁ X' Y Y' : B} (f₁ : X ⟶ X₁) (f₂ : X₁ ⟶ X') (g : Y ⟶ Y') :
    (blockUnitMerge (f₁ ≫ f₂) g).hom =
      (tensorRightComp f₁ f₂ Y).inv ▷ (𝟙 X' ⊗ₘ g) ≫ (α_ _ _ _).hom ≫
        (f₁ ⊗ₘ 𝟙 Y) ◁ (blockInterchange f₂ g).inv ≫ (α_ _ _ _).inv ≫
        (blockUnitMerge f₁ g).hom ▷ (f₂ ⊗ₘ 𝟙 Y') ≫ (compTensorRightId g f₁ f₂).hom := by
  rw [blockUnitMerge_hom_eq_interchange_inv, blockUnitMerge_hom_eq_interchange_inv, unitBlockMerge_comp_left, Iso.inv_comp_eq,
    blockInterchange_comp_hom]
  simp only [Category.assoc, comp_whiskerRight, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc,
    whiskerLeft_hom_inv_assoc]
