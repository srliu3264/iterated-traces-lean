import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockUnitMergeComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeCompRightInv

/-!
# MIRROR — S2 toolkit: the block-unit merge at a composite block (first argument)

DAG node `lem_three_block_openings_sort_bot_upper_levels_bottom_cut` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of hb's
`BlockUnitMergeCompLeft` (86729ee9), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror; the composite in the SECOND argument of `unitBlockMerge`; needs `blockInterchange_comp_right_inv` (hand-written here)).
The Lean text is authoritative; the paragraph below is hb's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). PREPARED 2026-11-14 for the batch after G1's green.

The cell `unitBlockMerge (f₁ ⊙ f₂) g : ((f₁ ⊙ f₂) ⊗ U_Y) ⊙ (U_{X'} ⊗ g) ≅ (f₁ ⊙ f₂) ⊗ g` at a composite block (the join of the box
`x ⊙ Q''` with `1 ⊗ M` in `lem_three_block_openings_sort_bot_levels_bottom_cut`, step (5)) decomposes: the box split in front by
`tensorLeftComp f₁ f₂ Y`, the second letter `f₂` interchanged backwards with `g` (`blockInterchange f₂ g`, inverted), the merge at `f₁`, and
`compTensorLeftId g f₁ f₂` absorbing `f₂ ⊗ U_{Y'}` into the block. Derived from `blockInterchange_comp_right_inv` (`BlockInterchangeCompFirst`)
and SB's `blockUnitMerge_comp_right` (`UnitBlockMergeComp`) through `unitBlockMerge f g = (blockInterchange f g).symm ≪≫ blockUnitMerge f g`
(`blockInterchange = blockUnitMerge ≪≫ blockUnitMerge.symm`). The mirror of su's `unitBlockMerge_comp_left` (composite in the SECOND argument).
Binder `MonoidalBicategoryWeak` (that of `unitBlockMerge` and `compTensorLeftId`). G2 hand hb, 2026-11-14; registry
`lean/.sandbox/G2/residue_design/BRICKS.md`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- Mirror of `blockUnitMerge_hom_eq_interchange_inv` (`BlockUnitMergeCompLeft`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `blockUnitMerge f g` is the interchange read backwards followed by the unit-block merge. -/
theorem unitBlockMerge_hom_eq_interchange_hom {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (unitBlockMerge g f).hom =
      (blockInterchange g f).hom ≫ (blockUnitMerge g f).hom := by
  simp only [blockInterchange, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.trans_hom, Iso.symm_hom]

/-- Mirror of `blockUnitMerge_comp_left` (`BlockUnitMergeCompLeft`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). S2 for the block-unit merge at a composite block in the FIRST argument:
`blockUnitMerge (f₁ ⊙ f₂) g = (χ⁻¹_{f₁,f₂} ▷ (U_{X'} ⊗ g)) ; α ; ((f₁ ⊗ U_Y) ◁ (blockInterchange f₂ g)⁻¹) ; α⁻¹ ;
(blockUnitMerge f₁ g ▷ (f₂ ⊗ U_{Y'})) ; compTensorLeftId g f₁ f₂`, `χ = tensorLeftComp`. -/
theorem unitBlockMerge_comp_right_interchange {X X₁ X' Y Y' : B} (f₁ : X ⟶ X₁) (f₂ : X₁ ⟶ X') (g : Y ⟶ Y') :
    (unitBlockMerge g (f₁ ≫ f₂)).hom =
      (tensorLeftComp Y f₁ f₂).inv ▷ (g ⊗ₘ 𝟙 X') ≫ (α_ _ _ _).hom ≫ (𝟙 Y ⊗ₘ f₁) ◁ (blockInterchange g f₂).hom ≫ (α_ _ _ _).inv ≫ (unitBlockMerge g f₁).hom ▷ (𝟙 Y' ⊗ₘ f₂) ≫ (compTensorLeftId g f₁ f₂).hom := by
  rw [unitBlockMerge_hom_eq_interchange_hom, unitBlockMerge_hom_eq_interchange_hom, blockUnitMerge_comp_right, blockInterchange_comp_right]
  simp only [Category.assoc, comp_whiskerRight, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc]