import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue.FiveStrandInvTensorLeftDef
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue.FiveStrandInvTensorLeftB

/-!
# `U_X' ⊗ fiveStrand⁻¹` pushed through the slot: the X'-slot of the closing link in normal form

Brick for R4a (`lem_three_block_openings_residue_tail_pentagon`, G1 hand LA, 2026-11-18; the lead's assignment 02:2xZ). The right tail of
the residue (O) carries `fiveStrand⁻¹` (Strands l. 327) inside the slot `U_{X'} ⊗ (−)` (`openingsResidueLinkSlot`); the matching with the left side
needs its atoms outside the slot. `fiveStrandInvTensorLeft` is the pushed form — DS's `fiveStrand_inv_normal` (ClosingSlotNormal: `k16Gen X Y' a`,
`pentagonInvPair Bx Y Z' Z`, `π⁻¹_{X,Y',Y,Ez}`, `whiskerLeftEquivUnit X η⁻¹`) carried through the pseudofunctor `tensorLeft X'` letter by letter by
lv's pipeline (`tensorLeft_map₂_id_comp`, `tensorLeft_map₂_whiskerLeft_weak`/`_whiskerRight_weak`, `tensorLeft_map₂_associator(_inv)`, the
unitor slots, `pentagonator_tensorLeft_inv`): the slot atoms `U_{X'} ⊗ k16Gen`, `U_{X'} ⊗ pentagonInvPair`, `(tensorLeftIso₃₂ X' π)⁻¹`,
`U_{X'} ⊗ whiskerLeftEquivUnit⁻¹` with the tensorators `tensorLeftComp`(`₃`) and the associators of `B` as glue (Lean's own print of the
pipeline's result, as lv's `pentVar₁TensorLeft`). The definition is the module FiveStrandInvTensorLeftDef, the pipeline's steps A and B the modules FiveStrandInvTensorLeftA
(`fiveStrand_inv_tensorLeft_split`) and FiveStrandInvTensorLeftB (`fiveStrand_inv_tensorLeft_whisker`; split for the 30 s budget);
`fiveStrand_inv_tensorLeft_normal` is the equation, its proof the last step (the associators and the unitor of the glue pushed,
`pentagonator_tensorLeft_inv`, the cleanup).
Binder `BraidedMonoidalBicategoryStructWeak` (`fiveStrand`'s); namespace `Cattrace.BraidedMonoidalBicategory`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]
variable (X X' Y Y' Z Z' : B)

/-- **`U_{X'} ⊗ fiveStrand⁻¹` in normal form**: the slot atom equals `fiveStrandInvTensorLeft`. The left-hand side is written with the letters of
`openTailTop`, `openRebracket ≫ openTailBot` spelled out (the form the chains of R4a carry). -/
theorem fiveStrand_inv_tensorLeft_normal :
    (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (fiveStrand X Y Y' Z Z').inv :
      𝟙 X' ×ₘ ((assoc X Y' ((Y ⊗ Z') ⊗ Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y' ⊗ₘ assoc Y Z' Z))) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ⟶
      𝟙 X' ×ₘ ((assocInv (X ⊗ Y') (Y ⊗ Z') Z ≫ (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z)) ≫
        ((assoc ((X ⊗ Y') ⊗ Y) Z' Z ≫ (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z))) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z)))) =
      fiveStrandInvTensorLeft X X' Y Y' Z Z' := by
  rw [fiveStrand_inv_tensorLeft_whisker]
  unfold fiveStrandInvTensorLeft
  repeat (first | rw [tensorLeft_map₂_associator] | rw [tensorLeft_map₂_associator_inv] | rw [tensorLeft_map₂_rightUnitor])
  repeat rw [pentagonator_tensorLeft_inv]
  simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id_assoc]
  conv_lhs => simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, ← comp_whiskerRight_assoc, ← comp_whiskerRight,
    Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Iso.inv_hom_id, whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
  conv_lhs => simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]

end Cattrace.BraidedMonoidalBicategory
