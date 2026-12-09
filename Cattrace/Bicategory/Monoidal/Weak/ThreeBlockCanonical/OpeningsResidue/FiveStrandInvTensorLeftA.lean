import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue.PentagonNormalFormsRows2Left
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.ClosingSlotNormal

/-!
# `U_X' ⊗ fiveStrand⁻¹` pushed through the slot, step A: the slot of the composite split into the slots of its factors

Brick for R4a (`lem_three_block_openings_residue_tail_pentagon`, G1 hand LA, 2026-11-18; the lead's assignment 02:2xZ). The right tail of
the residue (O) carries `fiveStrand⁻¹` (Strands l. 327) inside the slot `U_{X'} ⊗ (−)` (`openingsResidueLinkSlot`); the matching with the left side
needs its atoms outside the slot. `fiveStrandInvTensorLeft` is the pushed form — DS's `fiveStrand_inv_normal` (ClosingSlotNormal: `k16Gen X Y' a`,
`pentagonInvPair Bx Y Z' Z`, `π⁻¹_{X,Y',Y,Ez}`, `whiskerLeftEquivUnit X η⁻¹`) carried through the pseudofunctor `tensorLeft X'` letter by letter by
lv's pipeline (`tensorLeft_map₂_id_comp`, `tensorLeft_map₂_whiskerLeft_weak`/`_whiskerRight_weak`, `tensorLeft_map₂_associator(_inv)`, the
unitor slots, `pentagonator_tensorLeft_inv`): the slot atoms `U_{X'} ⊗ k16Gen`, `U_{X'} ⊗ pentagonInvPair`, `(tensorLeftIso₃₂ X' π)⁻¹`,
`U_{X'} ⊗ whiskerLeftEquivUnit⁻¹` with the tensorators `tensorLeftComp`(`₃`) and the associators of `B` as glue (Lean's own print of the
pipeline's result, as lv's `pentVar₁TensorLeft`). This module is the first half of the pipeline (split for the 30 s budget): `fiveStrand_inv_normal` rewritten, the `⊗≫` glue unfolded,
`tensorLeft_map₂_id_comp` applied — the slot of the composite as the composite of the slots of its factors (`fiveStrand_inv_tensorLeft_split`;
Lean's own print of that goal). The second half is the module FiveStrandInvTensorLeft.
Binder `BraidedMonoidalBicategoryStructWeak` (`fiveStrand`'s); namespace `Cattrace.BraidedMonoidalBicategory`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]
variable (X X' Y Y' Z Z' : B)

/-- **Step A of the push**: `U_{X'} ⊗ fiveStrand⁻¹` as the composite of the slots of the factors of `fiveStrand_inv_normal` (the `⊗≫` glue of
the normal form unfolded to associators, `tensorLeft_map₂_id_comp`). -/
theorem fiveStrand_inv_tensorLeft_split :
    (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (fiveStrand X Y Y' Z Z').inv :
      𝟙 X' ×ₘ ((assoc X Y' ((Y ⊗ Z') ⊗ Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y' ⊗ₘ assoc Y Z' Z))) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ⟶
      𝟙 X' ×ₘ ((assocInv (X ⊗ Y') (Y ⊗ Z') Z ≫ (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z)) ≫
        ((assoc ((X ⊗ Y') ⊗ Y) Z' Z ≫ (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z))) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z)))) =
      (tensorFun B).map₂
      (𝟙 (𝟙 X') ×ₘ
      (α_ (assoc X Y' ((Y ⊗ Z') ⊗ Z)) (𝟙 X ⊗ₘ 𝟙 Y' ⊗ₘ assoc Y Z' Z) (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))).hom) ≫
      (tensorFun B).map₂
      (𝟙 (𝟙 X') ×ₘ
      (α_ (assoc X Y' ((Y ⊗ Z') ⊗ Z)) (𝟙 X ⊗ₘ 𝟙 Y' ⊗ₘ assoc Y Z' Z) (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))).inv) ≫
      (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (k16Gen X Y' (assoc Y Z' Z)).hom ▷ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ≫
      (tensorFun B).map₂
      (𝟙 (𝟙 X') ×ₘ
      (α_ (𝟙 (X ⊗ Y') ⊗ₘ assoc Y Z' Z) (assoc X Y' (Y ⊗ Z' ⊗ Z)) (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))).hom) ≫
      (tensorFun B).map₂
      (𝟙 (𝟙 X') ×ₘ
      (pentagonInvPair (X ⊗ Y') Y Z' Z).hom ▷ (assoc X Y' (Y ⊗ Z' ⊗ Z) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)))) ≫
      (tensorFun B).map₂
      (𝟙 (𝟙 X') ×ₘ
      (α_ (assocInv (X ⊗ Y') (Y ⊗ Z') Z)
      ((assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z) ≫ assoc ((X ⊗ Y') ⊗ Y) Z' Z ≫ assoc (X ⊗ Y') Y (Z' ⊗ Z))
      (assoc X Y' (Y ⊗ Z' ⊗ Z) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)))).hom) ≫
      (tensorFun B).map₂
      (𝟙 (𝟙 X') ×ₘ
      assocInv (X ⊗ Y') (Y ⊗ Z') Z ◁
      (α_ (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z) (assoc ((X ⊗ Y') ⊗ Y) Z' Z ≫ assoc (X ⊗ Y') Y (Z' ⊗ Z))
      (assoc X Y' (Y ⊗ Z' ⊗ Z) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)))).hom) ≫
      (tensorFun B).map₂
      (𝟙 (𝟙 X') ×ₘ
      assocInv (X ⊗ Y') (Y ⊗ Z') Z ◁
      (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z) ◁
      (α_ (assoc ((X ⊗ Y') ⊗ Y) Z' Z) (assoc (X ⊗ Y') Y (Z' ⊗ Z))
      (assoc X Y' (Y ⊗ Z' ⊗ Z) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)))).hom) ≫
      (tensorFun B).map₂
      (𝟙 (𝟙 X') ×ₘ
      assocInv (X ⊗ Y') (Y ⊗ Z') Z ◁
      (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z) ◁
      assoc ((X ⊗ Y') ⊗ Y) Z' Z ◁
      (α_ (assoc (X ⊗ Y') Y (Z' ⊗ Z)) (assoc X Y' (Y ⊗ Z' ⊗ Z))
      (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))).inv) ≫
      (tensorFun B).map₂
      (𝟙 (𝟙 X') ×ₘ
      (α_ (assocInv (X ⊗ Y') (Y ⊗ Z') Z) (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z)
      (assoc ((X ⊗ Y') ⊗ Y) Z' Z ≫
      pentTgt X Y' Y (Z' ⊗ Z) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)))).inv) ≫
      (tensorFun B).map₂
      (𝟙 (𝟙 X') ×ₘ
      (α_ (openRebracket X Y Y' Z Z') (assoc ((X ⊗ Y') ⊗ Y) Z' Z)
      (pentTgt X Y' Y (Z' ⊗ Z) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)))).inv) ≫
      (tensorFun B).map₂
      (𝟙 (𝟙 X') ×ₘ
      (openRebracket X Y Y' Z Z' ≫ assoc ((X ⊗ Y') ⊗ Y) Z' Z) ◁
      (pentagonator X Y' Y (Z' ⊗ Z)).inv ▷ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ≫
      (tensorFun B).map₂
      (𝟙 (𝟙 X') ×ₘ
      (α_ (openRebracket X Y Y' Z Z') (assoc ((X ⊗ Y') ⊗ Y) Z' Z)
      (pentSrc X Y' Y (Z' ⊗ Z) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)))).hom) ≫
      (tensorFun B).map₂
      (𝟙 (𝟙 X') ×ₘ
      (α_ (assocInv (X ⊗ Y') (Y ⊗ Z') Z) (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z)
      (assoc ((X ⊗ Y') ⊗ Y) Z' Z ≫
      pentSrc X Y' Y (Z' ⊗ Z) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)))).hom) ≫
      (tensorFun B).map₂
      (𝟙 (𝟙 X') ×ₘ
      assocInv (X ⊗ Y') (Y ⊗ Z') Z ◁
      (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z) ◁
      assoc ((X ⊗ Y') ⊗ Y) Z' Z ◁
      (α_ (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z))
      (assoc X (Y' ⊗ Y) (Z' ⊗ Z) ≫ (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z)))
      (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))).hom) ≫
      (tensorFun B).map₂
      (𝟙 (𝟙 X') ×ₘ
      assocInv (X ⊗ Y') (Y ⊗ Z') Z ◁
      (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z) ◁
      assoc ((X ⊗ Y') ⊗ Y) Z' Z ◁
      (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ◁
      (α_ (assoc X (Y' ⊗ Y) (Z' ⊗ Z)) (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z))
      (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))).hom) ≫
      (tensorFun B).map₂
      (𝟙 (𝟙 X') ×ₘ
      assocInv (X ⊗ Y') (Y ⊗ Z') Z ◁
      (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z) ◁
      (α_ (assoc ((X ⊗ Y') ⊗ Y) Z' Z) (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z))
      (assoc X (Y' ⊗ Y) (Z' ⊗ Z) ≫
      (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z)) ≫
      (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)))).inv) ≫
      (tensorFun B).map₂
      (𝟙 (𝟙 X') ×ₘ
      assocInv (X ⊗ Y') (Y ⊗ Z') Z ◁
      (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z) ◁
      (α_ (assoc ((X ⊗ Y') ⊗ Y) Z' Z ≫ (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)))
      (assoc X (Y' ⊗ Y) (Z' ⊗ Z))
      ((𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z)) ≫
      (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)))).inv) ≫
      (tensorFun B).map₂
      (𝟙 (𝟙 X') ×ₘ
      (α_ (assocInv (X ⊗ Y') (Y ⊗ Z') Z) (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z)
      (openTailBot X Y Y' Z Z' ≫
      (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z)) ≫
      (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)))).inv) ≫
      (tensorFun B).map₂
      (𝟙 (𝟙 X') ×ₘ
      (α_ (openRebracket X Y Y' Z Z') (openTailBot X Y Y' Z Z')
      ((𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z)) ≫
      (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)))).inv) ≫
      (tensorFun B).map₂
      (𝟙 (𝟙 X') ×ₘ
      (openRebracket X Y Y' Z Z' ≫ openTailBot X Y Y' Z Z') ◁
      (whiskerLeftEquivUnit X (assocUnit Y' Y (Z' ⊗ Z))).inv) ≫
      (tensorFun B).map₂
      (𝟙 (𝟙 X') ×ₘ
      (α_ (openRebracket X Y Y' Z Z') (openTailBot X Y Y' Z Z')
      (𝟙 (X ⊗ (Y' ⊗ Y) ⊗ Z' ⊗ Z))).hom) ≫
      (tensorFun B).map₂
      (𝟙 (𝟙 X') ×ₘ
      (α_ (assocInv (X ⊗ Y') (Y ⊗ Z') Z) (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z)
      (openTailBot X Y Y' Z Z' ≫ 𝟙 (X ⊗ (Y' ⊗ Y) ⊗ Z' ⊗ Z))).hom) ≫
      (tensorFun B).map₂
      (𝟙 (𝟙 X') ×ₘ
      assocInv (X ⊗ Y') (Y ⊗ Z') Z ◁
      (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z) ◁
      (α_
      (assoc ((X ⊗ Y') ⊗ Y) Z' Z ≫
      (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)))
      (assoc X (Y' ⊗ Y) (Z' ⊗ Z))
      (𝟙 (X ⊗ (Y' ⊗ Y) ⊗ Z' ⊗ Z))).hom) ≫
      (tensorFun B).map₂
      (𝟙 (𝟙 X') ×ₘ
      assocInv (X ⊗ Y') (Y ⊗ Z') Z ◁
      (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z) ◁
      (α_ (assoc ((X ⊗ Y') ⊗ Y) Z' Z)
      (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z))
      (assoc X (Y' ⊗ Y) (Z' ⊗ Z) ≫
      𝟙 (X ⊗ (Y' ⊗ Y) ⊗ Z' ⊗ Z))).hom) ≫
      (tensorFun B).map₂
      (𝟙 (𝟙 X') ×ₘ
      assocInv (X ⊗ Y') (Y ⊗ Z') Z ◁
      (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z) ◁
      assoc ((X ⊗ Y') ⊗ Y) Z' Z ◁
      (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ◁
      (ρ_ (assoc X (Y' ⊗ Y) (Z' ⊗ Z))).hom) ≫
      (tensorFun B).map₂
      (𝟙 (𝟙 X') ×ₘ
      assocInv (X ⊗ Y') (Y ⊗ Z') Z ◁
      (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z) ◁
      (α_ (assoc ((X ⊗ Y') ⊗ Y) Z' Z)
      (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z))
      (assoc X (Y' ⊗ Y) (Z' ⊗ Z))).inv) ≫
      (tensorFun B).map₂
      (𝟙 (𝟙 X') ×ₘ
      (α_ (assocInv (X ⊗ Y') (Y ⊗ Z') Z)
      (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z)
      (openTailBot X Y Y' Z Z')).inv) := by
  rw [fiveStrand_inv_normal]
  conv_lhs => simp only [bicategoricalComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso,
    BicategoricalCoherence.right'_iso, BicategoricalCoherence.tensorRight_iso, BicategoricalCoherence.tensorRight'_iso,
    Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, Iso.symm_hom, Iso.symm_inv,
    Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_id, id_whiskerRight]
  repeat rw [tensorLeft_map₂_id_comp]

end Cattrace.BraidedMonoidalBicategory
