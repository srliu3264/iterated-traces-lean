import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue.PentagonNormalFormsRows2Left
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.ClosingSlotNormal

/-!
# `U_X' ⊗ fiveStrand⁻¹` pushed through the slot: the 2-cell (definition module)

Brick for R4a (`lem_three_block_openings_residue_tail_pentagon`, G1 hand LA, 2026-11-18; the lead's assignment 02:2xZ). The right tail of
the residue (O) carries `fiveStrand⁻¹` (Strands l. 327) inside the slot `U_{X'} ⊗ (−)` (`openingsResidueLinkSlot`); the matching with the left side
needs its atoms outside the slot. `fiveStrandInvTensorLeft` is the pushed form — DS's `fiveStrand_inv_normal` (ClosingSlotNormal: `k16Gen X Y' a`,
`pentagonInvPair Bx Y Z' Z`, `π⁻¹_{X,Y',Y,Ez}`, `whiskerLeftEquivUnit X η⁻¹`) carried through the pseudofunctor `tensorLeft X'` letter by letter by
lv's pipeline (`tensorLeft_map₂_id_comp`, `tensorLeft_map₂_whiskerLeft_weak`/`_whiskerRight_weak`, `tensorLeft_map₂_associator(_inv)`, the
unitor slots, `pentagonator_tensorLeft_inv`): the slot atoms `U_{X'} ⊗ k16Gen`, `U_{X'} ⊗ pentagonInvPair`, `(tensorLeftIso₃₂ X' π)⁻¹`,
`U_{X'} ⊗ whiskerLeftEquivUnit⁻¹` with the tensorators `tensorLeftComp`(`₃`) and the associators of `B` as glue (Lean's own print of the
pipeline's result, as lv's `pentVar₁TensorLeft`). This module holds the definition `fiveStrandInvTensorLeft` (its elaboration alone costs ≈ 15 s); the equation
`fiveStrand_inv_tensorLeft_normal` is the module FiveStrandInvTensorLeft (proof = the pipeline).
Binder `BraidedMonoidalBicategoryStructWeak` (`fiveStrand`'s); namespace `Cattrace.BraidedMonoidalBicategory`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]
variable (X X' Y Y' Z Z' : B)

/-- **`U_{X'} ⊗ fiveStrand⁻¹` pushed through the slot**, as a 2-cell (Lean's print of lv's pipeline on `fiveStrand_inv_normal`). -/
def fiveStrandInvTensorLeft :
    𝟙 X' ⊗ₘ ((assoc X Y' ((Y ⊗ Z') ⊗ Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y' ⊗ₘ assoc Y Z' Z))) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ⟶
      𝟙 X' ⊗ₘ ((assocInv (X ⊗ Y') (Y ⊗ Z') Z ≫ (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z)) ≫
        ((assoc ((X ⊗ Y') ⊗ Y) Z' Z ≫ (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z))) ≫ assoc X (Y' ⊗ Y) (Z' ⊗ Z))) :=
  (tensorLeftComp X' (assoc X Y' ((Y ⊗ Z') ⊗ Z) ≫ (𝟙 X ⊗ₘ 𝟙 Y' ⊗ₘ assoc Y Z' Z)) (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))).inv ≫
      (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (k16Gen X Y' (assoc Y Z' Z)).hom) ▷ (𝟙 X' ⊗ₘ 𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ≫
      (tensorLeftComp X' (𝟙 (X ⊗ Y') ⊗ₘ assoc Y Z' Z) (assoc X Y' (Y ⊗ Z' ⊗ Z))).inv ▷
      (𝟙 X' ⊗ₘ 𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ≫
      (α_ (𝟙 X' ⊗ₘ 𝟙 (X ⊗ Y') ⊗ₘ assoc Y Z' Z) (𝟙 X' ⊗ₘ assoc X Y' (Y ⊗ Z' ⊗ Z))
      (𝟙 X' ⊗ₘ 𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))).hom ≫
      (𝟙 X' ⊗ₘ 𝟙 (X ⊗ Y') ⊗ₘ assoc Y Z' Z) ◁
      (tensorLeftComp X' (assoc X Y' (Y ⊗ Z' ⊗ Z)) (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))).hom ≫
      (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (pentagonInvPair (X ⊗ Y') Y Z' Z).hom) ▷
      (𝟙 X' ⊗ₘ assoc X Y' (Y ⊗ Z' ⊗ Z) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ≫
      (tensorLeftComp X' (assocInv (X ⊗ Y') (Y ⊗ Z') Z)
      ((assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z) ≫ assoc ((X ⊗ Y') ⊗ Y) Z' Z ≫ assoc (X ⊗ Y') Y (Z' ⊗ Z))).inv ▷
      (𝟙 X' ⊗ₘ assoc X Y' (Y ⊗ Z' ⊗ Z) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ≫
      (α_ (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') (Y ⊗ Z') Z)
      (𝟙 X' ⊗ₘ
      (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z) ≫ assoc ((X ⊗ Y') ⊗ Y) Z' Z ≫ assoc (X ⊗ Y') Y (Z' ⊗ Z))
      (𝟙 X' ⊗ₘ assoc X Y' (Y ⊗ Z' ⊗ Z) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)))).hom ≫
      (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') (Y ⊗ Z') Z) ◁
      (tensorLeftComp X' (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z)
      (assoc ((X ⊗ Y') ⊗ Y) Z' Z ≫ assoc (X ⊗ Y') Y (Z' ⊗ Z))).inv ▷
      (𝟙 X' ⊗ₘ assoc X Y' (Y ⊗ Z' ⊗ Z) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ≫
      (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') (Y ⊗ Z') Z) ◁
      (α_ (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z)
      (𝟙 X' ⊗ₘ assoc ((X ⊗ Y') ⊗ Y) Z' Z ≫ assoc (X ⊗ Y') Y (Z' ⊗ Z))
      (𝟙 X' ⊗ₘ assoc X Y' (Y ⊗ Z' ⊗ Z) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)))).hom ≫
      (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') (Y ⊗ Z') Z) ◁
      (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z) ◁
      (tensorLeftComp X' (assoc ((X ⊗ Y') ⊗ Y) Z' Z) (assoc (X ⊗ Y') Y (Z' ⊗ Z))).inv ▷
      (𝟙 X' ⊗ₘ assoc X Y' (Y ⊗ Z' ⊗ Z) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ≫
      (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') (Y ⊗ Z') Z) ◁
      (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z) ◁
      (α_ (𝟙 X' ⊗ₘ assoc ((X ⊗ Y') ⊗ Y) Z' Z) (𝟙 X' ⊗ₘ assoc (X ⊗ Y') Y (Z' ⊗ Z))
      (𝟙 X' ⊗ₘ assoc X Y' (Y ⊗ Z' ⊗ Z) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)))).hom ≫
      (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') (Y ⊗ Z') Z) ◁
      (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z) ◁
      (𝟙 X' ⊗ₘ assoc ((X ⊗ Y') ⊗ Y) Z' Z) ◁
      (𝟙 X' ⊗ₘ assoc (X ⊗ Y') Y (Z' ⊗ Z)) ◁
      (tensorLeftComp X' (assoc X Y' (Y ⊗ Z' ⊗ Z))
      (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))).inv ≫
      (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') (Y ⊗ Z') Z) ◁
      (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z) ◁
      (𝟙 X' ⊗ₘ assoc ((X ⊗ Y') ⊗ Y) Z' Z) ◁
      (α_ (𝟙 X' ⊗ₘ assoc (X ⊗ Y') Y (Z' ⊗ Z)) (𝟙 X' ⊗ₘ assoc X Y' (Y ⊗ Z' ⊗ Z))
      (𝟙 X' ⊗ₘ 𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))).inv ≫
      (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') (Y ⊗ Z') Z) ◁
      (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z) ◁
      (𝟙 X' ⊗ₘ assoc ((X ⊗ Y') ⊗ Y) Z' Z) ◁
      (tensorLeftComp X' (assoc (X ⊗ Y') Y (Z' ⊗ Z)) (assoc X Y' (Y ⊗ Z' ⊗ Z))).hom ▷
      (𝟙 X' ⊗ₘ 𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ≫
      (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') (Y ⊗ Z') Z) ◁
      (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z) ◁
      (𝟙 X' ⊗ₘ assoc ((X ⊗ Y') ⊗ Y) Z' Z) ◁
      (tensorLeftComp X' (assoc (X ⊗ Y') Y (Z' ⊗ Z) ≫ assoc X Y' (Y ⊗ Z' ⊗ Z))
      (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))).hom ≫
      (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') (Y ⊗ Z') Z) ◁
      (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z) ◁
      (tensorLeftComp X' (assoc ((X ⊗ Y') ⊗ Y) Z' Z)
      (pentTgt X Y' Y (Z' ⊗ Z) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)))).hom ≫
      (α_ (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') (Y ⊗ Z') Z) (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z)
      (𝟙 X' ⊗ₘ
      assoc ((X ⊗ Y') ⊗ Y) Z' Z ≫
      pentTgt X Y' Y (Z' ⊗ Z) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)))).inv ≫
      (tensorLeftComp X' (assocInv (X ⊗ Y') (Y ⊗ Z') Z)
      (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z)).hom ▷
      (𝟙 X' ⊗ₘ
      assoc ((X ⊗ Y') ⊗ Y) Z' Z ≫
      pentTgt X Y' Y (Z' ⊗ Z) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ≫
      (𝟙 X' ⊗ₘ openRebracket X Y Y' Z Z') ◁
      (tensorLeftComp X' (assoc ((X ⊗ Y') ⊗ Y) Z' Z)
      (pentTgt X Y' Y (Z' ⊗ Z) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)))).inv ≫
      (α_ (𝟙 X' ⊗ₘ openRebracket X Y Y' Z Z') (𝟙 X' ⊗ₘ assoc ((X ⊗ Y') ⊗ Y) Z' Z)
      (𝟙 X' ⊗ₘ
      pentTgt X Y' Y (Z' ⊗ Z) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)))).inv ≫
      (tensorLeftComp X' (openRebracket X Y Y' Z Z')
      (assoc ((X ⊗ Y') ⊗ Y) Z' Z)).hom ▷
      (𝟙 X' ⊗ₘ pentTgt X Y' Y (Z' ⊗ Z) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ≫
      (𝟙 X' ⊗ₘ openRebracket X Y Y' Z Z' ≫ assoc ((X ⊗ Y') ⊗ Y) Z' Z) ◁
      (tensorLeftComp X' (pentTgt X Y' Y (Z' ⊗ Z))
      (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))).inv ≫
      (𝟙 X' ⊗ₘ openRebracket X Y Y' Z Z' ≫ assoc ((X ⊗ Y') ⊗ Y) Z' Z) ◁
      (tensorLeftComp X' (assoc (X ⊗ Y') Y (Z' ⊗ Z))
      (assoc X Y' (Y ⊗ Z' ⊗ Z))).inv ▷
      (𝟙 X' ⊗ₘ 𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ≫
      (𝟙 X' ⊗ₘ openRebracket X Y Y' Z Z' ≫ assoc ((X ⊗ Y') ⊗ Y) Z' Z) ◁
      (tensorLeftIso₃₂ X' (pentagonator X Y' Y (Z' ⊗ Z))).inv ▷
      (𝟙 X' ⊗ₘ 𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ≫
      (𝟙 X' ⊗ₘ openRebracket X Y Y' Z Z' ≫ assoc ((X ⊗ Y') ⊗ Y) Z' Z) ◁
      (tensorLeftComp₃ X' (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z))
      (assoc X (Y' ⊗ Y) (Z' ⊗ Z))
      (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z))).hom ▷
      (𝟙 X' ⊗ₘ 𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ≫
      (𝟙 X' ⊗ₘ
      openRebracket X Y Y' Z Z' ≫ assoc ((X ⊗ Y') ⊗ Y) Z' Z) ◁
      (tensorLeftComp X' (pentSrc X Y' Y (Z' ⊗ Z))
      (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))).hom ≫
      (tensorLeftComp X' (openRebracket X Y Y' Z Z')
      (assoc ((X ⊗ Y') ⊗ Y) Z' Z)).inv ▷
      (𝟙 X' ⊗ₘ
      pentSrc X Y' Y (Z' ⊗ Z) ≫
      (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ≫
      (α_ (𝟙 X' ⊗ₘ openRebracket X Y Y' Z Z')
      (𝟙 X' ⊗ₘ assoc ((X ⊗ Y') ⊗ Y) Z' Z)
      (𝟙 X' ⊗ₘ
      pentSrc X Y' Y (Z' ⊗ Z) ≫
      (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)))).hom ≫
      (𝟙 X' ⊗ₘ openRebracket X Y Y' Z Z') ◁
      (tensorLeftComp X' (assoc ((X ⊗ Y') ⊗ Y) Z' Z)
      (pentSrc X Y' Y (Z' ⊗ Z) ≫
      (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)))).hom ≫
      (tensorLeftComp X' (assocInv (X ⊗ Y') (Y ⊗ Z') Z)
      (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z)).inv ▷
      (𝟙 X' ⊗ₘ
      assoc ((X ⊗ Y') ⊗ Y) Z' Z ≫
      pentSrc X Y' Y (Z' ⊗ Z) ≫
      (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ≫
      (α_ (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') (Y ⊗ Z') Z)
      (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z)
      (𝟙 X' ⊗ₘ
      assoc ((X ⊗ Y') ⊗ Y) Z' Z ≫
      pentSrc X Y' Y (Z' ⊗ Z) ≫
      (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)))).hom ≫
      (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') (Y ⊗ Z') Z) ◁
      (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z) ◁
      (tensorLeftComp X' (assoc ((X ⊗ Y') ⊗ Y) Z' Z)
      (pentSrc X Y' Y (Z' ⊗ Z) ≫
      (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)))).inv ≫
      (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') (Y ⊗ Z') Z) ◁
      (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z) ◁
      (𝟙 X' ⊗ₘ assoc ((X ⊗ Y') ⊗ Y) Z' Z) ◁
      (tensorLeftComp X'
      ((assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
      assoc X (Y' ⊗ Y) (Z' ⊗ Z) ≫
      (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z)))
      (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))).inv ≫
      (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') (Y ⊗ Z') Z) ◁
      (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z) ◁
      (𝟙 X' ⊗ₘ assoc ((X ⊗ Y') ⊗ Y) Z' Z) ◁
      (tensorLeftComp X'
      (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z))
      (assoc X (Y' ⊗ Y) (Z' ⊗ Z) ≫
      (𝟙 X ⊗ₘ
      assoc Y' Y (Z' ⊗ Z)))).inv ▷
      (𝟙 X' ⊗ₘ
      𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) ≫
      (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') (Y ⊗ Z') Z) ◁
      (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z) ◁
      (𝟙 X' ⊗ₘ assoc ((X ⊗ Y') ⊗ Y) Z' Z) ◁
      (α_
      (𝟙 X' ⊗ₘ
      assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z))
      (𝟙 X' ⊗ₘ
      assoc X (Y' ⊗ Y) (Z' ⊗ Z) ≫
      (𝟙 X ⊗ₘ assoc Y' Y (Z' ⊗ Z)))
      (𝟙 X' ⊗ₘ
      𝟙 X ⊗ₘ
      assocInv Y' Y (Z' ⊗ Z))).hom ≫
      (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') (Y ⊗ Z') Z) ◁
      (𝟙 X' ⊗ₘ
      assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z) ◁
      (𝟙 X' ⊗ₘ assoc ((X ⊗ Y') ⊗ Y) Z' Z) ◁
      (𝟙 X' ⊗ₘ
      assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ◁
      (tensorLeftComp X'
      (assoc X (Y' ⊗ Y) (Z' ⊗ Z))
      (𝟙 X ⊗ₘ
      assoc Y' Y
      (Z' ⊗ Z))).inv ▷
      (𝟙 X' ⊗ₘ
      𝟙 X ⊗ₘ
      assocInv Y' Y (Z' ⊗ Z)) ≫
      (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') (Y ⊗ Z') Z) ◁
      (𝟙 X' ⊗ₘ
      assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z) ◁
      (𝟙 X' ⊗ₘ
      assoc ((X ⊗ Y') ⊗ Y) Z' Z) ◁
      (𝟙 X' ⊗ₘ
      assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ◁
      (α_
      (𝟙 X' ⊗ₘ
      assoc X (Y' ⊗ Y) (Z' ⊗ Z))
      (𝟙 X' ⊗ₘ
      𝟙 X ⊗ₘ
      assoc Y' Y (Z' ⊗ Z))
      (𝟙 X' ⊗ₘ
      𝟙 X ⊗ₘ
      assocInv Y' Y
      (Z' ⊗ Z))).hom ≫
      (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') (Y ⊗ Z') Z) ◁
      (𝟙 X' ⊗ₘ
      assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z) ◁
      (𝟙 X' ⊗ₘ
      assoc ((X ⊗ Y') ⊗ Y) Z' Z) ◁
      (𝟙 X' ⊗ₘ
      assoc X Y' Y ⊗ₘ
      𝟙 (Z' ⊗ Z)) ◁
      (𝟙 X' ⊗ₘ
      assoc X (Y' ⊗ Y)
      (Z' ⊗ Z)) ◁
      (tensorLeftComp X'
      (𝟙 X ⊗ₘ
      assoc Y' Y (Z' ⊗ Z))
      (𝟙 X ⊗ₘ
      assocInv Y' Y
      (Z' ⊗ Z))).hom ≫
      (𝟙 X' ⊗ₘ
      assocInv (X ⊗ Y') (Y ⊗ Z') Z) ◁
      (𝟙 X' ⊗ₘ
      assocInv (X ⊗ Y') Y Z' ⊗ₘ
      𝟙 Z) ◁
      (𝟙 X' ⊗ₘ
      assoc ((X ⊗ Y') ⊗ Y) Z' Z) ◁
      (𝟙 X' ⊗ₘ
      assoc X Y' Y ⊗ₘ
      𝟙 (Z' ⊗ Z)) ◁
      (tensorLeftComp X'
      (assoc X (Y' ⊗ Y)
      (Z' ⊗ Z))
      ((𝟙 X ⊗ₘ
      assoc Y' Y
      (Z' ⊗ Z)) ≫
      (𝟙 X ⊗ₘ
      assocInv Y' Y
      (Z' ⊗ Z)))).hom ≫
      (𝟙 X' ⊗ₘ
      assocInv (X ⊗ Y') (Y ⊗ Z')
      Z) ◁
      (𝟙 X' ⊗ₘ
      assocInv (X ⊗ Y') Y Z' ⊗ₘ
      𝟙 Z) ◁
      (α_
      (𝟙 X' ⊗ₘ
      assoc ((X ⊗ Y') ⊗ Y) Z'
      Z)
      (𝟙 X' ⊗ₘ
      assoc X Y' Y ⊗ₘ
      𝟙 (Z' ⊗ Z))
      (𝟙 X' ⊗ₘ
      assoc X (Y' ⊗ Y)
      (Z' ⊗ Z) ≫
      (𝟙 X ⊗ₘ
      assoc Y' Y
      (Z' ⊗ Z)) ≫
      (𝟙 X ⊗ₘ
      assocInv Y' Y
      (Z' ⊗
      Z)))).inv ≫
      (𝟙 X' ⊗ₘ
      assocInv (X ⊗ Y') (Y ⊗ Z')
      Z) ◁
      (𝟙 X' ⊗ₘ
      assocInv (X ⊗ Y') Y Z' ⊗ₘ
      𝟙 Z) ◁
      (tensorLeftComp X'
      (assoc ((X ⊗ Y') ⊗ Y)
      Z' Z)
      (assoc X Y' Y ⊗ₘ
      𝟙 (Z' ⊗ Z))).hom ▷
      (𝟙 X' ⊗ₘ
      assoc X (Y' ⊗ Y)
      (Z' ⊗ Z) ≫
      (𝟙 X ⊗ₘ
      assoc Y' Y
      (Z' ⊗ Z)) ≫
      (𝟙 X ⊗ₘ
      assocInv Y' Y
      (Z' ⊗ Z))) ≫
      (𝟙 X' ⊗ₘ
      assocInv (X ⊗ Y') (Y ⊗ Z')
      Z) ◁
      (𝟙 X' ⊗ₘ
      assocInv (X ⊗ Y') Y
      Z' ⊗ₘ
      𝟙 Z) ◁
      (𝟙 X' ⊗ₘ
      assoc ((X ⊗ Y') ⊗ Y)
      Z' Z ≫
      (assoc X Y' Y ⊗ₘ
      𝟙 (Z' ⊗ Z))) ◁
      (tensorLeftComp X'
      (assoc X (Y' ⊗ Y)
      (Z' ⊗ Z))
      ((𝟙 X ⊗ₘ
      assoc Y' Y
      (Z' ⊗ Z)) ≫
      (𝟙 X ⊗ₘ
      assocInv Y' Y
      (Z' ⊗
      Z)))).inv ≫
      (𝟙 X' ⊗ₘ
      assocInv (X ⊗ Y')
      (Y ⊗ Z') Z) ◁
      (𝟙 X' ⊗ₘ
      assocInv (X ⊗ Y') Y
      Z' ⊗ₘ
      𝟙 Z) ◁
      (α_
      (𝟙 X' ⊗ₘ
      assoc
      ((X ⊗ Y') ⊗ Y)
      Z' Z ≫
      (assoc X Y' Y ⊗ₘ
      𝟙 (Z' ⊗ Z)))
      (𝟙 X' ⊗ₘ
      assoc X (Y' ⊗ Y)
      (Z' ⊗ Z))
      (𝟙 X' ⊗ₘ
      (𝟙 X ⊗ₘ
      assoc Y' Y
      (Z' ⊗ Z)) ≫
      (𝟙 X ⊗ₘ
      assocInv Y' Y
      (Z' ⊗
      Z)))).inv ≫
      (𝟙 X' ⊗ₘ
      assocInv (X ⊗ Y')
      (Y ⊗ Z') Z) ◁
      (𝟙 X' ⊗ₘ
      assocInv (X ⊗ Y') Y
      Z' ⊗ₘ
      𝟙 Z) ◁
      (tensorLeftComp X'
      (assoc
      ((X ⊗ Y') ⊗
      Y)
      Z' Z ≫
      (assoc X Y'
      Y ⊗ₘ
      𝟙 (Z' ⊗ Z)))
      (assoc X
      (Y' ⊗ Y)
      (Z' ⊗
      Z))).hom ▷
      (𝟙 X' ⊗ₘ
      (𝟙 X ⊗ₘ
      assoc Y' Y
      (Z' ⊗ Z)) ≫
      (𝟙 X ⊗ₘ
      assocInv Y' Y
      (Z' ⊗ Z))) ≫
      (𝟙 X' ⊗ₘ
      assocInv (X ⊗ Y')
      (Y ⊗ Z') Z) ◁
      (𝟙 X' ⊗ₘ
      assocInv (X ⊗ Y')
      Y Z' ⊗ₘ
      𝟙 Z) ◁
      (tensorLeftComp X'
      ((assoc
      ((X ⊗
      Y') ⊗
      Y)
      Z' Z ≫
      (assoc X Y'
      Y ⊗ₘ
      𝟙
      (Z' ⊗
      Z))) ≫
      assoc X
      (Y' ⊗ Y)
      (Z' ⊗ Z))
      ((𝟙 X ⊗ₘ
      assoc Y' Y
      (Z' ⊗
      Z)) ≫
      (𝟙 X ⊗ₘ
      assocInv Y'
      Y
      (Z' ⊗
      Z)))).hom ≫
      (α_
      (𝟙 X' ⊗ₘ
      assocInv
      (X ⊗ Y')
      (Y ⊗ Z') Z)
      (𝟙 X' ⊗ₘ
      assocInv
      (X ⊗ Y') Y
      Z' ⊗ₘ
      𝟙 Z)
      (𝟙 X' ⊗ₘ
      openTailBot X Y
      Y' Z Z' ≫
      (𝟙 X ⊗ₘ
      assoc Y' Y
      (Z' ⊗
      Z)) ≫
      (𝟙 X ⊗ₘ
      assocInv
      Y' Y
      (Z' ⊗
      Z)))).inv ≫
      (tensorLeftComp X'
      (assocInv
      (X ⊗ Y')
      (Y ⊗ Z') Z)
      (assocInv
      (X ⊗ Y') Y
      Z' ⊗ₘ
      𝟙 Z)).hom ▷
      (𝟙 X' ⊗ₘ
      openTailBot X Y
      Y' Z Z' ≫
      (𝟙 X ⊗ₘ
      assoc Y' Y
      (Z' ⊗
      Z)) ≫
      (𝟙 X ⊗ₘ
      assocInv
      Y' Y
      (Z' ⊗
      Z))) ≫
      (𝟙 X' ⊗ₘ
      openRebracket
      X Y Y' Z
      Z') ◁
      (tensorLeftComp
      X'
      (openTailBot
      X Y Y' Z
      Z')
      ((𝟙 X ⊗ₘ
      assoc Y'
      Y
      (Z' ⊗
      Z)) ≫
      (𝟙 X ⊗ₘ
      assocInv
      Y' Y
      (Z' ⊗
      Z)))).inv ≫
      (α_
      (𝟙 X' ⊗ₘ
      openRebracket
      X Y Y' Z
      Z')
      (𝟙 X' ⊗ₘ
      openTailBot
      X Y Y' Z
      Z')
      (𝟙 X' ⊗ₘ
      (𝟙 X ⊗ₘ
      assoc
      Y' Y
      (Z' ⊗
      Z)) ≫
      (𝟙 X ⊗ₘ
      assocInv
      Y' Y
      (Z' ⊗
      Z)))).inv ≫
      (tensorLeftComp
      X'
      (openRebracket
      X Y Y'
      Z Z')
      (openTailBot
      X Y Y'
      Z
      Z')).hom ▷
      (𝟙 X' ⊗ₘ
      (𝟙 X ⊗ₘ
      assoc
      Y' Y
      (Z' ⊗
      Z)) ≫
      (𝟙 X ⊗ₘ
      assocInv
      Y' Y
      (Z' ⊗
      Z))) ≫
      (𝟙 X' ⊗ₘ
      openRebracket
      X Y
      Y' Z
      Z' ≫
      openTailBot
      X Y
      Y' Z
      Z') ◁
      (tensorFun
      B).map₂
      (𝟙
      (𝟙
      X') ×ₘ
      (whiskerLeftEquivUnit
      X
      (assocUnit
      Y'
      Y
      (Z' ⊗
      Z))).inv) ≫
      (tensorLeftComp
      X'
      (openRebracket
      X
      Y
      Y'
      Z
      Z')
      (openTailBot
      X
      Y
      Y'
      Z
      Z')).inv ▷
      (𝟙 X' ⊗ₘ
      𝟙
      (X ⊗
      (Y' ⊗
      Y) ⊗
      Z' ⊗
      Z)) ≫
      (α_
      (𝟙
      X' ⊗ₘ
      openRebracket
      X
      Y
      Y'
      Z
      Z')
      (𝟙
      X' ⊗ₘ
      openTailBot
      X
      Y
      Y'
      Z
      Z')
      (𝟙
      X' ⊗ₘ
      𝟙
      (X ⊗
      (Y' ⊗
      Y) ⊗
      Z' ⊗
      Z))).hom ≫
      (𝟙 X' ⊗ₘ
      openRebracket
      X
      Y
      Y'
      Z
      Z') ◁
      (tensorLeftComp
      X'
      (openTailBot
      X
      Y
      Y'
      Z
      Z')
      (𝟙
      (X ⊗
      (Y' ⊗
      Y) ⊗
      Z' ⊗
      Z))).hom ≫
      (tensorLeftComp
      X'
      (assocInv
      (X ⊗
      Y')
      (Y ⊗
      Z')
      Z)
      (assocInv
      (X ⊗
      Y')
      Y
      Z' ⊗ₘ
      𝟙
      Z)).inv ▷
      (𝟙
      X' ⊗ₘ
      openTailBot
      X
      Y
      Y'
      Z
      Z' ≫
      𝟙
      (X ⊗
      (Y' ⊗
      Y) ⊗
      Z' ⊗
      Z)) ≫
      (α_
      (𝟙
      X' ⊗ₘ
      assocInv
      (X ⊗
      Y')
      (Y ⊗
      Z')
      Z)
      (𝟙
      X' ⊗ₘ
      assocInv
      (X ⊗
      Y')
      Y
      Z' ⊗ₘ
      𝟙
      Z)
      (𝟙
      X' ⊗ₘ
      openTailBot
      X
      Y
      Y'
      Z
      Z' ≫
      𝟙
      (X ⊗
      (Y' ⊗
      Y) ⊗
      Z' ⊗
      Z))).hom ≫
      (𝟙
      X' ⊗ₘ
      assocInv
      (X ⊗
      Y')
      (Y ⊗
      Z')
      Z) ◁
      (𝟙
      X' ⊗ₘ
      assocInv
      (X ⊗
      Y')
      Y
      Z' ⊗ₘ
      𝟙
      Z) ◁
      (tensorLeftComp
      X'
      ((assoc
      ((X ⊗
      Y') ⊗
      Y)
      Z'
      Z ≫
      (assoc
      X
      Y'
      Y ⊗ₘ
      𝟙
      (Z' ⊗
      Z))) ≫
      assoc
      X
      (Y' ⊗
      Y)
      (Z' ⊗
      Z))
      (𝟙
      (X ⊗
      (Y' ⊗
      Y) ⊗
      Z' ⊗
      Z))).inv ≫
      (𝟙
      X' ⊗ₘ
      assocInv
      (X ⊗
      Y')
      (Y ⊗
      Z')
      Z) ◁
      (𝟙
      X' ⊗ₘ
      assocInv
      (X ⊗
      Y')
      Y
      Z' ⊗ₘ
      𝟙
      Z) ◁
      (tensorLeftComp
      X'
      (assoc
      ((X ⊗
      Y') ⊗
      Y)
      Z'
      Z ≫
      (assoc
      X
      Y'
      Y ⊗ₘ
      𝟙
      (Z' ⊗
      Z)))
      (assoc
      X
      (Y' ⊗
      Y)
      (Z' ⊗
      Z))).inv ▷
      (𝟙
      X' ⊗ₘ
      𝟙
      (X ⊗
      (Y' ⊗
      Y) ⊗
      Z' ⊗
      Z)) ≫
      (𝟙
      X' ⊗ₘ
      assocInv
      (X ⊗
      Y')
      (Y ⊗
      Z')
      Z) ◁
      (𝟙
      X' ⊗ₘ
      assocInv
      (X ⊗
      Y')
      Y
      Z' ⊗ₘ
      𝟙
      Z) ◁
      (α_
      (𝟙
      X' ⊗ₘ
      assoc
      ((X ⊗
      Y') ⊗
      Y)
      Z'
      Z ≫
      (assoc
      X
      Y'
      Y ⊗ₘ
      𝟙
      (Z' ⊗
      Z)))
      (𝟙
      X' ⊗ₘ
      assoc
      X
      (Y' ⊗
      Y)
      (Z' ⊗
      Z))
      (𝟙
      X' ⊗ₘ
      𝟙
      (X ⊗
      (Y' ⊗
      Y) ⊗
      Z' ⊗
      Z))).hom ≫
      (𝟙
      X' ⊗ₘ
      assocInv
      (X ⊗
      Y')
      (Y ⊗
      Z')
      Z) ◁
      (𝟙
      X' ⊗ₘ
      assocInv
      (X ⊗
      Y')
      Y
      Z' ⊗ₘ
      𝟙
      Z) ◁
      (𝟙
      X' ⊗ₘ
      assoc
      ((X ⊗
      Y') ⊗
      Y)
      Z'
      Z ≫
      (assoc
      X
      Y'
      Y ⊗ₘ
      𝟙
      (Z' ⊗
      Z))) ◁
      (tensorLeftComp
      X'
      (assoc
      X
      (Y' ⊗
      Y)
      (Z' ⊗
      Z))
      (𝟙
      (X ⊗
      (Y' ⊗
      Y) ⊗
      Z' ⊗
      Z))).hom ≫
      (𝟙
      X' ⊗ₘ
      assocInv
      (X ⊗
      Y')
      (Y ⊗
      Z')
      Z) ◁
      (𝟙
      X' ⊗ₘ
      assocInv
      (X ⊗
      Y')
      Y
      Z' ⊗ₘ
      𝟙
      Z) ◁
      (tensorLeftComp
      X'
      (assoc
      ((X ⊗
      Y') ⊗
      Y)
      Z'
      Z)
      (assoc
      X
      Y'
      Y ⊗ₘ
      𝟙
      (Z' ⊗
      Z))).inv ▷
      (𝟙
      X' ⊗ₘ
      assoc
      X
      (Y' ⊗
      Y)
      (Z' ⊗
      Z) ≫
      𝟙
      (X ⊗
      (Y' ⊗
      Y) ⊗
      Z' ⊗
      Z)) ≫
      (𝟙
      X' ⊗ₘ
      assocInv
      (X ⊗
      Y')
      (Y ⊗
      Z')
      Z) ◁
      (𝟙
      X' ⊗ₘ
      assocInv
      (X ⊗
      Y')
      Y
      Z' ⊗ₘ
      𝟙
      Z) ◁
      (α_
      (𝟙
      X' ⊗ₘ
      assoc
      ((X ⊗
      Y') ⊗
      Y)
      Z'
      Z)
      (𝟙
      X' ⊗ₘ
      assoc
      X
      Y'
      Y ⊗ₘ
      𝟙
      (Z' ⊗
      Z))
      (𝟙
      X' ⊗ₘ
      assoc
      X
      (Y' ⊗
      Y)
      (Z' ⊗
      Z) ≫
      𝟙
      (X ⊗
      (Y' ⊗
      Y) ⊗
      Z' ⊗
      Z))).hom ≫
      (𝟙
      X' ⊗ₘ
      assocInv
      (X ⊗
      Y')
      (Y ⊗
      Z')
      Z) ◁
      (𝟙
      X' ⊗ₘ
      assocInv
      (X ⊗
      Y')
      Y
      Z' ⊗ₘ
      𝟙
      Z) ◁
      (𝟙
      X' ⊗ₘ
      assoc
      ((X ⊗
      Y') ⊗
      Y)
      Z'
      Z) ◁
      (𝟙
      X' ⊗ₘ
      assoc
      X
      Y'
      Y ⊗ₘ
      𝟙
      (Z' ⊗
      Z)) ◁
      (tensorLeftComp
      X'
      (assoc
      X
      (Y' ⊗
      Y)
      (Z' ⊗
      Z))
      (𝟙
      (X ⊗
      (Y' ⊗
      Y) ⊗
      Z' ⊗
      Z))).inv ≫
      (𝟙
      X' ⊗ₘ
      assocInv
      (X ⊗
      Y')
      (Y ⊗
      Z')
      Z) ◁
      (𝟙
      X' ⊗ₘ
      assocInv
      (X ⊗
      Y')
      Y
      Z' ⊗ₘ
      𝟙
      Z) ◁
      (𝟙
      X' ⊗ₘ
      assoc
      ((X ⊗
      Y') ⊗
      Y)
      Z'
      Z) ◁
      (𝟙
      X' ⊗ₘ
      assoc
      X
      Y'
      Y ⊗ₘ
      𝟙
      (Z' ⊗
      Z)) ◁
      (𝟙
      X' ⊗ₘ
      assoc
      X
      (Y' ⊗
      Y)
      (Z' ⊗
      Z)) ◁
      ((tensorFun
      B).mapId
      (X',
      X ⊗
      (Y' ⊗
      Y) ⊗
      Z' ⊗
      Z)).hom ≫
      (𝟙
      X' ⊗ₘ
      assocInv
      (X ⊗
      Y')
      (Y ⊗
      Z')
      Z) ◁
      (𝟙
      X' ⊗ₘ
      assocInv
      (X ⊗
      Y')
      Y
      Z' ⊗ₘ
      𝟙
      Z) ◁
      (𝟙
      X' ⊗ₘ
      assoc
      ((X ⊗
      Y') ⊗
      Y)
      Z'
      Z) ◁
      (𝟙
      X' ⊗ₘ
      assoc
      X
      Y'
      Y ⊗ₘ
      𝟙
      (Z' ⊗
      Z)) ◁
      (ρ_
      (𝟙
      X' ⊗ₘ
      assoc
      X
      (Y' ⊗
      Y)
      (Z' ⊗
      Z))).hom ≫
      (𝟙
      X' ⊗ₘ
      assocInv
      (X ⊗
      Y')
      (Y ⊗
      Z')
      Z) ◁
      (𝟙
      X' ⊗ₘ
      assocInv
      (X ⊗
      Y')
      Y
      Z' ⊗ₘ
      𝟙
      Z) ◁
      (α_
      (𝟙
      X' ⊗ₘ
      assoc
      ((X ⊗
      Y') ⊗
      Y)
      Z'
      Z)
      (𝟙
      X' ⊗ₘ
      assoc
      X
      Y'
      Y ⊗ₘ
      𝟙
      (Z' ⊗
      Z))
      (𝟙
      X' ⊗ₘ
      assoc
      X
      (Y' ⊗
      Y)
      (Z' ⊗
      Z))).inv ≫
      (𝟙
      X' ⊗ₘ
      assocInv
      (X ⊗
      Y')
      (Y ⊗
      Z')
      Z) ◁
      (𝟙
      X' ⊗ₘ
      assocInv
      (X ⊗
      Y')
      Y
      Z' ⊗ₘ
      𝟙
      Z) ◁
      (tensorLeftComp
      X'
      (assoc
      ((X ⊗
      Y') ⊗
      Y)
      Z'
      Z)
      (assoc
      X
      Y'
      Y ⊗ₘ
      𝟙
      (Z' ⊗
      Z))).hom ▷
      (𝟙
      X' ⊗ₘ
      assoc
      X
      (Y' ⊗
      Y)
      (Z' ⊗
      Z)) ≫
      (𝟙
      X' ⊗ₘ
      assocInv
      (X ⊗
      Y')
      (Y ⊗
      Z')
      Z) ◁
      (𝟙
      X' ⊗ₘ
      assocInv
      (X ⊗
      Y')
      Y
      Z' ⊗ₘ
      𝟙
      Z) ◁
      (tensorLeftComp
      X'
      (assoc
      ((X ⊗
      Y') ⊗
      Y)
      Z'
      Z ≫
      (assoc
      X
      Y'
      Y ⊗ₘ
      𝟙
      (Z' ⊗
      Z)))
      (assoc
      X
      (Y' ⊗
      Y)
      (Z' ⊗
      Z))).hom ≫
      (α_
      (𝟙
      X' ⊗ₘ
      assocInv
      (X ⊗
      Y')
      (Y ⊗
      Z')
      Z)
      (𝟙
      X' ⊗ₘ
      assocInv
      (X ⊗
      Y')
      Y
      Z' ⊗ₘ
      𝟙
      Z)
      (𝟙
      X' ⊗ₘ
      openTailBot
      X
      Y
      Y'
      Z
      Z')).inv ≫
      (tensorLeftComp
      X'
      (assocInv
      (X ⊗
      Y')
      (Y ⊗
      Z')
      Z)
      (assocInv
      (X ⊗
      Y')
      Y
      Z' ⊗ₘ
      𝟙
      Z)).hom ▷
      (𝟙
      X' ⊗ₘ
      openTailBot
      X
      Y
      Y'
      Z
      Z') ≫
      (tensorLeftComp
      X'
      (assocInv
      (X ⊗
      Y')
      (Y ⊗
      Z')
      Z ≫
      (assocInv
      (X ⊗
      Y')
      Y
      Z' ⊗ₘ
      𝟙
      Z))
      (openTailBot
      X
      Y
      Y'
      Z
      Z')).hom

end Cattrace.BraidedMonoidalBicategory
