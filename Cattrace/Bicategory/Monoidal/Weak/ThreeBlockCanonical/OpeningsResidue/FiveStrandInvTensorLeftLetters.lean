import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue.FiveStrandInvTensorLeftDef
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells
import Cattrace.Bicategory.Monoidal.ShadowRearrangement

import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue.FiveStrandInvTensorLeftLettersA
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue.FiveStrandInvTensorLeftLettersB
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue.FiveStrandInvTensorLeftLettersC
/-!
# `U_X' ⊗ fiveStrand⁻¹` pushed through the slot, re-glued letter by letter (brick: statement only)

STATEMENT by G1 hand LA (2026-11-18, 09:5xZ), typechecked with `sorry`; the proof is a text-protocol item (RB). Part of R4a
(`lem_three_block_openings_residue_tail_pentagon`): the right tail's top — `tensorLeftComp` twice (the three top letters merged),
`fiveStrandInvTensorLeft X X' Y Y' Z Z'` (lv's pipeline on DS's `fiveStrand_inv_normal`, FiveStrandInvTensorLeftDef), three `tensorLeftComp⁻¹`
(the output split into `U_X' ⊗ (a•_{Bx,By,Z} ⊙ (a•_{Bx,Y,Z'} ⊗ U_Z))`, `U_X' ⊗ a_{V,Z',Z}`, `U_X' ⊗ (a_{X,Y',Y} ⊗ U_Ez)`, `U_X' ⊗ a_{X,Ey,Ez}`) — equals the same
content with the glue arranged as the left tail carries it: `tensorLeftComp` (the first two letters merged), `U_X' ⊗ k16Gen X Y' a_{Y,Z',Z}` as the slot
atom `(tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (k16Gen …).hom)`, `tensorLeftComp⁻¹` (TailPentagonPairY4K's atoms 0–2), then `U_X' ⊗ pentagonInvPair Bx Y Z' Z`
as a slot atom on the letter `U_X' ⊗ (U_Bx ⊗ a_{Y,Z',Z})`, three `tensorLeftComp⁻¹` splitting its four output letters, `tensorLeftComp` merging the first
two back (the composite letter `openRebracket` under `U_X'` that the right tail's later atoms whisker), `(tensorLeftIso₃₂ X' (pentagonator X Y' Y (Z' ⊗ Z))).inv`
on `U_X' ⊗ a_{Bx,Y,Ez} ⊙ U_X' ⊗ a_{X,Y',K}` (the left tail's atom 19) and the unit `(whiskerLeftEquivUnit X' (whiskerLeftEquivUnit X (assocUnit Y' Y Ez))).inv`
on the last two letters (= the left tail's atoms 23–26, 31 by `k16Gen_unit_pair X' X (assocUnit Y' Y Ez)`).

Proof route (words): `fiveStrand_inv_tensorLeft_normal` (FiveStrandInvTensorLeft) writes the left-hand side's middle atom as the slot
`(tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (fiveStrand X Y Y' Z Z').inv)`; `fiveStrand_inv_normal` (ClosingSlotNormal) opens `fiveStrand⁻¹` into `k16Gen X Y' a_{Y,Z',Z}`,
`pentagonInvPair Bx Y Z' Z`, `π⁻¹_{X,Y',Y,Ez}`, `(whiskerLeftEquivUnit X η_{Y',Y,Ez})⁻¹` (whiskered, with `⊗≫` glue); then the pseudofunctor laws of
`tensorLeft X'` — `tensor_map₂_prod_id_comp` (`map₂ (𝟙 ×ₘ (p ≫ q))` splits), `tensorLeft_map₂_whiskerLeft_weak` / `tensorLeft_map₂_whiskerRight_weak`
(whiskers out of the slot, with `tensorLeftComp`), `tensorLeft_map₂_associator(_inv)`, the unitor slots — and the definitions of `tensorLeftIso₃₂`
(= `tensorLeftComp₃ ≪≫ map₂Iso (𝟙 × e) ≪≫ tensorLeftComp⁻¹`) and `whiskerLeftEquivUnit` (= `mapId⁻¹ ≪≫ map₂Iso (𝟙 × η) ≪≫ tensorLeftComp⁻¹`); the
tensorator bookkeeping by the pseudofunctor axioms of `tensorFun` (`tensorLeftComp₃` vs iterated `tensorLeftComp`), `bicategory` for the associators.
USE in R4a (hand LA): `rw` in the right chain's first block (TailPentagonPairY8Y's segment), after which the right side's F2 block
(`f2block_right X' (X ⊗ Y') Y Z' Z`, F2Block.lean) is contiguous and its two F1 atoms join the left side's atoms 19–31.
Binder `BraidedMonoidalBicategoryStructWeak` (that of `fiveStrandInvTensorLeft`); namespace `Cattrace.BraidedMonoidalBicategory`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]
variable (X X' Y Y' Z Z' : B)

/-- (private helper, RB) the inverse of a whiskered unit unfolded: tensorator, the slot of `η⁻¹`, the unit constraint. -/
private theorem whiskerLeftEquivUnit_inv_eq_RB (V : B) {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (η : 𝟙 Y ≅ s ≫ s') :
    (whiskerLeftEquivUnit V η).inv =
      (tensorLeftComp V s s').hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 V) ×ₘ η.inv) ≫ ((tensorFun B).mapId (V, Y)).hom := by
  simp [whiskerLeftEquivUnit]

/-- **The right tail's top re-glued**: `tensorLeftComp, tensorLeftComp, fiveStrandInvTensorLeft, tensorLeftComp⁻¹ ×3` equals `tensorLeftComp`,
`U_X' ⊗ k16Gen`, `tensorLeftComp⁻¹`, `U_X' ⊗ pentagonInvPair Bx Y Z' Z`, three splits, the merge of the first two letters, `(tensorLeftIso₃₂ X' π_{X,Y',Y,Ez})⁻¹`,
`(whiskerLeftEquivUnit X' (whiskerLeftEquivUnit X η_{Y',Y,Ez}))⁻¹` (see the module docstring). Statement only. -/
theorem fiveStrand_inv_tensorLeft_letters :
    (𝟙 _ ⊗≫
      (tensorLeftComp X' (assoc X Y' ((Y ⊗ Z') ⊗ Z)) ((𝟙 X) ⊗ₘ ((𝟙 Y') ⊗ₘ (assoc Y Z' Z)))).hom ▷ (((𝟙 X') ⊗ₘ ((𝟙 X) ⊗ₘ (assocInv Y' Y (Z' ⊗ Z))))) ⊗≫
      (tensorLeftComp X' ((assoc X Y' ((Y ⊗ Z') ⊗ Z)) ≫ ((𝟙 X) ⊗ₘ ((𝟙 Y') ⊗ₘ (assoc Y Z' Z)))) ((𝟙 X) ⊗ₘ (assocInv Y' Y (Z' ⊗ Z)))).hom ⊗≫
      fiveStrandInvTensorLeft X X' Y Y' Z Z' ⊗≫
      (tensorLeftComp X' ((assocInv (X ⊗ Y') (Y ⊗ Z') Z) ≫ ((assocInv (X ⊗ Y') Y Z') ⊗ₘ (𝟙 Z))) (((assoc ((X ⊗ Y') ⊗ Y) Z' Z) ≫ ((assoc X Y' Y) ⊗ₘ (𝟙 (Z' ⊗ Z)))) ≫ (assoc X (Y' ⊗ Y) (Z' ⊗ Z)))).inv ⊗≫
      (((𝟙 X') ⊗ₘ ((assocInv (X ⊗ Y') (Y ⊗ Z') Z) ≫ ((assocInv (X ⊗ Y') Y Z') ⊗ₘ (𝟙 Z))))) ◁ (tensorLeftComp X' ((assoc ((X ⊗ Y') ⊗ Y) Z' Z) ≫ ((assoc X Y' Y) ⊗ₘ (𝟙 (Z' ⊗ Z)))) (assoc X (Y' ⊗ Y) (Z' ⊗ Z))).inv ⊗≫
      (((𝟙 X') ⊗ₘ ((assocInv (X ⊗ Y') (Y ⊗ Z') Z) ≫ ((assocInv (X ⊗ Y') Y Z') ⊗ₘ (𝟙 Z))))) ◁ ((tensorLeftComp X' (assoc ((X ⊗ Y') ⊗ Y) Z' Z) ((assoc X Y' Y) ⊗ₘ (𝟙 (Z' ⊗ Z)))).inv ▷ (((𝟙 X') ⊗ₘ (assoc X (Y' ⊗ Y) (Z' ⊗ Z))))) ⊗≫
      𝟙 _ :
      ((𝟙 X') ⊗ₘ (assoc X Y' ((Y ⊗ Z') ⊗ Z))) ≫ ((𝟙 X') ⊗ₘ ((𝟙 X) ⊗ₘ ((𝟙 Y') ⊗ₘ (assoc Y Z' Z)))) ≫ ((𝟙 X') ⊗ₘ ((𝟙 X) ⊗ₘ (assocInv Y' Y (Z' ⊗ Z)))) ⟶
        ((𝟙 X') ⊗ₘ ((assocInv (X ⊗ Y') (Y ⊗ Z') Z) ≫ ((assocInv (X ⊗ Y') Y Z') ⊗ₘ (𝟙 Z)))) ≫ ((𝟙 X') ⊗ₘ (assoc ((X ⊗ Y') ⊗ Y) Z' Z)) ≫ ((𝟙 X') ⊗ₘ ((assoc X Y' Y) ⊗ₘ (𝟙 (Z' ⊗ Z)))) ≫ ((𝟙 X') ⊗ₘ (assoc X (Y' ⊗ Y) (Z' ⊗ Z)))) =
      (𝟙 _ ⊗≫
      (tensorLeftComp X' (assoc X Y' ((Y ⊗ Z') ⊗ Z)) ((𝟙 X) ⊗ₘ ((𝟙 Y') ⊗ₘ (assoc Y Z' Z)))).hom ▷ (((𝟙 X') ⊗ₘ ((𝟙 X) ⊗ₘ (assocInv Y' Y (Z' ⊗ Z))))) ⊗≫
      (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (k16Gen X Y' (assoc Y Z' Z)).hom : 𝟙 X' ×ₘ ((assoc X Y' ((Y ⊗ Z') ⊗ Z)) ≫ ((𝟙 X) ⊗ₘ ((𝟙 Y') ⊗ₘ (assoc Y Z' Z)))) ⟶ 𝟙 X' ×ₘ (((𝟙 (X ⊗ Y')) ⊗ₘ (assoc Y Z' Z)) ≫ (assoc X Y' (Y ⊗ (Z' ⊗ Z))))) ▷ (((𝟙 X') ⊗ₘ ((𝟙 X) ⊗ₘ (assocInv Y' Y (Z' ⊗ Z))))) ⊗≫
      (tensorLeftComp X' ((𝟙 (X ⊗ Y')) ⊗ₘ (assoc Y Z' Z)) (assoc X Y' (Y ⊗ (Z' ⊗ Z)))).inv ▷ (((𝟙 X') ⊗ₘ ((𝟙 X) ⊗ₘ (assocInv Y' Y (Z' ⊗ Z))))) ⊗≫
      (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (pentagonInvPair (X ⊗ Y') Y Z' Z).hom : 𝟙 X' ×ₘ ((𝟙 (X ⊗ Y')) ⊗ₘ (assoc Y Z' Z)) ⟶ 𝟙 X' ×ₘ ((assocInv (X ⊗ Y') (Y ⊗ Z') Z) ≫ ((assocInv (X ⊗ Y') Y Z') ⊗ₘ (𝟙 Z)) ≫ (assoc ((X ⊗ Y') ⊗ Y) Z' Z) ≫ (assoc (X ⊗ Y') Y (Z' ⊗ Z)))) ▷ (((𝟙 X') ⊗ₘ (assoc X Y' (Y ⊗ (Z' ⊗ Z)))) ≫ ((𝟙 X') ⊗ₘ ((𝟙 X) ⊗ₘ (assocInv Y' Y (Z' ⊗ Z))))) ⊗≫
      (tensorLeftComp X' (assocInv (X ⊗ Y') (Y ⊗ Z') Z) (((assocInv (X ⊗ Y') Y Z') ⊗ₘ (𝟙 Z)) ≫ (assoc ((X ⊗ Y') ⊗ Y) Z' Z) ≫ (assoc (X ⊗ Y') Y (Z' ⊗ Z)))).inv ▷ (((𝟙 X') ⊗ₘ (assoc X Y' (Y ⊗ (Z' ⊗ Z)))) ≫ ((𝟙 X') ⊗ₘ ((𝟙 X) ⊗ₘ (assocInv Y' Y (Z' ⊗ Z))))) ⊗≫
      (((𝟙 X') ⊗ₘ (assocInv (X ⊗ Y') (Y ⊗ Z') Z))) ◁ ((tensorLeftComp X' ((assocInv (X ⊗ Y') Y Z') ⊗ₘ (𝟙 Z)) ((assoc ((X ⊗ Y') ⊗ Y) Z' Z) ≫ (assoc (X ⊗ Y') Y (Z' ⊗ Z)))).inv ▷ (((𝟙 X') ⊗ₘ (assoc X Y' (Y ⊗ (Z' ⊗ Z)))) ≫ ((𝟙 X') ⊗ₘ ((𝟙 X) ⊗ₘ (assocInv Y' Y (Z' ⊗ Z)))))) ⊗≫
      (((𝟙 X') ⊗ₘ (assocInv (X ⊗ Y') (Y ⊗ Z') Z)) ≫ ((𝟙 X') ⊗ₘ ((assocInv (X ⊗ Y') Y Z') ⊗ₘ (𝟙 Z)))) ◁ ((tensorLeftComp X' (assoc ((X ⊗ Y') ⊗ Y) Z' Z) (assoc (X ⊗ Y') Y (Z' ⊗ Z))).inv ▷ (((𝟙 X') ⊗ₘ (assoc X Y' (Y ⊗ (Z' ⊗ Z)))) ≫ ((𝟙 X') ⊗ₘ ((𝟙 X) ⊗ₘ (assocInv Y' Y (Z' ⊗ Z)))))) ⊗≫
      (tensorLeftComp X' (assocInv (X ⊗ Y') (Y ⊗ Z') Z) ((assocInv (X ⊗ Y') Y Z') ⊗ₘ (𝟙 Z))).hom ▷ (((𝟙 X') ⊗ₘ (assoc ((X ⊗ Y') ⊗ Y) Z' Z)) ≫ ((𝟙 X') ⊗ₘ (assoc (X ⊗ Y') Y (Z' ⊗ Z))) ≫ ((𝟙 X') ⊗ₘ (assoc X Y' (Y ⊗ (Z' ⊗ Z)))) ≫ ((𝟙 X') ⊗ₘ ((𝟙 X) ⊗ₘ (assocInv Y' Y (Z' ⊗ Z))))) ⊗≫
      (((𝟙 X') ⊗ₘ ((assocInv (X ⊗ Y') (Y ⊗ Z') Z) ≫ ((assocInv (X ⊗ Y') Y Z') ⊗ₘ (𝟙 Z)))) ≫ ((𝟙 X') ⊗ₘ (assoc ((X ⊗ Y') ⊗ Y) Z' Z))) ◁ ((tensorLeftIso₃₂ X' (pentagonator X Y' Y (Z' ⊗ Z))).inv ▷ (((𝟙 X') ⊗ₘ ((𝟙 X) ⊗ₘ (assocInv Y' Y (Z' ⊗ Z)))))) ⊗≫
      (((𝟙 X') ⊗ₘ ((assocInv (X ⊗ Y') (Y ⊗ Z') Z) ≫ ((assocInv (X ⊗ Y') Y Z') ⊗ₘ (𝟙 Z)))) ≫ ((𝟙 X') ⊗ₘ (assoc ((X ⊗ Y') ⊗ Y) Z' Z)) ≫ ((𝟙 X') ⊗ₘ ((assoc X Y' Y) ⊗ₘ (𝟙 (Z' ⊗ Z)))) ≫ ((𝟙 X') ⊗ₘ (assoc X (Y' ⊗ Y) (Z' ⊗ Z)))) ◁ (whiskerLeftEquivUnit X' (whiskerLeftEquivUnit X (assocUnit Y' Y (Z' ⊗ Z)))).inv ⊗≫
      𝟙 _ :
      ((𝟙 X') ⊗ₘ (assoc X Y' ((Y ⊗ Z') ⊗ Z))) ≫ ((𝟙 X') ⊗ₘ ((𝟙 X) ⊗ₘ ((𝟙 Y') ⊗ₘ (assoc Y Z' Z)))) ≫ ((𝟙 X') ⊗ₘ ((𝟙 X) ⊗ₘ (assocInv Y' Y (Z' ⊗ Z)))) ⟶
        ((𝟙 X') ⊗ₘ ((assocInv (X ⊗ Y') (Y ⊗ Z') Z) ≫ ((assocInv (X ⊗ Y') Y Z') ⊗ₘ (𝟙 Z)))) ≫ ((𝟙 X') ⊗ₘ (assoc ((X ⊗ Y') ⊗ Y) Z' Z)) ≫ ((𝟙 X') ⊗ₘ ((assoc X Y' Y) ⊗ₘ (𝟙 (Z' ⊗ Z)))) ≫ ((𝟙 X') ⊗ₘ (assoc X (Y' ⊗ Y) (Z' ⊗ Z)))) := by
  unfold fiveStrandInvTensorLeft
  simp only [bicategoricalComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.right_iso,
    Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, Iso.symm_hom,
    Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_id, id_whiskerRight]
  rw [whiskerLeftEquivUnit_inv_eq_RB X' (whiskerLeftEquivUnit X (assocUnit Y' Y (Z' ⊗ Z)))]
  simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, ← comp_whiskerRight_assoc, ← comp_whiskerRight,
    Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Iso.inv_hom_id, whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  -- E1: the merge of `a_{X,Y',K} ≫ (X ⊗ a•)` past the pIP slot
  rw [reassoc_of% (show (𝟙 X' ⊗ₘ (𝟙 (X ⊗ Y') ⊗ₘ assoc Y Z' Z)) ◁ (tensorLeftComp X' (assoc X Y' (Y ⊗ Z' ⊗ Z)) (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))).hom ≫
      (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (pentagonInvPair (X ⊗ Y') Y Z' Z).hom) ▷ (𝟙 X' ⊗ₘ (assoc X Y' (Y ⊗ Z' ⊗ Z) ≫ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)))) =
      (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (pentagonInvPair (X ⊗ Y') Y Z' Z).hom) ▷ ((𝟙 X' ⊗ₘ assoc X Y' (Y ⊗ Z' ⊗ Z)) ≫ (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)))) ≫
      (𝟙 X' ⊗ₘ (assocInv (X ⊗ Y') (Y ⊗ Z') Z ≫ (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z) ≫ assoc ((X ⊗ Y') ⊗ Y) Z' Z ≫ assoc (X ⊗ Y') Y (Z' ⊗ Z))) ◁ (tensorLeftComp X' (assoc X Y' (Y ⊗ Z' ⊗ Z)) (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))).hom
      from whisker_exchange _ _)]
  rw [reassoc_of% (fiveStrand_inv_letters_M2 X X' Y Y' Z Z')]
  rw [reassoc_of% (fiveStrand_inv_letters_M3 X X' Y Y' Z Z')]
  rw [reassoc_of% (fiveStrand_inv_letters_M4 X X' Y Y' Z Z')]
  rw [reassoc_of% (fiveStrand_inv_letters_M4b X X' Y Y' Z Z')]
  rw [reassoc_of% (fiveStrand_inv_letters_M5 X X' Y Y' Z Z')]
  rw [fiveStrand_inv_letters_M6 X X' Y Y' Z Z']
  bicategory

end Cattrace.BraidedMonoidalBicategory
