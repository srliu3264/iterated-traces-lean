import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotCellsComp2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotCellsComp3
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitNatComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocSlotComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocInvSlotCompFirst
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCellsComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCellsNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorIdLeftComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockUnitMergeComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockUnitMergeCompLeft

/-!
# The generalised evaluation cell `evalGenMirror u g` and its naturality in both arguments

For the evaluation link (`EVAL_LINK_PLAN.md` §5e). The lower opening's cells k16–k20 evaluate a pair `(X', X)` with an evaluator
`u : X' ⊗ X ⟶ T` against a block `g : A ⟶ I` in the slot `U_{X'} ⊗ (U_X ⊗ g)`:
`evalGenMirror u g : a_{X',X,A} ⊙ (U_{X'} ⊗ (U_X ⊗ g)) ⊙ (U_{X'} ⊗ r_X) ⊙ u ⟶ (u ⊗ g) ⊙ r_T`
(the naturality of `a` at `(U_{X'}, U_X, g)` with `U_{X'} ⊗ U_X` normalised, Stay's `ρ_{X',X}` read backwards, the naturality of `R` at `u`,
`blockUnitMerge u g`). For `u = E'_R` (`T = I`) this is `evalSlot dR g` without the final `υ_I⁻¹` (`EvalLinkEvalSlot`); for `u = blockCloseMirror dP R`
it is the middle of `closeInterchangeMirror`. It is natural in the slot's 2-cell (`evalGen_natural_slot_mirror`), natural in the evaluator's 2-cell
(`evalGen_natural_evaluator_mirror`: `lunitNat_natural`, `blockUnitMerge_natural_right`) and S2 at a composite slot (`evalGen_comp_slot_mirror`). S2 in the
evaluator for `(U_{X'} ⊗ v) ⊙ u` is `evalGen_comp_evaluator` (G2 hand et, module EvalGenComp). Binder `MonoidalBicategoryWeak`.
G2 hand rightB, 2026-11-14.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory


section HelpersWeak

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The inverse form of `runitNat_comp_hom`: `R⁻¹_{(f ⊙ g)}` as the pasting of `R⁻¹_{(f)}`, `R⁻¹_{(g)}` with the tensorator
`tensorLeftComp f g I` merging the box behind. -/
theorem runitNat_comp_inv_mirror {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (lunitNat (f ≫ g)).inv =
      (α_ _ _ _).inv ≫ (lunitNat f).inv ▷ g ≫ (α_ _ _ _).hom ≫ (𝟙 (unitObj B) ⊗ₘ f) ◁ (lunitNat g).inv ≫
        (α_ _ _ _).inv ≫ (tensorLeftComp (unitObj B) f g).hom ▷ lunit Z := by
  rw [← cancel_epi (lunitNat (f ≫ g)).hom, Iso.hom_inv_id, lunitNat_comp_hom]
  simp

end HelpersWeak

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The evaluation of the pair `(X', X)` with evaluator `u` against the block `g` in the slot. -/
def evalGenMirror {X' X T A : B} (u : X ⊗ X' ⟶ T) (g : A ⟶ unitObj B) :
    assocInv A X X' ≫ ((g ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ (lunit X ⊗ₘ 𝟙 X') ≫ u ⟶ (g ⊗ₘ u) ≫ lunit T :=
  𝟙 _ ⊗≫ (k6Gen g X X').hom ▷ ((lunit X ⊗ₘ 𝟙 X') ≫ u) ⊗≫
    (g ⊗ₘ 𝟙 (X ⊗ X')) ◁ ((leftTwoUnitorAssocInv X X').hom ▷ u) ⊗≫
    (g ⊗ₘ 𝟙 (X ⊗ X')) ◁ (lunitNat u).inv ⊗≫
    (blockUnitMerge g u).hom ▷ lunit T ⊗≫ 𝟙 _

/-- `evalGenMirror` is natural in the slot's 2-cell. -/
theorem evalGen_natural_slot_mirror {X' X T A : B} (u : X ⊗ X' ⟶ T) {g g' : A ⟶ unitObj B} (ψ : g ⟶ g') :
    assocInv A X X' ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (ψ ×ₘ 𝟙 (𝟙 X)) ×ₘ 𝟙 (𝟙 X')) ▷ ((lunit X ⊗ₘ 𝟙 X') ≫ u)) ≫
        evalGenMirror u g' =
      evalGenMirror u g ≫ (tensorFun B).map₂ (ψ ×ₘ 𝟙 u) ▷ lunit T := by
  have e1 := k6Gen_natural X' X ψ
  have e2 : (g ⊗ₘ 𝟙 (X ⊗ X')) ◁ ((leftTwoUnitorAssocInv X X').hom ▷ u ≫ (lunitNat u).inv) ≫
      (tensorFun B).map₂ (ψ ×ₘ 𝟙 (𝟙 (X ⊗ X'))) ▷ ((𝟙 (unitObj B) ⊗ₘ u) ≫ lunit T) =
      (tensorFun B).map₂ (ψ ×ₘ 𝟙 (𝟙 (X ⊗ X'))) ▷ ((assocInv (unitObj B) X X' ≫ (lunit X ⊗ₘ 𝟙 X')) ≫ u) ≫
        (g' ⊗ₘ 𝟙 (X ⊗ X')) ◁ ((leftTwoUnitorAssocInv X X').hom ▷ u ≫ (lunitNat u).inv) :=
    whisker_exchange _ _
  have e3 := blockUnitMerge_natural_left ψ u
  simp only [evalGenMirror]
  calc _ = 𝟙 _ ⊗≫
          ((assocInv A X X' ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (ψ ×ₘ 𝟙 (𝟙 X)) ×ₘ 𝟙 (𝟙 X')) ≫
            (k6Gen g' X X').hom) ▷ ((lunit X ⊗ₘ 𝟙 X') ≫ u)) ⊗≫
          (g' ⊗ₘ 𝟙 (X ⊗ X')) ◁ ((leftTwoUnitorAssocInv X X').hom ▷ u ≫ (lunitNat u).inv) ⊗≫
          (blockUnitMerge g' u).hom ▷ lunit T ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (k6Gen g X X').hom ▷ ((lunit X ⊗ₘ 𝟙 X') ≫ u) ⊗≫
          ((tensorFun B).map₂ (ψ ×ₘ 𝟙 (𝟙 (X ⊗ X'))) ▷ ((assocInv (unitObj B) X X' ≫ (lunit X ⊗ₘ 𝟙 X')) ≫ u) ≫
            (g' ⊗ₘ 𝟙 (X ⊗ X')) ◁ ((leftTwoUnitorAssocInv X X').hom ▷ u ≫ (lunitNat u).inv)) ⊗≫
          (blockUnitMerge g' u).hom ▷ lunit T ⊗≫ 𝟙 _ := by
        rw [e1]; bicategory
    _ = 𝟙 _ ⊗≫ (k6Gen g X X').hom ▷ ((lunit X ⊗ₘ 𝟙 X') ≫ u) ⊗≫
          (g ⊗ₘ 𝟙 (X ⊗ X')) ◁ ((leftTwoUnitorAssocInv X X').hom ▷ u ≫ (lunitNat u).inv) ⊗≫
          ((tensorFun B).map₂ (ψ ×ₘ 𝟙 (𝟙 (X ⊗ X'))) ▷ (𝟙 (unitObj B) ⊗ₘ u) ≫ (blockUnitMerge g' u).hom) ▷ lunit T ⊗≫ 𝟙 _ := by
        rw [← e2]; bicategory
    _ = _ := by rw [e3]; bicategory

/-- `evalGenMirror` is natural in the evaluator's 2-cell. -/
theorem evalGen_natural_evaluator_mirror {X' X T A : B} {u u' : X ⊗ X' ⟶ T} (φ : u ⟶ u') (g : A ⟶ unitObj B) :
    assocInv A X X' ◁ (((g ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ◁ ((lunit X ⊗ₘ 𝟙 X') ◁ φ)) ≫ evalGenMirror u' g =
      evalGenMirror u g ≫ (tensorFun B).map₂ (𝟙 g ×ₘ φ) ▷ lunit T := by
  have e1 : (assocInv A X X' ≫ ((g ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X')) ◁ ((lunit X ⊗ₘ 𝟙 X') ◁ φ) ≫ (k6Gen g X X').hom ▷ ((lunit X ⊗ₘ 𝟙 X') ≫ u') =
      (k6Gen g X X').hom ▷ ((lunit X ⊗ₘ 𝟙 X') ≫ u) ≫ ((g ⊗ₘ 𝟙 (X ⊗ X')) ≫ assocInv (unitObj B) X X') ◁ ((lunit X ⊗ₘ 𝟙 X') ◁ φ) :=
    whisker_exchange _ _
  have e2 : (assocInv (unitObj B) X X' ≫ (lunit X ⊗ₘ 𝟙 X')) ◁ φ ≫ (leftTwoUnitorAssocInv X X').hom ▷ u' =
      (leftTwoUnitorAssocInv X X').hom ▷ u ≫ lunit (X ⊗ X') ◁ φ :=
    whisker_exchange _ _
  have e3 : lunit (X ⊗ X') ◁ φ ≫ (lunitNat u').inv =
      (lunitNat u).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ φ) ▷ lunit T := by
    rw [Iso.comp_inv_eq, Category.assoc, DualPair.lunitNat_natural, Iso.inv_hom_id_assoc]
  have e4 := blockUnitMerge_natural_right g φ
  simp only [evalGenMirror]
  calc _ = 𝟙 _ ⊗≫
          ((assocInv A X X' ≫ ((g ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X')) ◁ ((lunit X ⊗ₘ 𝟙 X') ◁ φ) ≫ (k6Gen g X X').hom ▷ ((lunit X ⊗ₘ 𝟙 X') ≫ u')) ⊗≫
          (g ⊗ₘ 𝟙 (X ⊗ X')) ◁ ((leftTwoUnitorAssocInv X X').hom ▷ u') ⊗≫ (g ⊗ₘ 𝟙 (X ⊗ X')) ◁ (lunitNat u').inv ⊗≫
          (blockUnitMerge g u').hom ▷ lunit T ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (k6Gen g X X').hom ▷ ((lunit X ⊗ₘ 𝟙 X') ≫ u) ⊗≫
          (g ⊗ₘ 𝟙 (X ⊗ X')) ◁ ((assocInv (unitObj B) X X' ≫ (lunit X ⊗ₘ 𝟙 X')) ◁ φ ≫ (leftTwoUnitorAssocInv X X').hom ▷ u') ⊗≫
          (g ⊗ₘ 𝟙 (X ⊗ X')) ◁ (lunitNat u').inv ⊗≫ (blockUnitMerge g u').hom ▷ lunit T ⊗≫ 𝟙 _ := by
        rw [e1]; bicategory
    _ = 𝟙 _ ⊗≫ (k6Gen g X X').hom ▷ ((lunit X ⊗ₘ 𝟙 X') ≫ u) ⊗≫
          (g ⊗ₘ 𝟙 (X ⊗ X')) ◁ ((leftTwoUnitorAssocInv X X').hom ▷ u) ⊗≫
          (g ⊗ₘ 𝟙 (X ⊗ X')) ◁ (lunit (X ⊗ X') ◁ φ ≫ (lunitNat u').inv) ⊗≫ (blockUnitMerge g u').hom ▷ lunit T ⊗≫ 𝟙 _ := by
        rw [e2]; bicategory
    _ = 𝟙 _ ⊗≫ (k6Gen g X X').hom ▷ ((lunit X ⊗ₘ 𝟙 X') ≫ u) ⊗≫
          (g ⊗ₘ 𝟙 (X ⊗ X')) ◁ ((leftTwoUnitorAssocInv X X').hom ▷ u) ⊗≫ (g ⊗ₘ 𝟙 (X ⊗ X')) ◁ (lunitNat u).inv ⊗≫
          ((g ⊗ₘ 𝟙 (X ⊗ X')) ◁ (tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ φ) ≫ (blockUnitMerge g u').hom) ▷ lunit T ⊗≫ 𝟙 _ := by
        rw [e3]; bicategory
    _ = _ := by rw [e4]; bicategory

/-- S2 for `evalGenMirror` at a composite slot `g₁ ⊙ g₂` (the generic form of `evalSlot_comp`). -/
theorem evalGen_comp_slot_mirror {X' X T A A' : B} (u : X ⊗ X' ⟶ T) (g₁ : A ⟶ A') (g₂ : A' ⟶ unitObj B) :
    evalGenMirror u (g₁ ≫ g₂) =
      assocInv A X X' ◁ (((tensorFun B).map₂ ((tensorRightComp g₁ g₂ X).inv ×ₘ 𝟙 (𝟙 X')) ≫
          (tensorRightComp (g₁ ⊗ₘ 𝟙 X) (g₂ ⊗ₘ 𝟙 X) X').inv) ▷ ((lunit X ⊗ₘ 𝟙 X') ≫ u)) ⊗≫
        (k6Gen g₁ X X').hom ▷ (((g₂ ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ (lunit X ⊗ₘ 𝟙 X') ≫ u) ⊗≫
        (g₁ ⊗ₘ 𝟙 (X ⊗ X')) ◁ evalGenMirror u g₂ ⊗≫
        (tensorIdCompRight u g₁ g₂).hom ▷ lunit T ⊗≫ 𝟙 _ := by
  have e1 : ((g₁ ⊗ₘ 𝟙 (X ⊗ X')) ≫ (g₂ ⊗ₘ 𝟙 (X ⊗ X'))) ◁ ((leftTwoUnitorAssocInv X X').hom ▷ u ≫ (lunitNat u).inv) ≫
      (tensorRightComp g₁ g₂ (X ⊗ X')).hom ▷ ((𝟙 (unitObj B) ⊗ₘ u) ≫ lunit T) =
      (tensorRightComp g₁ g₂ (X ⊗ X')).hom ▷ ((assocInv (unitObj B) X X' ≫ (lunit X ⊗ₘ 𝟙 X')) ≫ u) ≫
        ((g₁ ≫ g₂) ⊗ₘ 𝟙 (X ⊗ X')) ◁ ((leftTwoUnitorAssocInv X X').hom ▷ u ≫ (lunitNat u).inv) :=
    whisker_exchange _ _
  simp only [evalGenMirror]
  rw [k6Gen_comp, blockUnitMerge_comp_left_tensorIdCompRight]
  calc _ = assocInv A X X' ◁ (((tensorFun B).map₂ ((tensorRightComp g₁ g₂ X).inv ×ₘ 𝟙 (𝟙 X')) ≫
            (tensorRightComp (g₁ ⊗ₘ 𝟙 X) (g₂ ⊗ₘ 𝟙 X) X').inv) ▷ ((lunit X ⊗ₘ 𝟙 X') ≫ u)) ⊗≫
          (k6Gen g₁ X X').hom ▷ (((g₂ ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ (lunit X ⊗ₘ 𝟙 X') ≫ u) ⊗≫
          (g₁ ⊗ₘ 𝟙 (X ⊗ X')) ◁ ((k6Gen g₂ X X').hom ▷ ((lunit X ⊗ₘ 𝟙 X') ≫ u)) ⊗≫
          ((tensorRightComp g₁ g₂ (X ⊗ X')).hom ▷ ((assocInv (unitObj B) X X' ≫ (lunit X ⊗ₘ 𝟙 X')) ≫ u) ≫
            ((g₁ ≫ g₂) ⊗ₘ 𝟙 (X ⊗ X')) ◁ ((leftTwoUnitorAssocInv X X').hom ▷ u ≫ (lunitNat u).inv)) ⊗≫
          (tensorRightComp g₁ g₂ (X ⊗ X')).inv ▷ ((𝟙 (unitObj B) ⊗ₘ u) ≫ lunit T) ⊗≫
          (g₁ ⊗ₘ 𝟙 (X ⊗ X')) ◁ ((blockUnitMerge g₂ u).hom ▷ lunit T) ⊗≫
          (tensorIdCompRight u g₁ g₂).hom ▷ lunit T ⊗≫ 𝟙 _ := by
        bicategory
    _ = assocInv A X X' ◁ (((tensorFun B).map₂ ((tensorRightComp g₁ g₂ X).inv ×ₘ 𝟙 (𝟙 X')) ≫
            (tensorRightComp (g₁ ⊗ₘ 𝟙 X) (g₂ ⊗ₘ 𝟙 X) X').inv) ▷ ((lunit X ⊗ₘ 𝟙 X') ≫ u)) ⊗≫
          (k6Gen g₁ X X').hom ▷ (((g₂ ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ (lunit X ⊗ₘ 𝟙 X') ≫ u) ⊗≫
          (g₁ ⊗ₘ 𝟙 (X ⊗ X')) ◁ ((k6Gen g₂ X X').hom ▷ ((lunit X ⊗ₘ 𝟙 X') ≫ u)) ⊗≫
          ((g₁ ⊗ₘ 𝟙 (X ⊗ X')) ≫ (g₂ ⊗ₘ 𝟙 (X ⊗ X'))) ◁ ((leftTwoUnitorAssocInv X X').hom ▷ u ≫ (lunitNat u).inv) ⊗≫
          ((tensorRightComp g₁ g₂ (X ⊗ X')).hom ≫ (tensorRightComp g₁ g₂ (X ⊗ X')).inv) ▷ ((𝟙 (unitObj B) ⊗ₘ u) ≫ lunit T) ⊗≫
          (g₁ ⊗ₘ 𝟙 (X ⊗ X')) ◁ ((blockUnitMerge g₂ u).hom ▷ lunit T) ⊗≫
          (tensorIdCompRight u g₁ g₂).hom ▷ lunit T ⊗≫ 𝟙 _ := by
        rw [← e1]; bicategory
    _ = _ := by rw [Iso.hom_inv_id, id_whiskerRight]; bicategory

end Cattrace.MonoidalBicategory
