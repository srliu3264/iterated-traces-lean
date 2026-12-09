import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotCellsComp2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotCellsComp3

/-!
# The generalised evaluation cell `evalGen u g` and its naturality in both arguments

For the evaluation link (`EVAL_LINK_PLAN.md` §5e). The lower opening's cells k16–k20 evaluate a pair `(X', X)` with an evaluator
`u : X' ⊗ X ⟶ T` against a block `g : A ⟶ I` in the slot `U_{X'} ⊗ (U_X ⊗ g)`:
`evalGen u g : a_{X',X,A} ⊙ (U_{X'} ⊗ (U_X ⊗ g)) ⊙ (U_{X'} ⊗ r_X) ⊙ u ⟶ (u ⊗ g) ⊙ r_T`
(the naturality of `a` at `(U_{X'}, U_X, g)` with `U_{X'} ⊗ U_X` normalised, Stay's `ρ_{X',X}` read backwards, the naturality of `R` at `u`,
`unitBlockMerge u g`). For `u = E'_R` (`T = I`) this is `evalSlot dR g` without the final `υ_I⁻¹` (`EvalLinkEvalSlot`); for `u = blockClose dP R`
it is the middle of `closeInterchange`. It is natural in the slot's 2-cell (`evalGen_natural_slot`), natural in the evaluator's 2-cell
(`evalGen_natural_evaluator`: `runitNat_natural`, `unitBlockMerge_natural_left`) and S2 at a composite slot (`evalGen_comp_slot`). S2 in the
evaluator for `(U_{X'} ⊗ v) ⊙ u` is `evalGen_comp_evaluator` (G2 hand et, module EvalGenComp). Binder `MonoidalBicategoryWeak`.
G2 hand rightB, 2026-11-14.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The evaluation of the pair `(X', X)` with evaluator `u` against the block `g` in the slot. -/
def evalGen {X' X T A : B} (u : X' ⊗ X ⟶ T) (g : A ⟶ unitObj B) :
    assoc X' X A ≫ (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g)) ≫ (𝟙 X' ⊗ₘ runit X) ≫ u ⟶ (u ⊗ₘ g) ≫ runit T :=
  𝟙 _ ⊗≫ (k16Gen X' X g).hom ▷ ((𝟙 X' ⊗ₘ runit X) ≫ u) ⊗≫
    (𝟙 (X' ⊗ X) ⊗ₘ g) ◁ ((rightTwoUnitor X' X).inv ▷ u) ⊗≫
    (𝟙 (X' ⊗ X) ⊗ₘ g) ◁ (runitNat u).inv ⊗≫
    (unitBlockMerge u g).hom ▷ runit T ⊗≫ 𝟙 _

/-- `evalGen` is natural in the slot's 2-cell. -/
theorem evalGen_natural_slot {X' X T A : B} (u : X' ⊗ X ⟶ T) {g g' : A ⟶ unitObj B} (ψ : g ⟶ g') :
    assoc X' X A ◁ ((tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ ψ)) ▷ ((𝟙 X' ⊗ₘ runit X) ≫ u)) ≫
        evalGen u g' =
      evalGen u g ≫ (tensorFun B).map₂ (𝟙 u ×ₘ ψ) ▷ runit T := by
  have e1 := k16Gen_natural X' X ψ
  have e2 : (𝟙 (X' ⊗ X) ⊗ₘ g) ◁ ((rightTwoUnitor X' X).inv ▷ u ≫ (runitNat u).inv) ≫
      (tensorFun B).map₂ (𝟙 (𝟙 (X' ⊗ X)) ×ₘ ψ) ▷ ((u ⊗ₘ 𝟙 (unitObj B)) ≫ runit T) =
      (tensorFun B).map₂ (𝟙 (𝟙 (X' ⊗ X)) ×ₘ ψ) ▷ ((assoc X' X (unitObj B) ≫ (𝟙 X' ⊗ₘ runit X)) ≫ u) ≫
        (𝟙 (X' ⊗ X) ⊗ₘ g') ◁ ((rightTwoUnitor X' X).inv ▷ u ≫ (runitNat u).inv) :=
    whisker_exchange _ _
  have e3 := unitBlockMerge_natural_right u ψ
  simp only [evalGen]
  calc _ = 𝟙 _ ⊗≫
          ((assoc X' X A ◁ (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ ψ)) ≫
            (k16Gen X' X g').hom) ▷ ((𝟙 X' ⊗ₘ runit X) ≫ u)) ⊗≫
          (𝟙 (X' ⊗ X) ⊗ₘ g') ◁ ((rightTwoUnitor X' X).inv ▷ u ≫ (runitNat u).inv) ⊗≫
          (unitBlockMerge u g').hom ▷ runit T ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (k16Gen X' X g).hom ▷ ((𝟙 X' ⊗ₘ runit X) ≫ u) ⊗≫
          ((tensorFun B).map₂ (𝟙 (𝟙 (X' ⊗ X)) ×ₘ ψ) ▷ ((assoc X' X (unitObj B) ≫ (𝟙 X' ⊗ₘ runit X)) ≫ u) ≫
            (𝟙 (X' ⊗ X) ⊗ₘ g') ◁ ((rightTwoUnitor X' X).inv ▷ u ≫ (runitNat u).inv)) ⊗≫
          (unitBlockMerge u g').hom ▷ runit T ⊗≫ 𝟙 _ := by
        rw [e1]; bicategory
    _ = 𝟙 _ ⊗≫ (k16Gen X' X g).hom ▷ ((𝟙 X' ⊗ₘ runit X) ≫ u) ⊗≫
          (𝟙 (X' ⊗ X) ⊗ₘ g) ◁ ((rightTwoUnitor X' X).inv ▷ u ≫ (runitNat u).inv) ⊗≫
          ((tensorFun B).map₂ (𝟙 (𝟙 (X' ⊗ X)) ×ₘ ψ) ▷ (u ⊗ₘ 𝟙 (unitObj B)) ≫ (unitBlockMerge u g').hom) ▷ runit T ⊗≫ 𝟙 _ := by
        rw [← e2]; bicategory
    _ = _ := by rw [e3]; bicategory

/-- `evalGen` is natural in the evaluator's 2-cell. -/
theorem evalGen_natural_evaluator {X' X T A : B} {u u' : X' ⊗ X ⟶ T} (φ : u ⟶ u') (g : A ⟶ unitObj B) :
    assoc X' X A ◁ ((𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g)) ◁ ((𝟙 X' ⊗ₘ runit X) ◁ φ)) ≫ evalGen u' g =
      evalGen u g ≫ (tensorFun B).map₂ (φ ×ₘ 𝟙 g) ▷ runit T := by
  have e1 : (assoc X' X A ≫ (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g))) ◁ ((𝟙 X' ⊗ₘ runit X) ◁ φ) ≫ (k16Gen X' X g).hom ▷ ((𝟙 X' ⊗ₘ runit X) ≫ u') =
      (k16Gen X' X g).hom ▷ ((𝟙 X' ⊗ₘ runit X) ≫ u) ≫ ((𝟙 (X' ⊗ X) ⊗ₘ g) ≫ assoc X' X (unitObj B)) ◁ ((𝟙 X' ⊗ₘ runit X) ◁ φ) :=
    whisker_exchange _ _
  have e2 : (assoc X' X (unitObj B) ≫ (𝟙 X' ⊗ₘ runit X)) ◁ φ ≫ (rightTwoUnitor X' X).inv ▷ u' =
      (rightTwoUnitor X' X).inv ▷ u ≫ runit (X' ⊗ X) ◁ φ :=
    whisker_exchange _ _
  have e3 : runit (X' ⊗ X) ◁ φ ≫ (runitNat u').inv =
      (runitNat u).inv ≫ (tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 (unitObj B))) ▷ runit T := by
    rw [Iso.comp_inv_eq, Category.assoc, runitNat_natural, Iso.inv_hom_id_assoc]
  have e4 := unitBlockMerge_natural_left φ g
  simp only [evalGen]
  calc _ = 𝟙 _ ⊗≫
          ((assoc X' X A ≫ (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g))) ◁ ((𝟙 X' ⊗ₘ runit X) ◁ φ) ≫ (k16Gen X' X g).hom ▷ ((𝟙 X' ⊗ₘ runit X) ≫ u')) ⊗≫
          (𝟙 (X' ⊗ X) ⊗ₘ g) ◁ ((rightTwoUnitor X' X).inv ▷ u') ⊗≫ (𝟙 (X' ⊗ X) ⊗ₘ g) ◁ (runitNat u').inv ⊗≫
          (unitBlockMerge u' g).hom ▷ runit T ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (k16Gen X' X g).hom ▷ ((𝟙 X' ⊗ₘ runit X) ≫ u) ⊗≫
          (𝟙 (X' ⊗ X) ⊗ₘ g) ◁ ((assoc X' X (unitObj B) ≫ (𝟙 X' ⊗ₘ runit X)) ◁ φ ≫ (rightTwoUnitor X' X).inv ▷ u') ⊗≫
          (𝟙 (X' ⊗ X) ⊗ₘ g) ◁ (runitNat u').inv ⊗≫ (unitBlockMerge u' g).hom ▷ runit T ⊗≫ 𝟙 _ := by
        rw [e1]; bicategory
    _ = 𝟙 _ ⊗≫ (k16Gen X' X g).hom ▷ ((𝟙 X' ⊗ₘ runit X) ≫ u) ⊗≫
          (𝟙 (X' ⊗ X) ⊗ₘ g) ◁ ((rightTwoUnitor X' X).inv ▷ u) ⊗≫
          (𝟙 (X' ⊗ X) ⊗ₘ g) ◁ (runit (X' ⊗ X) ◁ φ ≫ (runitNat u').inv) ⊗≫ (unitBlockMerge u' g).hom ▷ runit T ⊗≫ 𝟙 _ := by
        rw [e2]; bicategory
    _ = 𝟙 _ ⊗≫ (k16Gen X' X g).hom ▷ ((𝟙 X' ⊗ₘ runit X) ≫ u) ⊗≫
          (𝟙 (X' ⊗ X) ⊗ₘ g) ◁ ((rightTwoUnitor X' X).inv ▷ u) ⊗≫ (𝟙 (X' ⊗ X) ⊗ₘ g) ◁ (runitNat u).inv ⊗≫
          ((𝟙 (X' ⊗ X) ⊗ₘ g) ◁ (tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 (unitObj B))) ≫ (unitBlockMerge u' g).hom) ▷ runit T ⊗≫ 𝟙 _ := by
        rw [e3]; bicategory
    _ = _ := by rw [e4]; bicategory

/-- S2 for `evalGen` at a composite slot `g₁ ⊙ g₂` (the generic form of `evalSlot_comp`). -/
theorem evalGen_comp_slot {X' X T A A' : B} (u : X' ⊗ X ⟶ T) (g₁ : A ⟶ A') (g₂ : A' ⟶ unitObj B) :
    evalGen u (g₁ ≫ g₂) =
      assoc X' X A ◁ (((tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (tensorLeftComp X g₁ g₂).inv) ≫
          (tensorLeftComp X' (𝟙 X ⊗ₘ g₁) (𝟙 X ⊗ₘ g₂)).inv) ▷ ((𝟙 X' ⊗ₘ runit X) ≫ u)) ⊗≫
        (k16Gen X' X g₁).hom ▷ ((𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g₂)) ≫ (𝟙 X' ⊗ₘ runit X) ≫ u) ⊗≫
        (𝟙 (X' ⊗ X) ⊗ₘ g₁) ◁ evalGen u g₂ ⊗≫
        (tensorIdCompLeft u g₁ g₂).hom ▷ runit T ⊗≫ 𝟙 _ := by
  have e1 : ((𝟙 (X' ⊗ X) ⊗ₘ g₁) ≫ (𝟙 (X' ⊗ X) ⊗ₘ g₂)) ◁ ((rightTwoUnitor X' X).inv ▷ u ≫ (runitNat u).inv) ≫
      (tensorLeftComp (X' ⊗ X) g₁ g₂).hom ▷ ((u ⊗ₘ 𝟙 (unitObj B)) ≫ runit T) =
      (tensorLeftComp (X' ⊗ X) g₁ g₂).hom ▷ ((assoc X' X (unitObj B) ≫ (𝟙 X' ⊗ₘ runit X)) ≫ u) ≫
        (𝟙 (X' ⊗ X) ⊗ₘ (g₁ ≫ g₂)) ◁ ((rightTwoUnitor X' X).inv ▷ u ≫ (runitNat u).inv) :=
    whisker_exchange _ _
  simp only [evalGen]
  rw [k16Gen_comp, unitBlockMerge_comp_right]
  calc _ = assoc X' X A ◁ (((tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (tensorLeftComp X g₁ g₂).inv) ≫
            (tensorLeftComp X' (𝟙 X ⊗ₘ g₁) (𝟙 X ⊗ₘ g₂)).inv) ▷ ((𝟙 X' ⊗ₘ runit X) ≫ u)) ⊗≫
          (k16Gen X' X g₁).hom ▷ ((𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g₂)) ≫ (𝟙 X' ⊗ₘ runit X) ≫ u) ⊗≫
          (𝟙 (X' ⊗ X) ⊗ₘ g₁) ◁ ((k16Gen X' X g₂).hom ▷ ((𝟙 X' ⊗ₘ runit X) ≫ u)) ⊗≫
          ((tensorLeftComp (X' ⊗ X) g₁ g₂).hom ▷ ((assoc X' X (unitObj B) ≫ (𝟙 X' ⊗ₘ runit X)) ≫ u) ≫
            (𝟙 (X' ⊗ X) ⊗ₘ (g₁ ≫ g₂)) ◁ ((rightTwoUnitor X' X).inv ▷ u ≫ (runitNat u).inv)) ⊗≫
          (tensorLeftComp (X' ⊗ X) g₁ g₂).inv ▷ ((u ⊗ₘ 𝟙 (unitObj B)) ≫ runit T) ⊗≫
          (𝟙 (X' ⊗ X) ⊗ₘ g₁) ◁ ((unitBlockMerge u g₂).hom ▷ runit T) ⊗≫
          (tensorIdCompLeft u g₁ g₂).hom ▷ runit T ⊗≫ 𝟙 _ := by
        bicategory
    _ = assoc X' X A ◁ (((tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (tensorLeftComp X g₁ g₂).inv) ≫
            (tensorLeftComp X' (𝟙 X ⊗ₘ g₁) (𝟙 X ⊗ₘ g₂)).inv) ▷ ((𝟙 X' ⊗ₘ runit X) ≫ u)) ⊗≫
          (k16Gen X' X g₁).hom ▷ ((𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g₂)) ≫ (𝟙 X' ⊗ₘ runit X) ≫ u) ⊗≫
          (𝟙 (X' ⊗ X) ⊗ₘ g₁) ◁ ((k16Gen X' X g₂).hom ▷ ((𝟙 X' ⊗ₘ runit X) ≫ u)) ⊗≫
          ((𝟙 (X' ⊗ X) ⊗ₘ g₁) ≫ (𝟙 (X' ⊗ X) ⊗ₘ g₂)) ◁ ((rightTwoUnitor X' X).inv ▷ u ≫ (runitNat u).inv) ⊗≫
          ((tensorLeftComp (X' ⊗ X) g₁ g₂).hom ≫ (tensorLeftComp (X' ⊗ X) g₁ g₂).inv) ▷ ((u ⊗ₘ 𝟙 (unitObj B)) ≫ runit T) ⊗≫
          (𝟙 (X' ⊗ X) ⊗ₘ g₁) ◁ ((unitBlockMerge u g₂).hom ▷ runit T) ⊗≫
          (tensorIdCompLeft u g₁ g₂).hom ▷ runit T ⊗≫ 𝟙 _ := by
        rw [← e1]; bicategory
    _ = _ := by rw [Iso.hom_inv_id, id_whiskerRight]; bicategory

end Cattrace.MonoidalBicategory
