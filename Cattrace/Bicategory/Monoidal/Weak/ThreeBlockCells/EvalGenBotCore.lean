import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenShift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenTensorEvaluator
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotCellsComp3

/-!
# The bottom route's evaluation core, generic: three structural letters peeled off the evaluator, then (G4)

For the evaluation link (`EVAL_LINK_PLAN.md` §5e, step (f), bottom). After (d3) the bottom side reads, under `(U_{R'} ⊗ ρ) ⊙ shiftTailBot`,
`evalGen (ℓ₁ ⊙ ℓ₂ ⊙ ℓ₃ ⊙ (e₁ ⊗ e₂) ⊙ L_I) g`, `υ⁻¹`, B1's three splits `tensorIdCompRight⁻¹` and `compTensorRightId⁻¹`, the merge
`tensorRightComp₃ ℓ₁ ℓ₂ ℓ₃`, and `evalTail` (= `lunitUnitMerge`, `assocNat e₁ e₂ g`). Here, generically in the letters: the evaluator's three
letters are peeled by et's `evalGen_comp_evaluator_shift` (each leaving `shiftCell ℓ g ▷ _` and the merge `tensorIdCompRight`), the three
merges cancel B1's three splits across `υ⁻¹` (`tensorIdCompRight_upsilon_cancel`), `tensorRightComp₃` is exchanged past the evaluation, and
`evalGen ((e₁ ⊗ e₂) ⊙ L_I) g` with its tail is (G4) `evalGen_tensor_evaluator`: `e₁ ⊗ (the (V', V)-evaluation of g)`. The result
`evalGen_three_letters_core` is what `EvalLinkPostBotEval` reads at `ℓ₁ ℓ₂ ℓ₃ = L3P`, `e₁ e₂ g = E'_R E'_P E'_S`.
Binder `MonoidalBicategoryWeak`. G2 hand rightB, 2026-11-14.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The merge `tensorIdCompRight g ℓ u` of a peeled letter meets its split across `υ⁻¹` (which acts on the other factor): they cancel,
leaving `υ⁻¹` under `ℓ ⊗ U_A`. -/
theorem tensorIdCompRight_upsilon_cancel {X' X Y' Y A : B} (ℓ : X' ⊗ X ⟶ Y' ⊗ Y) (u : Y' ⊗ Y ⟶ unitObj B) (g : A ⟶ unitObj B) :
    (tensorIdCompRight g ℓ u).hom ▷ runit (unitObj B) ≫ ((ℓ ≫ u) ⊗ₘ g) ◁ unitorsAgreeIso.inv ≫
        (tensorIdCompRight g ℓ u).inv ▷ lunit (unitObj B) =
      (α_ (ℓ ⊗ₘ 𝟙 A) (u ⊗ₘ g) (runit (unitObj B))).hom ≫ (ℓ ⊗ₘ 𝟙 A) ◁ ((u ⊗ₘ g) ◁ unitorsAgreeIso.inv) ≫
        (α_ (ℓ ⊗ₘ 𝟙 A) (u ⊗ₘ g) (lunit (unitObj B))).inv := by
  have h := whisker_exchange (tensorIdCompRight g ℓ u).hom (unitorsAgreeIso (B := B)).inv
  rw [← Category.assoc, ← h, Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id,
    comp_whiskerLeft]

variable {X' X Y' Y Z' Z Q V' V A : B} (ℓ₁ : X' ⊗ X ⟶ Y' ⊗ Y) (ℓ₂ : Y' ⊗ Y ⟶ Z' ⊗ Z) (ℓ₃ : Z' ⊗ Z ⟶ Q ⊗ (V' ⊗ V))
  (e₁ : Q ⟶ unitObj B) (e₂ : V' ⊗ V ⟶ unitObj B) (g : A ⟶ unitObj B)

set_option maxHeartbeats 1600000 in
/-- **The bottom's evaluation core.** `evalGen` at the evaluator `ℓ₁ ⊙ ℓ₂ ⊙ ℓ₃ ⊙ (e₁ ⊗ e₂) ⊙ L_I`, then `υ⁻¹`, B1's three splits and
`compTensorRightId⁻¹`, the merge `tensorRightComp₃ ℓ₁ ℓ₂ ℓ₃`, `lunitUnitMerge` and `assocNat e₁ e₂ g` (the two cells of `evalTail`), equals:
the three carrying cells `shiftCell ℓᵢ g` of the letters, the merge `tensorRightComp₃` in front of the window, and under
`(ℓ₁ ⊙ ℓ₂ ⊙ ℓ₃) ⊗ U_A` the right-hand side of (G4): the window of `(V', V)` opened inside `U_Q ⊗ (−)`, `tensorIdCompLeft`, `e₁ ⊗ (evalGen e₂ g ; υ⁻¹)`,
`compTensorLeftId⁻¹`. -/
theorem evalGen_three_letters_core :
    (evalGen (ℓ₁ ≫ ℓ₂ ≫ ℓ₃ ≫ (e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)) g ⊗≫
      ((ℓ₁ ≫ ℓ₂ ≫ ℓ₃ ≫ (e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗ₘ g) ◁ unitorsAgreeIso.inv ⊗≫
      ((tensorIdCompRight g ℓ₁ (ℓ₂ ≫ ℓ₃ ≫ (e₁ ⊗ₘ e₂) ≫ lunit (unitObj B))).inv ≫
        (ℓ₁ ⊗ₘ 𝟙 A) ◁ ((tensorIdCompRight g ℓ₂ (ℓ₃ ≫ (e₁ ⊗ₘ e₂) ≫ lunit (unitObj B))).inv ≫
          (ℓ₂ ⊗ₘ 𝟙 A) ◁ ((tensorIdCompRight g ℓ₃ ((e₁ ⊗ₘ e₂) ≫ lunit (unitObj B))).inv ≫
            (ℓ₃ ⊗ₘ 𝟙 A) ◁ (compTensorRightId g (e₁ ⊗ₘ e₂) (lunit (unitObj B))).inv))) ▷ lunit (unitObj B) ⊗≫
      (tensorRightComp₃ ℓ₁ ℓ₂ ℓ₃ A).hom ▷ (((e₁ ⊗ₘ e₂) ⊗ₘ g) ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B)) ⊗≫
      ((ℓ₁ ≫ ℓ₂ ≫ ℓ₃) ⊗ₘ 𝟙 A) ◁ (((e₁ ⊗ₘ e₂) ⊗ₘ g) ◁ lunitUnitMerge.hom) ⊗≫
      ((ℓ₁ ≫ ℓ₂ ≫ ℓ₃) ⊗ₘ 𝟙 A) ◁ ((assocNat e₁ e₂ g).hom ▷ ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫ 𝟙 _ :
      assoc X' X A ≫ (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g)) ≫ (𝟙 X' ⊗ₘ runit X) ≫ ℓ₁ ≫ ℓ₂ ≫ ℓ₃ ≫ (e₁ ⊗ₘ e₂) ≫ lunit (unitObj B) ⟶
        ((ℓ₁ ≫ ℓ₂ ≫ ℓ₃) ⊗ₘ 𝟙 A) ≫ assoc Q (V' ⊗ V) A ≫ (e₁ ⊗ₘ (e₂ ⊗ₘ g)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)) =
    𝟙 _ ⊗≫
      shiftCell ℓ₁ g ▷ (ℓ₂ ≫ ℓ₃ ≫ (e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗≫
      (ℓ₁ ⊗ₘ 𝟙 A) ◁ (shiftCell ℓ₂ g ▷ (ℓ₃ ≫ (e₁ ⊗ₘ e₂) ≫ lunit (unitObj B))) ⊗≫
      (ℓ₁ ⊗ₘ 𝟙 A) ◁ ((ℓ₂ ⊗ₘ 𝟙 A) ◁ (shiftCell ℓ₃ g ▷ ((e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)))) ⊗≫
      (tensorRightComp₃ ℓ₁ ℓ₂ ℓ₃ A).hom ▷
        (assoc Q (V' ⊗ V) A ≫ (𝟙 Q ⊗ₘ (𝟙 (V' ⊗ V) ⊗ₘ g)) ≫ (𝟙 Q ⊗ₘ runit (V' ⊗ V)) ≫ (e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗≫
      ((ℓ₁ ≫ ℓ₂ ≫ ℓ₃) ⊗ₘ 𝟙 A) ◁ (assoc Q (V' ⊗ V) A ◁ (((tensorLeftComp Q (𝟙 (V' ⊗ V) ⊗ₘ g) (runit (V' ⊗ V))).hom ≫
          (tensorFun B).map₂ (𝟙 (𝟙 Q) ×ₘ (evalWindow V' V g).hom)) ▷ ((e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)))) ⊗≫
      ((ℓ₁ ≫ ℓ₂ ≫ ℓ₃) ⊗ₘ 𝟙 A) ◁ (assoc Q (V' ⊗ V) A ◁
        ((tensorIdCompLeft e₁ (assoc V' V A ≫ (𝟙 V' ⊗ₘ (𝟙 V ⊗ₘ g)) ≫ (𝟙 V' ⊗ₘ runit V)) e₂).hom ▷ lunit (unitObj B))) ⊗≫
      ((ℓ₁ ≫ ℓ₂ ≫ ℓ₃) ⊗ₘ 𝟙 A) ◁ (assoc Q (V' ⊗ V) A ◁ (((tensorFun B).map₂ (𝟙 e₁ ×ₘ ((α_ _ _ _).hom ≫ assoc V' V A ◁ (α_ _ _ _).hom ≫ evalGen e₂ g)) :
          e₁ ⊗ₘ ((assoc V' V A ≫ (𝟙 V' ⊗ₘ (𝟙 V ⊗ₘ g)) ≫ (𝟙 V' ⊗ₘ runit V)) ≫ e₂) ⟶
            e₁ ⊗ₘ ((e₂ ⊗ₘ g) ≫ runit (unitObj B))) ▷ lunit (unitObj B))) ⊗≫
      ((ℓ₁ ≫ ℓ₂ ≫ ℓ₃) ⊗ₘ 𝟙 A) ◁ (assoc Q (V' ⊗ V) A ◁ (((tensorFun B).map₂ (𝟙 e₁ ×ₘ ((e₂ ⊗ₘ g) ◁ unitorsAgreeIso.inv)) :
          e₁ ⊗ₘ ((e₂ ⊗ₘ g) ≫ runit (unitObj B)) ⟶ e₁ ⊗ₘ ((e₂ ⊗ₘ g) ≫ lunit (unitObj B))) ▷ lunit (unitObj B))) ⊗≫
      ((ℓ₁ ≫ ℓ₂ ≫ ℓ₃) ⊗ₘ 𝟙 A) ◁ (assoc Q (V' ⊗ V) A ◁ ((compTensorLeftId e₁ (e₂ ⊗ₘ g) (lunit (unitObj B))).inv ▷ lunit (unitObj B))) ⊗≫
      𝟙 _ := by
  rw [evalGen_comp_evaluator_shift ℓ₁, evalGen_comp_evaluator_shift ℓ₂, evalGen_comp_evaluator_shift ℓ₃]
  have ex : ((ℓ₁ ⊗ₘ 𝟙 A) ≫ (ℓ₂ ⊗ₘ 𝟙 A) ≫ (ℓ₃ ⊗ₘ 𝟙 A)) ◁ (evalGen ((e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)) g ⊗≫ (((e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗ₘ g) ◁ unitorsAgreeIso.inv ⊗≫ (compTensorRightId g (e₁ ⊗ₘ e₂) (lunit (unitObj B))).inv ▷ lunit (unitObj B) ⊗≫ 𝟙 _ : assoc Q (V' ⊗ V) A ≫ (𝟙 Q ⊗ₘ (𝟙 (V' ⊗ V) ⊗ₘ g)) ≫ (𝟙 Q ⊗ₘ runit (V' ⊗ V)) ≫ (e₁ ⊗ₘ e₂) ≫ lunit (unitObj B) ⟶ ((e₁ ⊗ₘ e₂) ⊗ₘ g) ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B)) ≫ (tensorRightComp₃ ℓ₁ ℓ₂ ℓ₃ A).hom ▷ (((e₁ ⊗ₘ e₂) ⊗ₘ g) ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B)) =
      (tensorRightComp₃ ℓ₁ ℓ₂ ℓ₃ A).hom ▷ (assoc Q (V' ⊗ V) A ≫ (𝟙 Q ⊗ₘ (𝟙 (V' ⊗ V) ⊗ₘ g)) ≫ (𝟙 Q ⊗ₘ runit (V' ⊗ V)) ≫ (e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)) ≫ ((ℓ₁ ≫ ℓ₂ ≫ ℓ₃) ⊗ₘ 𝟙 A) ◁ (evalGen ((e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)) g ⊗≫ (((e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗ₘ g) ◁ unitorsAgreeIso.inv ⊗≫ (compTensorRightId g (e₁ ⊗ₘ e₂) (lunit (unitObj B))).inv ▷ lunit (unitObj B) ⊗≫ 𝟙 _ : assoc Q (V' ⊗ V) A ≫ (𝟙 Q ⊗ₘ (𝟙 (V' ⊗ V) ⊗ₘ g)) ≫ (𝟙 Q ⊗ₘ runit (V' ⊗ V)) ≫ (e₁ ⊗ₘ e₂) ≫ lunit (unitObj B) ⟶ ((e₁ ⊗ₘ e₂) ⊗ₘ g) ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B)) :=
    whisker_exchange _ _
  calc _ = 𝟙 _ ⊗≫ shiftCell ℓ₁ g ▷ (ℓ₂ ≫ ℓ₃ ≫ (e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗≫ (ℓ₁ ⊗ₘ 𝟙 A) ◁ (shiftCell ℓ₂ g ▷ (ℓ₃ ≫ (e₁ ⊗ₘ e₂) ≫ lunit (unitObj B))) ⊗≫ (ℓ₁ ⊗ₘ 𝟙 A) ◁ ((ℓ₂ ⊗ₘ 𝟙 A) ◁ (shiftCell ℓ₃ g ▷ ((e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)))) ⊗≫ (ℓ₁ ⊗ₘ 𝟙 A) ◁ ((ℓ₂ ⊗ₘ 𝟙 A) ◁ ((ℓ₃ ⊗ₘ 𝟙 A) ◁ evalGen ((e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)) g)) ⊗≫
          (ℓ₁ ⊗ₘ 𝟙 A) ◁ ((ℓ₂ ⊗ₘ 𝟙 A) ◁ ((tensorIdCompRight g ℓ₃ ((e₁ ⊗ₘ e₂) ≫ lunit (unitObj B))).hom ▷ runit (unitObj B))) ⊗≫ (ℓ₁ ⊗ₘ 𝟙 A) ◁ ((tensorIdCompRight g ℓ₂ (ℓ₃ ≫ (e₁ ⊗ₘ e₂) ≫ lunit (unitObj B))).hom ▷ runit (unitObj B)) ⊗≫
          ((tensorIdCompRight g ℓ₁ (ℓ₂ ≫ ℓ₃ ≫ (e₁ ⊗ₘ e₂) ≫ lunit (unitObj B))).hom ▷ runit (unitObj B) ≫ ((ℓ₁ ≫ ℓ₂ ≫ ℓ₃ ≫ (e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗ₘ g) ◁ unitorsAgreeIso.inv ≫ (tensorIdCompRight g ℓ₁ (ℓ₂ ≫ ℓ₃ ≫ (e₁ ⊗ₘ e₂) ≫ lunit (unitObj B))).inv ▷ lunit (unitObj B)) ⊗≫
          (ℓ₁ ⊗ₘ 𝟙 A) ◁ ((tensorIdCompRight g ℓ₂ (ℓ₃ ≫ (e₁ ⊗ₘ e₂) ≫ lunit (unitObj B))).inv ▷ lunit (unitObj B)) ⊗≫ (ℓ₁ ⊗ₘ 𝟙 A) ◁ ((ℓ₂ ⊗ₘ 𝟙 A) ◁ ((tensorIdCompRight g ℓ₃ ((e₁ ⊗ₘ e₂) ≫ lunit (unitObj B))).inv ▷ lunit (unitObj B))) ⊗≫ (ℓ₁ ⊗ₘ 𝟙 A) ◁ ((ℓ₂ ⊗ₘ 𝟙 A) ◁ ((ℓ₃ ⊗ₘ 𝟙 A) ◁ ((compTensorRightId g (e₁ ⊗ₘ e₂) (lunit (unitObj B))).inv ▷ lunit (unitObj B)))) ⊗≫
          (tensorRightComp₃ ℓ₁ ℓ₂ ℓ₃ A).hom ▷ (((e₁ ⊗ₘ e₂) ⊗ₘ g) ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B)) ⊗≫ ((ℓ₁ ≫ ℓ₂ ≫ ℓ₃) ⊗ₘ 𝟙 A) ◁ (((e₁ ⊗ₘ e₂) ⊗ₘ g) ◁ lunitUnitMerge.hom) ⊗≫ ((ℓ₁ ≫ ℓ₂ ≫ ℓ₃) ⊗ₘ 𝟙 A) ◁ ((assocNat e₁ e₂ g).hom ▷ ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ shiftCell ℓ₁ g ▷ (ℓ₂ ≫ ℓ₃ ≫ (e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗≫ (ℓ₁ ⊗ₘ 𝟙 A) ◁ (shiftCell ℓ₂ g ▷ (ℓ₃ ≫ (e₁ ⊗ₘ e₂) ≫ lunit (unitObj B))) ⊗≫ (ℓ₁ ⊗ₘ 𝟙 A) ◁ ((ℓ₂ ⊗ₘ 𝟙 A) ◁ (shiftCell ℓ₃ g ▷ ((e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)))) ⊗≫ (ℓ₁ ⊗ₘ 𝟙 A) ◁ ((ℓ₂ ⊗ₘ 𝟙 A) ◁ ((ℓ₃ ⊗ₘ 𝟙 A) ◁ evalGen ((e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)) g)) ⊗≫
          (ℓ₁ ⊗ₘ 𝟙 A) ◁ ((ℓ₂ ⊗ₘ 𝟙 A) ◁ ((tensorIdCompRight g ℓ₃ ((e₁ ⊗ₘ e₂) ≫ lunit (unitObj B))).hom ▷ runit (unitObj B))) ⊗≫
          (ℓ₁ ⊗ₘ 𝟙 A) ◁ ((tensorIdCompRight g ℓ₂ (ℓ₃ ≫ (e₁ ⊗ₘ e₂) ≫ lunit (unitObj B))).hom ▷ runit (unitObj B) ≫ ((ℓ₂ ≫ ℓ₃ ≫ (e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗ₘ g) ◁ unitorsAgreeIso.inv ≫ (tensorIdCompRight g ℓ₂ (ℓ₃ ≫ (e₁ ⊗ₘ e₂) ≫ lunit (unitObj B))).inv ▷ lunit (unitObj B)) ⊗≫
          (ℓ₁ ⊗ₘ 𝟙 A) ◁ ((ℓ₂ ⊗ₘ 𝟙 A) ◁ ((tensorIdCompRight g ℓ₃ ((e₁ ⊗ₘ e₂) ≫ lunit (unitObj B))).inv ▷ lunit (unitObj B))) ⊗≫ (ℓ₁ ⊗ₘ 𝟙 A) ◁ ((ℓ₂ ⊗ₘ 𝟙 A) ◁ ((ℓ₃ ⊗ₘ 𝟙 A) ◁ ((compTensorRightId g (e₁ ⊗ₘ e₂) (lunit (unitObj B))).inv ▷ lunit (unitObj B)))) ⊗≫
          (tensorRightComp₃ ℓ₁ ℓ₂ ℓ₃ A).hom ▷ (((e₁ ⊗ₘ e₂) ⊗ₘ g) ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B)) ⊗≫ ((ℓ₁ ≫ ℓ₂ ≫ ℓ₃) ⊗ₘ 𝟙 A) ◁ (((e₁ ⊗ₘ e₂) ⊗ₘ g) ◁ lunitUnitMerge.hom) ⊗≫ ((ℓ₁ ≫ ℓ₂ ≫ ℓ₃) ⊗ₘ 𝟙 A) ◁ ((assocNat e₁ e₂ g).hom ▷ ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫ 𝟙 _ := by
        rw [tensorIdCompRight_upsilon_cancel ℓ₁ (ℓ₂ ≫ ℓ₃ ≫ (e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)) g]; bicategory
    _ = 𝟙 _ ⊗≫ shiftCell ℓ₁ g ▷ (ℓ₂ ≫ ℓ₃ ≫ (e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗≫ (ℓ₁ ⊗ₘ 𝟙 A) ◁ (shiftCell ℓ₂ g ▷ (ℓ₃ ≫ (e₁ ⊗ₘ e₂) ≫ lunit (unitObj B))) ⊗≫ (ℓ₁ ⊗ₘ 𝟙 A) ◁ ((ℓ₂ ⊗ₘ 𝟙 A) ◁ (shiftCell ℓ₃ g ▷ ((e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)))) ⊗≫ (ℓ₁ ⊗ₘ 𝟙 A) ◁ ((ℓ₂ ⊗ₘ 𝟙 A) ◁ ((ℓ₃ ⊗ₘ 𝟙 A) ◁ evalGen ((e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)) g)) ⊗≫
          (ℓ₁ ⊗ₘ 𝟙 A) ◁ ((ℓ₂ ⊗ₘ 𝟙 A) ◁ ((tensorIdCompRight g ℓ₃ ((e₁ ⊗ₘ e₂) ≫ lunit (unitObj B))).hom ▷ runit (unitObj B) ≫ ((ℓ₃ ≫ (e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗ₘ g) ◁ unitorsAgreeIso.inv ≫ (tensorIdCompRight g ℓ₃ ((e₁ ⊗ₘ e₂) ≫ lunit (unitObj B))).inv ▷ lunit (unitObj B))) ⊗≫
          (ℓ₁ ⊗ₘ 𝟙 A) ◁ ((ℓ₂ ⊗ₘ 𝟙 A) ◁ ((ℓ₃ ⊗ₘ 𝟙 A) ◁ ((compTensorRightId g (e₁ ⊗ₘ e₂) (lunit (unitObj B))).inv ▷ lunit (unitObj B)))) ⊗≫
          (tensorRightComp₃ ℓ₁ ℓ₂ ℓ₃ A).hom ▷ (((e₁ ⊗ₘ e₂) ⊗ₘ g) ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B)) ⊗≫ ((ℓ₁ ≫ ℓ₂ ≫ ℓ₃) ⊗ₘ 𝟙 A) ◁ (((e₁ ⊗ₘ e₂) ⊗ₘ g) ◁ lunitUnitMerge.hom) ⊗≫ ((ℓ₁ ≫ ℓ₂ ≫ ℓ₃) ⊗ₘ 𝟙 A) ◁ ((assocNat e₁ e₂ g).hom ▷ ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫ 𝟙 _ := by
        rw [tensorIdCompRight_upsilon_cancel ℓ₂ (ℓ₃ ≫ (e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)) g]; bicategory
    _ = 𝟙 _ ⊗≫ shiftCell ℓ₁ g ▷ (ℓ₂ ≫ ℓ₃ ≫ (e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗≫ (ℓ₁ ⊗ₘ 𝟙 A) ◁ (shiftCell ℓ₂ g ▷ (ℓ₃ ≫ (e₁ ⊗ₘ e₂) ≫ lunit (unitObj B))) ⊗≫ (ℓ₁ ⊗ₘ 𝟙 A) ◁ ((ℓ₂ ⊗ₘ 𝟙 A) ◁ (shiftCell ℓ₃ g ▷ ((e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)))) ⊗≫
          (((ℓ₁ ⊗ₘ 𝟙 A) ≫ (ℓ₂ ⊗ₘ 𝟙 A) ≫ (ℓ₃ ⊗ₘ 𝟙 A)) ◁ (evalGen ((e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)) g ⊗≫ (((e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗ₘ g) ◁ unitorsAgreeIso.inv ⊗≫ (compTensorRightId g (e₁ ⊗ₘ e₂) (lunit (unitObj B))).inv ▷ lunit (unitObj B) ⊗≫ 𝟙 _ : assoc Q (V' ⊗ V) A ≫ (𝟙 Q ⊗ₘ (𝟙 (V' ⊗ V) ⊗ₘ g)) ≫ (𝟙 Q ⊗ₘ runit (V' ⊗ V)) ≫ (e₁ ⊗ₘ e₂) ≫ lunit (unitObj B) ⟶ ((e₁ ⊗ₘ e₂) ⊗ₘ g) ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B)) ≫ (tensorRightComp₃ ℓ₁ ℓ₂ ℓ₃ A).hom ▷ (((e₁ ⊗ₘ e₂) ⊗ₘ g) ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B))) ⊗≫ ((ℓ₁ ≫ ℓ₂ ≫ ℓ₃) ⊗ₘ 𝟙 A) ◁ (((e₁ ⊗ₘ e₂) ⊗ₘ g) ◁ lunitUnitMerge.hom) ⊗≫ ((ℓ₁ ≫ ℓ₂ ≫ ℓ₃) ⊗ₘ 𝟙 A) ◁ ((assocNat e₁ e₂ g).hom ▷ ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫ 𝟙 _ := by
        rw [tensorIdCompRight_upsilon_cancel ℓ₃ ((e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)) g]; bicategory
    _ = 𝟙 _ ⊗≫ shiftCell ℓ₁ g ▷ (ℓ₂ ≫ ℓ₃ ≫ (e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗≫ (ℓ₁ ⊗ₘ 𝟙 A) ◁ (shiftCell ℓ₂ g ▷ (ℓ₃ ≫ (e₁ ⊗ₘ e₂) ≫ lunit (unitObj B))) ⊗≫ (ℓ₁ ⊗ₘ 𝟙 A) ◁ ((ℓ₂ ⊗ₘ 𝟙 A) ◁ (shiftCell ℓ₃ g ▷ ((e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)))) ⊗≫ (tensorRightComp₃ ℓ₁ ℓ₂ ℓ₃ A).hom ▷ (assoc Q (V' ⊗ V) A ≫ (𝟙 Q ⊗ₘ (𝟙 (V' ⊗ V) ⊗ₘ g)) ≫ (𝟙 Q ⊗ₘ runit (V' ⊗ V)) ≫ (e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗≫ ((ℓ₁ ≫ ℓ₂ ≫ ℓ₃) ⊗ₘ 𝟙 A) ◁ (evalGen ((e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)) g ⊗≫ (((e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗ₘ g) ◁ unitorsAgreeIso.inv ⊗≫ (compTensorRightId g (e₁ ⊗ₘ e₂) (lunit (unitObj B))).inv ▷ lunit (unitObj B) ⊗≫ ((e₁ ⊗ₘ e₂) ⊗ₘ g) ◁ lunitUnitMerge.hom ⊗≫ (assocNat e₁ e₂ g).hom ▷ ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)) ⊗≫ 𝟙 _ : assoc Q (V' ⊗ V) A ≫ (𝟙 Q ⊗ₘ (𝟙 (V' ⊗ V) ⊗ₘ g)) ≫ (𝟙 Q ⊗ₘ runit (V' ⊗ V)) ≫ (e₁ ⊗ₘ e₂) ≫ lunit (unitObj B) ⟶ assoc Q (V' ⊗ V) A ≫ (e₁ ⊗ₘ (e₂ ⊗ₘ g)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)) ⊗≫ 𝟙 _ := by
        rw [ex]; bicategory
    _ = _ := by
        rw [evalGen_tensor_evaluator]; bicategory


/-- `evalGen_comp_slot` solved for its last two cells: the evaluation of `g₂` under the parked `U_{X'⊗X} ⊗ g₁` followed by the merge
`tensorIdCompLeft` is `k16Gen⁻¹` (`g₁` back into the slot), the two tensorator merges, and the evaluation of `g₁ ⊙ g₂`. -/
theorem evalGen_comp_slot_inv {X' X T A A' : B} (u : X' ⊗ X ⟶ T) (g₁ : A ⟶ A') (g₂ : A' ⟶ unitObj B) :
    ((𝟙 (X' ⊗ X) ⊗ₘ g₁) ◁ evalGen u g₂ ⊗≫ (tensorIdCompLeft u g₁ g₂).hom ▷ runit T ⊗≫ 𝟙 _ :
      (𝟙 (X' ⊗ X) ⊗ₘ g₁) ≫ assoc X' X A' ≫ (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g₂)) ≫ (𝟙 X' ⊗ₘ runit X) ≫ u ⟶ (u ⊗ₘ (g₁ ≫ g₂)) ≫ runit T) =
    𝟙 _ ⊗≫ (k16Gen X' X g₁).inv ▷ ((𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g₂)) ≫ (𝟙 X' ⊗ₘ runit X) ≫ u) ⊗≫
      assoc X' X A ◁ (((tensorLeftComp X' (𝟙 X ⊗ₘ g₁) (𝟙 X ⊗ₘ g₂)).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (tensorLeftComp X g₁ g₂).hom)) ▷ ((𝟙 X' ⊗ₘ runit X) ≫ u)) ⊗≫
      evalGen u (g₁ ≫ g₂) ⊗≫ 𝟙 _ := by
  have hM : ((tensorLeftComp X' (𝟙 X ⊗ₘ g₁) (𝟙 X ⊗ₘ g₂)).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (tensorLeftComp X g₁ g₂).hom)) ≫
      ((tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (tensorLeftComp X g₁ g₂).inv) ≫
        (tensorLeftComp X' (𝟙 X ⊗ₘ g₁) (𝟙 X ⊗ₘ g₂)).inv) = 𝟙 _ := by
    rw [Category.assoc, ← Category.assoc ((tensorFun B).map₂ _), ← map₂_fst_id_comp, Iso.hom_inv_id,
      show (𝟙 (𝟙 X') ×ₘ 𝟙 ((𝟙 X ⊗ₘ g₁) ≫ (𝟙 X ⊗ₘ g₂)) : (𝟙 X', (𝟙 X ⊗ₘ g₁) ≫ (𝟙 X ⊗ₘ g₂)) ⟶ (𝟙 X', (𝟙 X ⊗ₘ g₁) ≫ (𝟙 X ⊗ₘ g₂))) =
        𝟙 _ from rfl, PrelaxFunctor.map₂_id, Category.id_comp, Iso.hom_inv_id]
  symm
  rw [evalGen_comp_slot]
  calc _ = 𝟙 _ ⊗≫ (k16Gen X' X g₁).inv ▷ ((𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g₂)) ≫ (𝟙 X' ⊗ₘ runit X) ≫ u) ⊗≫
          assoc X' X A ◁ ((((tensorLeftComp X' (𝟙 X ⊗ₘ g₁) (𝟙 X ⊗ₘ g₂)).hom ≫
            (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (tensorLeftComp X g₁ g₂).hom)) ≫
            ((tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (tensorLeftComp X g₁ g₂).inv) ≫
            (tensorLeftComp X' (𝟙 X ⊗ₘ g₁) (𝟙 X ⊗ₘ g₂)).inv)) ▷ ((𝟙 X' ⊗ₘ runit X) ≫ u)) ⊗≫
          (k16Gen X' X g₁).hom ▷ ((𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g₂)) ≫ (𝟙 X' ⊗ₘ runit X) ≫ u) ⊗≫
          (𝟙 (X' ⊗ X) ⊗ₘ g₁) ◁ evalGen u g₂ ⊗≫ (tensorIdCompLeft u g₁ g₂).hom ▷ runit T ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((k16Gen X' X g₁).inv ≫ (k16Gen X' X g₁).hom) ▷ ((𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g₂)) ≫ (𝟙 X' ⊗ₘ runit X) ≫ u) ⊗≫
          (𝟙 (X' ⊗ X) ⊗ₘ g₁) ◁ evalGen u g₂ ⊗≫ (tensorIdCompLeft u g₁ g₂).hom ▷ runit T ⊗≫ 𝟙 _ := by
        rw [hM, id_whiskerRight, whiskerLeft_id]; bicategory
    _ = _ := by
        rw [Iso.inv_hom_id, id_whiskerRight]; bicategory

section Core₂

variable {X₁' X₁ : B} (m₃ : Z' ⊗ Z ⟶ (X₁' ⊗ X₁) ⊗ (V' ⊗ V)) (f₁ : X₁' ⊗ X₁ ⟶ unitObj B)

set_option maxHeartbeats 1600000 in
/-- **The bottom's evaluation core, with the R-evaluation.** Before the three letters the evaluator is `ℓ₁ ⊙ ℓ₂ ⊙ m₃ ⊙ u₀'` with
`u₀' = window_{X₁',X₁}(e₂) ⊙ f₁`, and `closeOpen`'s inner cell `ψ = evalGen f₁ e₂ ; υ⁻¹ : u₀' ⟶ (f₁ ⊗ e₂) ⊙ L_I` sits under the outer window. `ψ`
passes the three `shiftCell`s, `tensorRightComp₃` and `evalWindow` (all whiskered by the evaluator); under `U_{X₁'⊗X₁} ⊗ W₂` it meets
`tensorIdCompLeft` (`υ⁻¹` exchanged past it) and `evalGen_comp_slot_inv` reads `(U ⊗ W₂) ◁ evalGen f₁ e₂ ; tensorIdCompLeft` as `k16Gen⁻¹`, the
merges and `evalGen f₁ (W₂ ⊙ e₂)`: the `(X₁', X₁)`-evaluation of the slot `W₂ ⊙ e₂`, the top route's form. -/
theorem evalGen_three_letters_core₂ :
    ((assoc X' X A ≫ (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g)) ≫ (𝟙 X' ⊗ₘ runit X)) ◁ ((ℓ₁ ≫ ℓ₂ ≫ m₃) ◁ (evalGen f₁ e₂ ⊗≫ (f₁ ⊗ₘ e₂) ◁ unitorsAgreeIso.inv ⊗≫ 𝟙 _ : assoc X₁' X₁ (V' ⊗ V) ≫ (𝟙 X₁' ⊗ₘ (𝟙 X₁ ⊗ₘ e₂)) ≫ (𝟙 X₁' ⊗ₘ runit X₁) ≫ f₁ ⟶ (f₁ ⊗ₘ e₂) ≫ lunit (unitObj B))) ⊗≫ shiftCell ℓ₁ g ▷ (ℓ₂ ≫ m₃ ≫ ((f₁ ⊗ₘ e₂) ≫ lunit (unitObj B))) ⊗≫ (ℓ₁ ⊗ₘ 𝟙 A) ◁ (shiftCell ℓ₂ g ▷ (m₃ ≫ ((f₁ ⊗ₘ e₂) ≫ lunit (unitObj B)))) ⊗≫ (ℓ₁ ⊗ₘ 𝟙 A) ◁ ((ℓ₂ ⊗ₘ 𝟙 A) ◁ (shiftCell m₃ g ▷ ((f₁ ⊗ₘ e₂) ≫ lunit (unitObj B)))) ⊗≫ (tensorRightComp₃ ℓ₁ ℓ₂ m₃ A).hom ▷ ((assoc (X₁' ⊗ X₁) (V' ⊗ V) A ≫ (𝟙 (X₁' ⊗ X₁) ⊗ₘ (𝟙 (V' ⊗ V) ⊗ₘ g)) ≫ (𝟙 (X₁' ⊗ X₁) ⊗ₘ runit (V' ⊗ V))) ≫ ((f₁ ⊗ₘ e₂) ≫ lunit (unitObj B))) ⊗≫ ((ℓ₁ ≫ ℓ₂ ≫ m₃) ⊗ₘ 𝟙 A) ◁ (assoc (X₁' ⊗ X₁) (V' ⊗ V) A ◁ (((tensorLeftComp (X₁' ⊗ X₁) (𝟙 (V' ⊗ V) ⊗ₘ g) (runit (V' ⊗ V))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (X₁' ⊗ X₁)) ×ₘ (evalWindow V' V g).hom)) ▷ ((f₁ ⊗ₘ e₂) ≫ lunit (unitObj B)))) ⊗≫ ((ℓ₁ ≫ ℓ₂ ≫ m₃) ⊗ₘ 𝟙 A) ◁ (assoc (X₁' ⊗ X₁) (V' ⊗ V) A ◁ ((tensorIdCompLeft f₁ (assoc V' V A ≫ (𝟙 V' ⊗ₘ (𝟙 V ⊗ₘ g)) ≫ (𝟙 V' ⊗ₘ runit V)) e₂).hom ▷ lunit (unitObj B))) ⊗≫ 𝟙 _ :
      (assoc X' X A ≫ (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g)) ≫ (𝟙 X' ⊗ₘ runit X)) ≫ (ℓ₁ ≫ ℓ₂ ≫ m₃) ≫ (assoc X₁' X₁ (V' ⊗ V) ≫ (𝟙 X₁' ⊗ₘ (𝟙 X₁ ⊗ₘ e₂)) ≫ (𝟙 X₁' ⊗ₘ runit X₁) ≫ f₁) ⟶ ((ℓ₁ ≫ ℓ₂ ≫ m₃) ⊗ₘ 𝟙 A) ≫ assoc (X₁' ⊗ X₁) (V' ⊗ V) A ≫ (f₁ ⊗ₘ ((assoc V' V A ≫ (𝟙 V' ⊗ₘ (𝟙 V ⊗ₘ g)) ≫ (𝟙 V' ⊗ₘ runit V)) ≫ e₂)) ≫ lunit (unitObj B)) =
    𝟙 _ ⊗≫ shiftCell ℓ₁ g ▷ (ℓ₂ ≫ m₃ ≫ (assoc X₁' X₁ (V' ⊗ V) ≫ (𝟙 X₁' ⊗ₘ (𝟙 X₁ ⊗ₘ e₂)) ≫ (𝟙 X₁' ⊗ₘ runit X₁) ≫ f₁)) ⊗≫ (ℓ₁ ⊗ₘ 𝟙 A) ◁ (shiftCell ℓ₂ g ▷ (m₃ ≫ (assoc X₁' X₁ (V' ⊗ V) ≫ (𝟙 X₁' ⊗ₘ (𝟙 X₁ ⊗ₘ e₂)) ≫ (𝟙 X₁' ⊗ₘ runit X₁) ≫ f₁))) ⊗≫ (ℓ₁ ⊗ₘ 𝟙 A) ◁ ((ℓ₂ ⊗ₘ 𝟙 A) ◁ (shiftCell m₃ g ▷ (assoc X₁' X₁ (V' ⊗ V) ≫ (𝟙 X₁' ⊗ₘ (𝟙 X₁ ⊗ₘ e₂)) ≫ (𝟙 X₁' ⊗ₘ runit X₁) ≫ f₁))) ⊗≫
      (tensorRightComp₃ ℓ₁ ℓ₂ m₃ A).hom ▷ ((assoc (X₁' ⊗ X₁) (V' ⊗ V) A ≫ (𝟙 (X₁' ⊗ X₁) ⊗ₘ (𝟙 (V' ⊗ V) ⊗ₘ g)) ≫ (𝟙 (X₁' ⊗ X₁) ⊗ₘ runit (V' ⊗ V))) ≫ (assoc X₁' X₁ (V' ⊗ V) ≫ (𝟙 X₁' ⊗ₘ (𝟙 X₁ ⊗ₘ e₂)) ≫ (𝟙 X₁' ⊗ₘ runit X₁) ≫ f₁)) ⊗≫
      ((ℓ₁ ≫ ℓ₂ ≫ m₃) ⊗ₘ 𝟙 A) ◁ (assoc (X₁' ⊗ X₁) (V' ⊗ V) A ◁ (((tensorLeftComp (X₁' ⊗ X₁) (𝟙 (V' ⊗ V) ⊗ₘ g) (runit (V' ⊗ V))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (X₁' ⊗ X₁)) ×ₘ (evalWindow V' V g).hom)) ▷ (assoc X₁' X₁ (V' ⊗ V) ≫ (𝟙 X₁' ⊗ₘ (𝟙 X₁ ⊗ₘ e₂)) ≫ (𝟙 X₁' ⊗ₘ runit X₁) ≫ f₁))) ⊗≫
      ((ℓ₁ ≫ ℓ₂ ≫ m₃) ⊗ₘ 𝟙 A) ◁ (assoc (X₁' ⊗ X₁) (V' ⊗ V) A ◁ ((k16Gen X₁' X₁ (assoc V' V A ≫ (𝟙 V' ⊗ₘ (𝟙 V ⊗ₘ g)) ≫ (𝟙 V' ⊗ₘ runit V))).inv ▷ ((𝟙 X₁' ⊗ₘ (𝟙 X₁ ⊗ₘ e₂)) ≫ (𝟙 X₁' ⊗ₘ runit X₁) ≫ f₁))) ⊗≫
      ((ℓ₁ ≫ ℓ₂ ≫ m₃) ⊗ₘ 𝟙 A) ◁ (assoc (X₁' ⊗ X₁) (V' ⊗ V) A ◁ (assoc X₁' X₁ ((V' ⊗ V) ⊗ A) ◁ (((tensorLeftComp X₁' (𝟙 X₁ ⊗ₘ (assoc V' V A ≫ (𝟙 V' ⊗ₘ (𝟙 V ⊗ₘ g)) ≫ (𝟙 V' ⊗ₘ runit V))) (𝟙 X₁ ⊗ₘ e₂)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X₁') ×ₘ (tensorLeftComp X₁ (assoc V' V A ≫ (𝟙 V' ⊗ₘ (𝟙 V ⊗ₘ g)) ≫ (𝟙 V' ⊗ₘ runit V)) e₂).hom)) ▷ ((𝟙 X₁' ⊗ₘ runit X₁) ≫ f₁)))) ⊗≫
      ((ℓ₁ ≫ ℓ₂ ≫ m₃) ⊗ₘ 𝟙 A) ◁ (assoc (X₁' ⊗ X₁) (V' ⊗ V) A ◁ evalGen f₁ ((assoc V' V A ≫ (𝟙 V' ⊗ₘ (𝟙 V ⊗ₘ g)) ≫ (𝟙 V' ⊗ₘ runit V)) ≫ e₂)) ⊗≫
      ((ℓ₁ ≫ ℓ₂ ≫ m₃) ⊗ₘ 𝟙 A) ◁ (assoc (X₁' ⊗ X₁) (V' ⊗ V) A ◁ ((f₁ ⊗ₘ ((assoc V' V A ≫ (𝟙 V' ⊗ₘ (𝟙 V ⊗ₘ g)) ≫ (𝟙 V' ⊗ₘ runit V)) ≫ e₂)) ◁ unitorsAgreeIso.inv)) ⊗≫ 𝟙 _ := by
  have ex1 := whisker_exchange (shiftCell ℓ₁ g) (ℓ₂ ◁ (m₃ ◁ (evalGen f₁ e₂ ⊗≫ (f₁ ⊗ₘ e₂) ◁ unitorsAgreeIso.inv ⊗≫ 𝟙 _ : assoc X₁' X₁ (V' ⊗ V) ≫ (𝟙 X₁' ⊗ₘ (𝟙 X₁ ⊗ₘ e₂)) ≫ (𝟙 X₁' ⊗ₘ runit X₁) ≫ f₁ ⟶ (f₁ ⊗ₘ e₂) ≫ lunit (unitObj B))))
  have ex2 := whisker_exchange (shiftCell ℓ₂ g) (m₃ ◁ (evalGen f₁ e₂ ⊗≫ (f₁ ⊗ₘ e₂) ◁ unitorsAgreeIso.inv ⊗≫ 𝟙 _ : assoc X₁' X₁ (V' ⊗ V) ≫ (𝟙 X₁' ⊗ₘ (𝟙 X₁ ⊗ₘ e₂)) ≫ (𝟙 X₁' ⊗ₘ runit X₁) ≫ f₁ ⟶ (f₁ ⊗ₘ e₂) ≫ lunit (unitObj B)))
  have ex3 := whisker_exchange (shiftCell m₃ g) (evalGen f₁ e₂ ⊗≫ (f₁ ⊗ₘ e₂) ◁ unitorsAgreeIso.inv ⊗≫ 𝟙 _ : assoc X₁' X₁ (V' ⊗ V) ≫ (𝟙 X₁' ⊗ₘ (𝟙 X₁ ⊗ₘ e₂)) ≫ (𝟙 X₁' ⊗ₘ runit X₁) ≫ f₁ ⟶ (f₁ ⊗ₘ e₂) ≫ lunit (unitObj B))
  have ex4 := whisker_exchange (tensorRightComp₃ ℓ₁ ℓ₂ m₃ A).hom ((assoc (X₁' ⊗ X₁) (V' ⊗ V) A ≫ (𝟙 (X₁' ⊗ X₁) ⊗ₘ (𝟙 (V' ⊗ V) ⊗ₘ g)) ≫ (𝟙 (X₁' ⊗ X₁) ⊗ₘ runit (V' ⊗ V))) ◁ (evalGen f₁ e₂ ⊗≫ (f₁ ⊗ₘ e₂) ◁ unitorsAgreeIso.inv ⊗≫ 𝟙 _ : assoc X₁' X₁ (V' ⊗ V) ≫ (𝟙 X₁' ⊗ₘ (𝟙 X₁ ⊗ₘ e₂)) ≫ (𝟙 X₁' ⊗ₘ runit X₁) ≫ f₁ ⟶ (f₁ ⊗ₘ e₂) ≫ lunit (unitObj B)))
  have ex5 := whisker_exchange ((tensorLeftComp (X₁' ⊗ X₁) (𝟙 (V' ⊗ V) ⊗ₘ g) (runit (V' ⊗ V))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (X₁' ⊗ X₁)) ×ₘ (evalWindow V' V g).hom)) (evalGen f₁ e₂ ⊗≫ (f₁ ⊗ₘ e₂) ◁ unitorsAgreeIso.inv ⊗≫ 𝟙 _ : assoc X₁' X₁ (V' ⊗ V) ≫ (𝟙 X₁' ⊗ₘ (𝟙 X₁ ⊗ₘ e₂)) ≫ (𝟙 X₁' ⊗ₘ runit X₁) ≫ f₁ ⟶ (f₁ ⊗ₘ e₂) ≫ lunit (unitObj B))
  have ex6 := whisker_exchange (tensorIdCompLeft f₁ (assoc V' V A ≫ (𝟙 V' ⊗ₘ (𝟙 V ⊗ₘ g)) ≫ (𝟙 V' ⊗ₘ runit V)) e₂).hom (unitorsAgreeIso (B := B)).inv
  calc _ = 𝟙 _ ⊗≫ (((assoc X' X A ≫ (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g)) ≫ (𝟙 X' ⊗ₘ runit X)) ≫ ℓ₁) ◁ (ℓ₂ ◁ (m₃ ◁ (evalGen f₁ e₂ ⊗≫ (f₁ ⊗ₘ e₂) ◁ unitorsAgreeIso.inv ⊗≫ 𝟙 _ : assoc X₁' X₁ (V' ⊗ V) ≫ (𝟙 X₁' ⊗ₘ (𝟙 X₁ ⊗ₘ e₂)) ≫ (𝟙 X₁' ⊗ₘ runit X₁) ≫ f₁ ⟶ (f₁ ⊗ₘ e₂) ≫ lunit (unitObj B)))) ≫ shiftCell ℓ₁ g ▷ (ℓ₂ ≫ m₃ ≫ ((f₁ ⊗ₘ e₂) ≫ lunit (unitObj B)))) ⊗≫
          (ℓ₁ ⊗ₘ 𝟙 A) ◁ (shiftCell ℓ₂ g ▷ (m₃ ≫ ((f₁ ⊗ₘ e₂) ≫ lunit (unitObj B)))) ⊗≫
          (ℓ₁ ⊗ₘ 𝟙 A) ◁ ((ℓ₂ ⊗ₘ 𝟙 A) ◁ (shiftCell m₃ g ▷ ((f₁ ⊗ₘ e₂) ≫ lunit (unitObj B)))) ⊗≫
          (tensorRightComp₃ ℓ₁ ℓ₂ m₃ A).hom ▷ ((assoc (X₁' ⊗ X₁) (V' ⊗ V) A ≫ (𝟙 (X₁' ⊗ X₁) ⊗ₘ (𝟙 (V' ⊗ V) ⊗ₘ g)) ≫ (𝟙 (X₁' ⊗ X₁) ⊗ₘ runit (V' ⊗ V))) ≫ ((f₁ ⊗ₘ e₂) ≫ lunit (unitObj B))) ⊗≫
          ((ℓ₁ ≫ ℓ₂ ≫ m₃) ⊗ₘ 𝟙 A) ◁ (assoc (X₁' ⊗ X₁) (V' ⊗ V) A ◁ (((tensorLeftComp (X₁' ⊗ X₁) (𝟙 (V' ⊗ V) ⊗ₘ g) (runit (V' ⊗ V))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (X₁' ⊗ X₁)) ×ₘ (evalWindow V' V g).hom)) ▷ ((f₁ ⊗ₘ e₂) ≫ lunit (unitObj B)))) ⊗≫
          ((ℓ₁ ≫ ℓ₂ ≫ m₃) ⊗ₘ 𝟙 A) ◁ (assoc (X₁' ⊗ X₁) (V' ⊗ V) A ◁ ((tensorIdCompLeft f₁ (assoc V' V A ≫ (𝟙 V' ⊗ₘ (𝟙 V ⊗ₘ g)) ≫ (𝟙 V' ⊗ₘ runit V)) e₂).hom ▷ lunit (unitObj B))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ shiftCell ℓ₁ g ▷ (ℓ₂ ≫ m₃ ≫ (assoc X₁' X₁ (V' ⊗ V) ≫ (𝟙 X₁' ⊗ₘ (𝟙 X₁ ⊗ₘ e₂)) ≫ (𝟙 X₁' ⊗ₘ runit X₁) ≫ f₁)) ⊗≫
          (ℓ₁ ⊗ₘ 𝟙 A) ◁ (((assoc Y' Y A ≫ (𝟙 Y' ⊗ₘ (𝟙 Y ⊗ₘ g)) ≫ (𝟙 Y' ⊗ₘ runit Y)) ≫ ℓ₂) ◁ (m₃ ◁ (evalGen f₁ e₂ ⊗≫ (f₁ ⊗ₘ e₂) ◁ unitorsAgreeIso.inv ⊗≫ 𝟙 _ : assoc X₁' X₁ (V' ⊗ V) ≫ (𝟙 X₁' ⊗ₘ (𝟙 X₁ ⊗ₘ e₂)) ≫ (𝟙 X₁' ⊗ₘ runit X₁) ≫ f₁ ⟶ (f₁ ⊗ₘ e₂) ≫ lunit (unitObj B))) ≫ shiftCell ℓ₂ g ▷ (m₃ ≫ ((f₁ ⊗ₘ e₂) ≫ lunit (unitObj B)))) ⊗≫
          (ℓ₁ ⊗ₘ 𝟙 A) ◁ ((ℓ₂ ⊗ₘ 𝟙 A) ◁ (shiftCell m₃ g ▷ ((f₁ ⊗ₘ e₂) ≫ lunit (unitObj B)))) ⊗≫
          (tensorRightComp₃ ℓ₁ ℓ₂ m₃ A).hom ▷ ((assoc (X₁' ⊗ X₁) (V' ⊗ V) A ≫ (𝟙 (X₁' ⊗ X₁) ⊗ₘ (𝟙 (V' ⊗ V) ⊗ₘ g)) ≫ (𝟙 (X₁' ⊗ X₁) ⊗ₘ runit (V' ⊗ V))) ≫ ((f₁ ⊗ₘ e₂) ≫ lunit (unitObj B))) ⊗≫
          ((ℓ₁ ≫ ℓ₂ ≫ m₃) ⊗ₘ 𝟙 A) ◁ (assoc (X₁' ⊗ X₁) (V' ⊗ V) A ◁ (((tensorLeftComp (X₁' ⊗ X₁) (𝟙 (V' ⊗ V) ⊗ₘ g) (runit (V' ⊗ V))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (X₁' ⊗ X₁)) ×ₘ (evalWindow V' V g).hom)) ▷ ((f₁ ⊗ₘ e₂) ≫ lunit (unitObj B)))) ⊗≫
          ((ℓ₁ ≫ ℓ₂ ≫ m₃) ⊗ₘ 𝟙 A) ◁ (assoc (X₁' ⊗ X₁) (V' ⊗ V) A ◁ ((tensorIdCompLeft f₁ (assoc V' V A ≫ (𝟙 V' ⊗ₘ (𝟙 V ⊗ₘ g)) ≫ (𝟙 V' ⊗ₘ runit V)) e₂).hom ▷ lunit (unitObj B))) ⊗≫ 𝟙 _ := by
        rw [ex1]; bicategory
    _ = 𝟙 _ ⊗≫ shiftCell ℓ₁ g ▷ (ℓ₂ ≫ m₃ ≫ (assoc X₁' X₁ (V' ⊗ V) ≫ (𝟙 X₁' ⊗ₘ (𝟙 X₁ ⊗ₘ e₂)) ≫ (𝟙 X₁' ⊗ₘ runit X₁) ≫ f₁)) ⊗≫
          (ℓ₁ ⊗ₘ 𝟙 A) ◁ (shiftCell ℓ₂ g ▷ (m₃ ≫ (assoc X₁' X₁ (V' ⊗ V) ≫ (𝟙 X₁' ⊗ₘ (𝟙 X₁ ⊗ₘ e₂)) ≫ (𝟙 X₁' ⊗ₘ runit X₁) ≫ f₁))) ⊗≫
          (ℓ₁ ⊗ₘ 𝟙 A) ◁ ((ℓ₂ ⊗ₘ 𝟙 A) ◁ (((assoc Z' Z A ≫ (𝟙 Z' ⊗ₘ (𝟙 Z ⊗ₘ g)) ≫ (𝟙 Z' ⊗ₘ runit Z)) ≫ m₃) ◁ (evalGen f₁ e₂ ⊗≫ (f₁ ⊗ₘ e₂) ◁ unitorsAgreeIso.inv ⊗≫ 𝟙 _ : assoc X₁' X₁ (V' ⊗ V) ≫ (𝟙 X₁' ⊗ₘ (𝟙 X₁ ⊗ₘ e₂)) ≫ (𝟙 X₁' ⊗ₘ runit X₁) ≫ f₁ ⟶ (f₁ ⊗ₘ e₂) ≫ lunit (unitObj B)) ≫ shiftCell m₃ g ▷ ((f₁ ⊗ₘ e₂) ≫ lunit (unitObj B)))) ⊗≫
          (tensorRightComp₃ ℓ₁ ℓ₂ m₃ A).hom ▷ ((assoc (X₁' ⊗ X₁) (V' ⊗ V) A ≫ (𝟙 (X₁' ⊗ X₁) ⊗ₘ (𝟙 (V' ⊗ V) ⊗ₘ g)) ≫ (𝟙 (X₁' ⊗ X₁) ⊗ₘ runit (V' ⊗ V))) ≫ ((f₁ ⊗ₘ e₂) ≫ lunit (unitObj B))) ⊗≫
          ((ℓ₁ ≫ ℓ₂ ≫ m₃) ⊗ₘ 𝟙 A) ◁ (assoc (X₁' ⊗ X₁) (V' ⊗ V) A ◁ (((tensorLeftComp (X₁' ⊗ X₁) (𝟙 (V' ⊗ V) ⊗ₘ g) (runit (V' ⊗ V))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (X₁' ⊗ X₁)) ×ₘ (evalWindow V' V g).hom)) ▷ ((f₁ ⊗ₘ e₂) ≫ lunit (unitObj B)))) ⊗≫
          ((ℓ₁ ≫ ℓ₂ ≫ m₃) ⊗ₘ 𝟙 A) ◁ (assoc (X₁' ⊗ X₁) (V' ⊗ V) A ◁ ((tensorIdCompLeft f₁ (assoc V' V A ≫ (𝟙 V' ⊗ₘ (𝟙 V ⊗ₘ g)) ≫ (𝟙 V' ⊗ₘ runit V)) e₂).hom ▷ lunit (unitObj B))) ⊗≫ 𝟙 _ := by
        rw [ex2]; bicategory
    _ = 𝟙 _ ⊗≫ shiftCell ℓ₁ g ▷ (ℓ₂ ≫ m₃ ≫ (assoc X₁' X₁ (V' ⊗ V) ≫ (𝟙 X₁' ⊗ₘ (𝟙 X₁ ⊗ₘ e₂)) ≫ (𝟙 X₁' ⊗ₘ runit X₁) ≫ f₁)) ⊗≫ (ℓ₁ ⊗ₘ 𝟙 A) ◁ (shiftCell ℓ₂ g ▷ (m₃ ≫ (assoc X₁' X₁ (V' ⊗ V) ≫ (𝟙 X₁' ⊗ₘ (𝟙 X₁ ⊗ₘ e₂)) ≫ (𝟙 X₁' ⊗ₘ runit X₁) ≫ f₁))) ⊗≫ (ℓ₁ ⊗ₘ 𝟙 A) ◁ ((ℓ₂ ⊗ₘ 𝟙 A) ◁ (shiftCell m₃ g ▷ (assoc X₁' X₁ (V' ⊗ V) ≫ (𝟙 X₁' ⊗ₘ (𝟙 X₁ ⊗ₘ e₂)) ≫ (𝟙 X₁' ⊗ₘ runit X₁) ≫ f₁))) ⊗≫
          (((ℓ₁ ⊗ₘ 𝟙 A) ≫ (ℓ₂ ⊗ₘ 𝟙 A) ≫ (m₃ ⊗ₘ 𝟙 A)) ◁ ((assoc (X₁' ⊗ X₁) (V' ⊗ V) A ≫ (𝟙 (X₁' ⊗ X₁) ⊗ₘ (𝟙 (V' ⊗ V) ⊗ₘ g)) ≫ (𝟙 (X₁' ⊗ X₁) ⊗ₘ runit (V' ⊗ V))) ◁ (evalGen f₁ e₂ ⊗≫ (f₁ ⊗ₘ e₂) ◁ unitorsAgreeIso.inv ⊗≫ 𝟙 _ : assoc X₁' X₁ (V' ⊗ V) ≫ (𝟙 X₁' ⊗ₘ (𝟙 X₁ ⊗ₘ e₂)) ≫ (𝟙 X₁' ⊗ₘ runit X₁) ≫ f₁ ⟶ (f₁ ⊗ₘ e₂) ≫ lunit (unitObj B))) ≫ (tensorRightComp₃ ℓ₁ ℓ₂ m₃ A).hom ▷ ((assoc (X₁' ⊗ X₁) (V' ⊗ V) A ≫ (𝟙 (X₁' ⊗ X₁) ⊗ₘ (𝟙 (V' ⊗ V) ⊗ₘ g)) ≫ (𝟙 (X₁' ⊗ X₁) ⊗ₘ runit (V' ⊗ V))) ≫ ((f₁ ⊗ₘ e₂) ≫ lunit (unitObj B)))) ⊗≫
          ((ℓ₁ ≫ ℓ₂ ≫ m₃) ⊗ₘ 𝟙 A) ◁ (assoc (X₁' ⊗ X₁) (V' ⊗ V) A ◁ (((tensorLeftComp (X₁' ⊗ X₁) (𝟙 (V' ⊗ V) ⊗ₘ g) (runit (V' ⊗ V))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (X₁' ⊗ X₁)) ×ₘ (evalWindow V' V g).hom)) ▷ ((f₁ ⊗ₘ e₂) ≫ lunit (unitObj B)))) ⊗≫
          ((ℓ₁ ≫ ℓ₂ ≫ m₃) ⊗ₘ 𝟙 A) ◁ (assoc (X₁' ⊗ X₁) (V' ⊗ V) A ◁ ((tensorIdCompLeft f₁ (assoc V' V A ≫ (𝟙 V' ⊗ₘ (𝟙 V ⊗ₘ g)) ≫ (𝟙 V' ⊗ₘ runit V)) e₂).hom ▷ lunit (unitObj B))) ⊗≫ 𝟙 _ := by
        rw [ex3]; bicategory
    _ = 𝟙 _ ⊗≫ shiftCell ℓ₁ g ▷ (ℓ₂ ≫ m₃ ≫ (assoc X₁' X₁ (V' ⊗ V) ≫ (𝟙 X₁' ⊗ₘ (𝟙 X₁ ⊗ₘ e₂)) ≫ (𝟙 X₁' ⊗ₘ runit X₁) ≫ f₁)) ⊗≫ (ℓ₁ ⊗ₘ 𝟙 A) ◁ (shiftCell ℓ₂ g ▷ (m₃ ≫ (assoc X₁' X₁ (V' ⊗ V) ≫ (𝟙 X₁' ⊗ₘ (𝟙 X₁ ⊗ₘ e₂)) ≫ (𝟙 X₁' ⊗ₘ runit X₁) ≫ f₁))) ⊗≫ (ℓ₁ ⊗ₘ 𝟙 A) ◁ ((ℓ₂ ⊗ₘ 𝟙 A) ◁ (shiftCell m₃ g ▷ (assoc X₁' X₁ (V' ⊗ V) ≫ (𝟙 X₁' ⊗ₘ (𝟙 X₁ ⊗ₘ e₂)) ≫ (𝟙 X₁' ⊗ₘ runit X₁) ≫ f₁))) ⊗≫
          (tensorRightComp₃ ℓ₁ ℓ₂ m₃ A).hom ▷ ((assoc (X₁' ⊗ X₁) (V' ⊗ V) A ≫ (𝟙 (X₁' ⊗ X₁) ⊗ₘ (𝟙 (V' ⊗ V) ⊗ₘ g)) ≫ (𝟙 (X₁' ⊗ X₁) ⊗ₘ runit (V' ⊗ V))) ≫ (assoc X₁' X₁ (V' ⊗ V) ≫ (𝟙 X₁' ⊗ₘ (𝟙 X₁ ⊗ₘ e₂)) ≫ (𝟙 X₁' ⊗ₘ runit X₁) ≫ f₁)) ⊗≫
          ((ℓ₁ ≫ ℓ₂ ≫ m₃) ⊗ₘ 𝟙 A) ◁ (assoc (X₁' ⊗ X₁) (V' ⊗ V) A ◁ (((𝟙 (X₁' ⊗ X₁) ⊗ₘ (𝟙 (V' ⊗ V) ⊗ₘ g)) ≫ (𝟙 (X₁' ⊗ X₁) ⊗ₘ runit (V' ⊗ V))) ◁ (evalGen f₁ e₂ ⊗≫ (f₁ ⊗ₘ e₂) ◁ unitorsAgreeIso.inv ⊗≫ 𝟙 _ : assoc X₁' X₁ (V' ⊗ V) ≫ (𝟙 X₁' ⊗ₘ (𝟙 X₁ ⊗ₘ e₂)) ≫ (𝟙 X₁' ⊗ₘ runit X₁) ≫ f₁ ⟶ (f₁ ⊗ₘ e₂) ≫ lunit (unitObj B)) ≫ ((tensorLeftComp (X₁' ⊗ X₁) (𝟙 (V' ⊗ V) ⊗ₘ g) (runit (V' ⊗ V))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (X₁' ⊗ X₁)) ×ₘ (evalWindow V' V g).hom)) ▷ ((f₁ ⊗ₘ e₂) ≫ lunit (unitObj B)))) ⊗≫
          ((ℓ₁ ≫ ℓ₂ ≫ m₃) ⊗ₘ 𝟙 A) ◁ (assoc (X₁' ⊗ X₁) (V' ⊗ V) A ◁ ((tensorIdCompLeft f₁ (assoc V' V A ≫ (𝟙 V' ⊗ₘ (𝟙 V ⊗ₘ g)) ≫ (𝟙 V' ⊗ₘ runit V)) e₂).hom ▷ lunit (unitObj B))) ⊗≫ 𝟙 _ := by
        rw [ex4]; bicategory
    _ = 𝟙 _ ⊗≫ shiftCell ℓ₁ g ▷ (ℓ₂ ≫ m₃ ≫ (assoc X₁' X₁ (V' ⊗ V) ≫ (𝟙 X₁' ⊗ₘ (𝟙 X₁ ⊗ₘ e₂)) ≫ (𝟙 X₁' ⊗ₘ runit X₁) ≫ f₁)) ⊗≫ (ℓ₁ ⊗ₘ 𝟙 A) ◁ (shiftCell ℓ₂ g ▷ (m₃ ≫ (assoc X₁' X₁ (V' ⊗ V) ≫ (𝟙 X₁' ⊗ₘ (𝟙 X₁ ⊗ₘ e₂)) ≫ (𝟙 X₁' ⊗ₘ runit X₁) ≫ f₁))) ⊗≫ (ℓ₁ ⊗ₘ 𝟙 A) ◁ ((ℓ₂ ⊗ₘ 𝟙 A) ◁ (shiftCell m₃ g ▷ (assoc X₁' X₁ (V' ⊗ V) ≫ (𝟙 X₁' ⊗ₘ (𝟙 X₁ ⊗ₘ e₂)) ≫ (𝟙 X₁' ⊗ₘ runit X₁) ≫ f₁))) ⊗≫
          (tensorRightComp₃ ℓ₁ ℓ₂ m₃ A).hom ▷ ((assoc (X₁' ⊗ X₁) (V' ⊗ V) A ≫ (𝟙 (X₁' ⊗ X₁) ⊗ₘ (𝟙 (V' ⊗ V) ⊗ₘ g)) ≫ (𝟙 (X₁' ⊗ X₁) ⊗ₘ runit (V' ⊗ V))) ≫ (assoc X₁' X₁ (V' ⊗ V) ≫ (𝟙 X₁' ⊗ₘ (𝟙 X₁ ⊗ₘ e₂)) ≫ (𝟙 X₁' ⊗ₘ runit X₁) ≫ f₁)) ⊗≫
          ((ℓ₁ ≫ ℓ₂ ≫ m₃) ⊗ₘ 𝟙 A) ◁ (assoc (X₁' ⊗ X₁) (V' ⊗ V) A ◁ (((tensorLeftComp (X₁' ⊗ X₁) (𝟙 (V' ⊗ V) ⊗ₘ g) (runit (V' ⊗ V))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (X₁' ⊗ X₁)) ×ₘ (evalWindow V' V g).hom)) ▷ (assoc X₁' X₁ (V' ⊗ V) ≫ (𝟙 X₁' ⊗ₘ (𝟙 X₁ ⊗ₘ e₂)) ≫ (𝟙 X₁' ⊗ₘ runit X₁) ≫ f₁))) ⊗≫
          ((ℓ₁ ≫ ℓ₂ ≫ m₃) ⊗ₘ 𝟙 A) ◁ (assoc (X₁' ⊗ X₁) (V' ⊗ V) A ◁ ((𝟙 (X₁' ⊗ X₁) ⊗ₘ (assoc V' V A ≫ (𝟙 V' ⊗ₘ (𝟙 V ⊗ₘ g)) ≫ (𝟙 V' ⊗ₘ runit V))) ◁ evalGen f₁ e₂)) ⊗≫
          ((ℓ₁ ≫ ℓ₂ ≫ m₃) ⊗ₘ 𝟙 A) ◁ (assoc (X₁' ⊗ X₁) (V' ⊗ V) A ◁ (((𝟙 (X₁' ⊗ X₁) ⊗ₘ (assoc V' V A ≫ (𝟙 V' ⊗ₘ (𝟙 V ⊗ₘ g)) ≫ (𝟙 V' ⊗ₘ runit V))) ≫ (f₁ ⊗ₘ e₂)) ◁ unitorsAgreeIso.inv ≫ (tensorIdCompLeft f₁ (assoc V' V A ≫ (𝟙 V' ⊗ₘ (𝟙 V ⊗ₘ g)) ≫ (𝟙 V' ⊗ₘ runit V)) e₂).hom ▷ lunit (unitObj B))) ⊗≫ 𝟙 _ := by
        rw [ex5]; bicategory
    _ = 𝟙 _ ⊗≫ shiftCell ℓ₁ g ▷ (ℓ₂ ≫ m₃ ≫ (assoc X₁' X₁ (V' ⊗ V) ≫ (𝟙 X₁' ⊗ₘ (𝟙 X₁ ⊗ₘ e₂)) ≫ (𝟙 X₁' ⊗ₘ runit X₁) ≫ f₁)) ⊗≫ (ℓ₁ ⊗ₘ 𝟙 A) ◁ (shiftCell ℓ₂ g ▷ (m₃ ≫ (assoc X₁' X₁ (V' ⊗ V) ≫ (𝟙 X₁' ⊗ₘ (𝟙 X₁ ⊗ₘ e₂)) ≫ (𝟙 X₁' ⊗ₘ runit X₁) ≫ f₁))) ⊗≫ (ℓ₁ ⊗ₘ 𝟙 A) ◁ ((ℓ₂ ⊗ₘ 𝟙 A) ◁ (shiftCell m₃ g ▷ (assoc X₁' X₁ (V' ⊗ V) ≫ (𝟙 X₁' ⊗ₘ (𝟙 X₁ ⊗ₘ e₂)) ≫ (𝟙 X₁' ⊗ₘ runit X₁) ≫ f₁))) ⊗≫
          (tensorRightComp₃ ℓ₁ ℓ₂ m₃ A).hom ▷ ((assoc (X₁' ⊗ X₁) (V' ⊗ V) A ≫ (𝟙 (X₁' ⊗ X₁) ⊗ₘ (𝟙 (V' ⊗ V) ⊗ₘ g)) ≫ (𝟙 (X₁' ⊗ X₁) ⊗ₘ runit (V' ⊗ V))) ≫ (assoc X₁' X₁ (V' ⊗ V) ≫ (𝟙 X₁' ⊗ₘ (𝟙 X₁ ⊗ₘ e₂)) ≫ (𝟙 X₁' ⊗ₘ runit X₁) ≫ f₁)) ⊗≫
          ((ℓ₁ ≫ ℓ₂ ≫ m₃) ⊗ₘ 𝟙 A) ◁ (assoc (X₁' ⊗ X₁) (V' ⊗ V) A ◁ (((tensorLeftComp (X₁' ⊗ X₁) (𝟙 (V' ⊗ V) ⊗ₘ g) (runit (V' ⊗ V))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (X₁' ⊗ X₁)) ×ₘ (evalWindow V' V g).hom)) ▷ (assoc X₁' X₁ (V' ⊗ V) ≫ (𝟙 X₁' ⊗ₘ (𝟙 X₁ ⊗ₘ e₂)) ≫ (𝟙 X₁' ⊗ₘ runit X₁) ≫ f₁))) ⊗≫
          ((ℓ₁ ≫ ℓ₂ ≫ m₃) ⊗ₘ 𝟙 A) ◁ (assoc (X₁' ⊗ X₁) (V' ⊗ V) A ◁ ((𝟙 (X₁' ⊗ X₁) ⊗ₘ (assoc V' V A ≫ (𝟙 V' ⊗ₘ (𝟙 V ⊗ₘ g)) ≫ (𝟙 V' ⊗ₘ runit V))) ◁ evalGen f₁ e₂ ⊗≫ (tensorIdCompLeft f₁ (assoc V' V A ≫ (𝟙 V' ⊗ₘ (𝟙 V ⊗ₘ g)) ≫ (𝟙 V' ⊗ₘ runit V)) e₂).hom ▷ runit (unitObj B) ⊗≫ 𝟙 _ : (𝟙 (X₁' ⊗ X₁) ⊗ₘ (assoc V' V A ≫ (𝟙 V' ⊗ₘ (𝟙 V ⊗ₘ g)) ≫ (𝟙 V' ⊗ₘ runit V))) ≫ assoc X₁' X₁ (V' ⊗ V) ≫ (𝟙 X₁' ⊗ₘ (𝟙 X₁ ⊗ₘ e₂)) ≫ (𝟙 X₁' ⊗ₘ runit X₁) ≫ f₁ ⟶ (f₁ ⊗ₘ ((assoc V' V A ≫ (𝟙 V' ⊗ₘ (𝟙 V ⊗ₘ g)) ≫ (𝟙 V' ⊗ₘ runit V)) ≫ e₂)) ≫ runit (unitObj B))) ⊗≫
          ((ℓ₁ ≫ ℓ₂ ≫ m₃) ⊗ₘ 𝟙 A) ◁ (assoc (X₁' ⊗ X₁) (V' ⊗ V) A ◁ ((f₁ ⊗ₘ ((assoc V' V A ≫ (𝟙 V' ⊗ₘ (𝟙 V ⊗ₘ g)) ≫ (𝟙 V' ⊗ₘ runit V)) ≫ e₂)) ◁ unitorsAgreeIso.inv)) ⊗≫ 𝟙 _ := by
        rw [ex6]; bicategory
    _ = _ := by
        rw [evalGen_comp_slot_inv]; bicategory


/-- **The bottom's evaluation core, third step (EV1).** The `(X₁', X₁)`-evaluation of the slot `W₂ ⊙ e₂`, `υ⁻¹`, then `f₁ ⊗ (the (V', V)-evaluation
of g ; υ⁻¹)` and `compTensorLeftId⁻¹`, equals: the `(V', V)`-evaluation of `g` inside `U_{X₁'} ⊗ (U_{X₁} ⊗ (−))` first (`evalGen_natural_slot`,
with `υ⁻¹` exchanged past the two `f₁ ⊗ (−)` cells), then the `(X₁', X₁)`-evaluation of `(e₂ ⊗ g) ⊙ L_I`, `υ⁻¹`, `compTensorLeftId⁻¹`: the top
route's normal form N3 at its tail. -/
theorem evalGen_three_letters_core₃ :
    (evalGen f₁ ((assoc V' V A ≫ (𝟙 V' ⊗ₘ (𝟙 V ⊗ₘ g)) ≫ (𝟙 V' ⊗ₘ runit V)) ≫ e₂) ⊗≫ (f₁ ⊗ₘ ((assoc V' V A ≫ (𝟙 V' ⊗ₘ (𝟙 V ⊗ₘ g)) ≫ (𝟙 V' ⊗ₘ runit V)) ≫ e₂)) ◁ unitorsAgreeIso.inv ⊗≫
      ((tensorFun B).map₂ (𝟙 f₁ ×ₘ ((α_ _ _ _).hom ≫ assoc V' V A ◁ (α_ _ _ _).hom ≫ evalGen e₂ g)) : f₁ ⊗ₘ ((assoc V' V A ≫ (𝟙 V' ⊗ₘ (𝟙 V ⊗ₘ g)) ≫ (𝟙 V' ⊗ₘ runit V)) ≫ e₂) ⟶ f₁ ⊗ₘ ((e₂ ⊗ₘ g) ≫ runit (unitObj B))) ▷ lunit (unitObj B) ⊗≫ ((tensorFun B).map₂ (𝟙 f₁ ×ₘ ((e₂ ⊗ₘ g) ◁ unitorsAgreeIso.inv)) : f₁ ⊗ₘ ((e₂ ⊗ₘ g) ≫ runit (unitObj B)) ⟶ f₁ ⊗ₘ ((e₂ ⊗ₘ g) ≫ lunit (unitObj B))) ▷ lunit (unitObj B) ⊗≫ (compTensorLeftId f₁ (e₂ ⊗ₘ g) (lunit (unitObj B))).inv ▷ lunit (unitObj B) ⊗≫ 𝟙 _ :
      assoc X₁' X₁ ((V' ⊗ V) ⊗ A) ≫ (𝟙 X₁' ⊗ₘ (𝟙 X₁ ⊗ₘ ((assoc V' V A ≫ (𝟙 V' ⊗ₘ (𝟙 V ⊗ₘ g)) ≫ (𝟙 V' ⊗ₘ runit V)) ≫ e₂))) ≫ (𝟙 X₁' ⊗ₘ runit X₁) ≫ f₁ ⟶ (f₁ ⊗ₘ (e₂ ⊗ₘ g)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)) =
    𝟙 _ ⊗≫ assoc X₁' X₁ ((V' ⊗ V) ⊗ A) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 X₁') ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 X₁) ×ₘ (((α_ _ _ _).hom ≫ assoc V' V A ◁ (α_ _ _ _).hom ≫ evalGen e₂ g) ≫ (e₂ ⊗ₘ g) ◁ unitorsAgreeIso.inv : (assoc V' V A ≫ (𝟙 V' ⊗ₘ (𝟙 V ⊗ₘ g)) ≫ (𝟙 V' ⊗ₘ runit V)) ≫ e₂ ⟶ ((e₂ ⊗ₘ g) ≫ lunit (unitObj B))))) ▷ ((𝟙 X₁' ⊗ₘ runit X₁) ≫ f₁)) ⊗≫ evalGen f₁ ((e₂ ⊗ₘ g) ≫ lunit (unitObj B)) ⊗≫
      (f₁ ⊗ₘ ((e₂ ⊗ₘ g) ≫ lunit (unitObj B))) ◁ unitorsAgreeIso.inv ⊗≫ (compTensorLeftId f₁ (e₂ ⊗ₘ g) (lunit (unitObj B))).inv ▷ lunit (unitObj B) ⊗≫ 𝟙 _ := by
  have ex1 := whisker_exchange ((tensorFun B).map₂ (𝟙 f₁ ×ₘ ((α_ _ _ _).hom ≫ assoc V' V A ◁ (α_ _ _ _).hom ≫ evalGen e₂ g)) : f₁ ⊗ₘ ((assoc V' V A ≫ (𝟙 V' ⊗ₘ (𝟙 V ⊗ₘ g)) ≫ (𝟙 V' ⊗ₘ runit V)) ≫ e₂) ⟶ f₁ ⊗ₘ ((e₂ ⊗ₘ g) ≫ runit (unitObj B))) (unitorsAgreeIso (B := B)).inv
  have ex2 := whisker_exchange ((tensorFun B).map₂ (𝟙 f₁ ×ₘ ((e₂ ⊗ₘ g) ◁ unitorsAgreeIso.inv)) : f₁ ⊗ₘ ((e₂ ⊗ₘ g) ≫ runit (unitObj B)) ⟶ f₁ ⊗ₘ ((e₂ ⊗ₘ g) ≫ lunit (unitObj B))) (unitorsAgreeIso (B := B)).inv
  have hn := evalGen_natural_slot f₁ (((α_ _ _ _).hom ≫ assoc V' V A ◁ (α_ _ _ _).hom ≫ evalGen e₂ g) ≫ (e₂ ⊗ₘ g) ◁ unitorsAgreeIso.inv : (assoc V' V A ≫ (𝟙 V' ⊗ₘ (𝟙 V ⊗ₘ g)) ≫ (𝟙 V' ⊗ₘ runit V)) ≫ e₂ ⟶ ((e₂ ⊗ₘ g) ≫ lunit (unitObj B)))
  calc _ = 𝟙 _ ⊗≫ evalGen f₁ ((assoc V' V A ≫ (𝟙 V' ⊗ₘ (𝟙 V ⊗ₘ g)) ≫ (𝟙 V' ⊗ₘ runit V)) ≫ e₂) ⊗≫ ((f₁ ⊗ₘ ((assoc V' V A ≫ (𝟙 V' ⊗ₘ (𝟙 V ⊗ₘ g)) ≫ (𝟙 V' ⊗ₘ runit V)) ≫ e₂)) ◁ unitorsAgreeIso.inv ≫ ((tensorFun B).map₂ (𝟙 f₁ ×ₘ ((α_ _ _ _).hom ≫ assoc V' V A ◁ (α_ _ _ _).hom ≫ evalGen e₂ g)) : f₁ ⊗ₘ ((assoc V' V A ≫ (𝟙 V' ⊗ₘ (𝟙 V ⊗ₘ g)) ≫ (𝟙 V' ⊗ₘ runit V)) ≫ e₂) ⟶ f₁ ⊗ₘ ((e₂ ⊗ₘ g) ≫ runit (unitObj B))) ▷ lunit (unitObj B)) ⊗≫
          ((tensorFun B).map₂ (𝟙 f₁ ×ₘ ((e₂ ⊗ₘ g) ◁ unitorsAgreeIso.inv)) : f₁ ⊗ₘ ((e₂ ⊗ₘ g) ≫ runit (unitObj B)) ⟶ f₁ ⊗ₘ ((e₂ ⊗ₘ g) ≫ lunit (unitObj B))) ▷ lunit (unitObj B) ⊗≫ (compTensorLeftId f₁ (e₂ ⊗ₘ g) (lunit (unitObj B))).inv ▷ lunit (unitObj B) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ evalGen f₁ ((assoc V' V A ≫ (𝟙 V' ⊗ₘ (𝟙 V ⊗ₘ g)) ≫ (𝟙 V' ⊗ₘ runit V)) ≫ e₂) ⊗≫ ((tensorFun B).map₂ (𝟙 f₁ ×ₘ ((α_ _ _ _).hom ≫ assoc V' V A ◁ (α_ _ _ _).hom ≫ evalGen e₂ g)) : f₁ ⊗ₘ ((assoc V' V A ≫ (𝟙 V' ⊗ₘ (𝟙 V ⊗ₘ g)) ≫ (𝟙 V' ⊗ₘ runit V)) ≫ e₂) ⟶ f₁ ⊗ₘ ((e₂ ⊗ₘ g) ≫ runit (unitObj B))) ▷ runit (unitObj B) ⊗≫
          ((f₁ ⊗ₘ ((e₂ ⊗ₘ g) ≫ runit (unitObj B))) ◁ unitorsAgreeIso.inv ≫ ((tensorFun B).map₂ (𝟙 f₁ ×ₘ ((e₂ ⊗ₘ g) ◁ unitorsAgreeIso.inv)) : f₁ ⊗ₘ ((e₂ ⊗ₘ g) ≫ runit (unitObj B)) ⟶ f₁ ⊗ₘ ((e₂ ⊗ₘ g) ≫ lunit (unitObj B))) ▷ lunit (unitObj B)) ⊗≫
          (compTensorLeftId f₁ (e₂ ⊗ₘ g) (lunit (unitObj B))).inv ▷ lunit (unitObj B) ⊗≫ 𝟙 _ := by
        rw [ex1]; bicategory
    _ = 𝟙 _ ⊗≫ (evalGen f₁ ((assoc V' V A ≫ (𝟙 V' ⊗ₘ (𝟙 V ⊗ₘ g)) ≫ (𝟙 V' ⊗ₘ runit V)) ≫ e₂) ≫ (((tensorFun B).map₂ (𝟙 f₁ ×ₘ ((α_ _ _ _).hom ≫ assoc V' V A ◁ (α_ _ _ _).hom ≫ evalGen e₂ g)) : f₁ ⊗ₘ ((assoc V' V A ≫ (𝟙 V' ⊗ₘ (𝟙 V ⊗ₘ g)) ≫ (𝟙 V' ⊗ₘ runit V)) ≫ e₂) ⟶ f₁ ⊗ₘ ((e₂ ⊗ₘ g) ≫ runit (unitObj B))) ≫ ((tensorFun B).map₂ (𝟙 f₁ ×ₘ ((e₂ ⊗ₘ g) ◁ unitorsAgreeIso.inv)) : f₁ ⊗ₘ ((e₂ ⊗ₘ g) ≫ runit (unitObj B)) ⟶ f₁ ⊗ₘ ((e₂ ⊗ₘ g) ≫ lunit (unitObj B)))) ▷ runit (unitObj B)) ⊗≫
          (f₁ ⊗ₘ ((e₂ ⊗ₘ g) ≫ lunit (unitObj B))) ◁ unitorsAgreeIso.inv ⊗≫ (compTensorLeftId f₁ (e₂ ⊗ₘ g) (lunit (unitObj B))).inv ▷ lunit (unitObj B) ⊗≫ 𝟙 _ := by
        rw [ex2]; bicategory
    _ = _ := by
        rw [← map₂_fst_id_comp, ← hn]; bicategory

end Core₂

end Cattrace.MonoidalBicategory
