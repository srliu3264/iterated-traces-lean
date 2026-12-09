import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenMirrorShift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenMirrorTensorEvaluator
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotCellsComp3

/-!
# The bottom route's evaluation core, generic: three structural letters peeled off the evaluator, then (G4)

For the evaluation link (`EVAL_LINK_PLAN.md` §5e, step (f), bottom). After (d3) the bottom side reads, under `(U_{R'} ⊗ ρ) ⊙ shiftTailBot`,
`evalGenMirror (ℓ₁ ⊙ ℓ₂ ⊙ ℓ₃ ⊙ (e₁ ⊗ e₂) ⊙ L_I) g`, `υ⁻¹`, B1's three splits `tensorIdCompLeft⁻¹` and `compTensorLeftId⁻¹`, the merge
`tensorLeftComp₃ ℓ₁ ℓ₂ ℓ₃`, and `evalTail` (= `runitUnitMerge`, `assocInvNat e₁ e₂ g`). Here, generically in the letters: the evaluator's three
letters are peeled by et's `evalGen_comp_evaluator_shift_mirror` (each leaving `shiftCellMirror ℓ g ▷ _` and the merge `tensorIdCompLeft`), the three
merges cancel B1's three splits across `υ⁻¹` (`tensorIdCompRight_upsilon_cancel_mirror`), `tensorLeftComp₃` is exchanged past the evaluation, and
`evalGenMirror ((e₁ ⊗ e₂) ⊙ L_I) g` with its tail is (G4) `evalGen_tensor_evaluator_mirror`: `e₁ ⊗ (the (V', V)-evaluation of g)`. The result
`evalGen_three_letters_core_mirror` is what `EvalLinkPostBotEval` reads at `ℓ₁ ℓ₂ ℓ₃ = L3P`, `e₁ e₂ g = E'_R E'_P E'_S`.
Binder `MonoidalBicategoryWeak`. G2 hand rightB, 2026-11-14.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The merge `tensorIdCompLeft g ℓ u` of a peeled letter meets its split across `υ⁻¹` (which acts on the other factor): they cancel,
leaving `υ⁻¹` under `ℓ ⊗ U_A`. -/
theorem tensorIdCompRight_upsilon_cancel_mirror {X' X Y' Y A : B} (ℓ : X ⊗ X' ⟶ Y ⊗ Y') (u : Y ⊗ Y' ⟶ unitObj B) (g : A ⟶ unitObj B) :
    (tensorIdCompLeft g ℓ u).hom ▷ lunit (unitObj B) ≫ (g ⊗ₘ (ℓ ≫ u)) ◁ unitorsAgreeIso.hom ≫
        (tensorIdCompLeft g ℓ u).inv ▷ runit (unitObj B) =
      (α_ (𝟙 A ⊗ₘ ℓ) (g ⊗ₘ u) (lunit (unitObj B))).hom ≫ (𝟙 A ⊗ₘ ℓ) ◁ ((g ⊗ₘ u) ◁ unitorsAgreeIso.hom) ≫
        (α_ (𝟙 A ⊗ₘ ℓ) (g ⊗ₘ u) (runit (unitObj B))).inv := by
  have h := whisker_exchange (tensorIdCompLeft g ℓ u).hom (unitorsAgreeIso (B := B)).hom
  rw [← Category.assoc, ← h, Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id,
    comp_whiskerLeft]

variable {X' X Y' Y Z' Z Q V' V A : B} (ℓ₁ : X ⊗ X' ⟶ Y ⊗ Y') (ℓ₂ : Y ⊗ Y' ⟶ Z ⊗ Z') (ℓ₃ : Z ⊗ Z' ⟶ (V ⊗ V') ⊗ Q)
  (e₁ : Q ⟶ unitObj B) (e₂ : V ⊗ V' ⟶ unitObj B) (g : A ⟶ unitObj B)

set_option maxHeartbeats 1600000 in
/-- **The bottom's evaluation core.** `evalGenMirror` at the evaluator `ℓ₁ ⊙ ℓ₂ ⊙ ℓ₃ ⊙ (e₁ ⊗ e₂) ⊙ L_I`, then `υ⁻¹`, B1's three splits and
`compTensorLeftId⁻¹`, the merge `tensorLeftComp₃ ℓ₁ ℓ₂ ℓ₃`, `runitUnitMerge` and `assocInvNat e₁ e₂ g` (the two cells of `evalTail`), equals:
the three carrying cells `shiftCellMirror ℓᵢ g` of the letters, the merge `tensorLeftComp₃` in front of the window, and under
`(ℓ₁ ⊙ ℓ₂ ⊙ ℓ₃) ⊗ U_A` the right-hand side of (G4): the window of `(V', V)` opened inside `U_Q ⊗ (−)`, `tensorIdCompRight`, `e₁ ⊗ (evalGenMirror e₂ g ; υ⁻¹)`,
`compTensorRightId⁻¹`. -/
theorem evalGen_three_letters_core_mirror :
    (evalGenMirror (ℓ₁ ≫ ℓ₂ ≫ ℓ₃ ≫ (e₂ ⊗ₘ e₁) ≫ runit (unitObj B)) g ⊗≫
      (g ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ ℓ₃ ≫ (e₂ ⊗ₘ e₁) ≫ runit (unitObj B))) ◁ unitorsAgreeIso.hom ⊗≫
      ((tensorIdCompLeft g ℓ₁ (ℓ₂ ≫ ℓ₃ ≫ (e₂ ⊗ₘ e₁) ≫ runit (unitObj B))).inv ≫
        (𝟙 A ⊗ₘ ℓ₁) ◁ ((tensorIdCompLeft g ℓ₂ (ℓ₃ ≫ (e₂ ⊗ₘ e₁) ≫ runit (unitObj B))).inv ≫
          (𝟙 A ⊗ₘ ℓ₂) ◁ ((tensorIdCompLeft g ℓ₃ ((e₂ ⊗ₘ e₁) ≫ runit (unitObj B))).inv ≫
            (𝟙 A ⊗ₘ ℓ₃) ◁ (compTensorLeftId g (e₂ ⊗ₘ e₁) (runit (unitObj B))).inv))) ▷ runit (unitObj B) ⊗≫
      (tensorLeftComp₃ A ℓ₁ ℓ₂ ℓ₃).hom ▷ ((g ⊗ₘ (e₂ ⊗ₘ e₁)) ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ≫ runit (unitObj B)) ⊗≫
      (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ ℓ₃)) ◁ ((g ⊗ₘ (e₂ ⊗ₘ e₁)) ◁ runitUnitMerge.hom) ⊗≫
      (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ ℓ₃)) ◁ ((assocInvNat g e₂ e₁).hom ▷ ((runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ⊗≫ 𝟙 _ :
      assocInv A X X' ≫ ((g ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ (lunit X ⊗ₘ 𝟙 X') ≫ ℓ₁ ≫ ℓ₂ ≫ ℓ₃ ≫ (e₂ ⊗ₘ e₁) ≫ runit (unitObj B) ⟶
        (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ ℓ₃)) ≫ assocInv A (V ⊗ V') Q ≫ ((g ⊗ₘ e₂) ⊗ₘ e₁) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)) =
    𝟙 _ ⊗≫
      shiftCellMirror ℓ₁ g ▷ (ℓ₂ ≫ ℓ₃ ≫ (e₂ ⊗ₘ e₁) ≫ runit (unitObj B)) ⊗≫
      (𝟙 A ⊗ₘ ℓ₁) ◁ (shiftCellMirror ℓ₂ g ▷ (ℓ₃ ≫ (e₂ ⊗ₘ e₁) ≫ runit (unitObj B))) ⊗≫
      (𝟙 A ⊗ₘ ℓ₁) ◁ ((𝟙 A ⊗ₘ ℓ₂) ◁ (shiftCellMirror ℓ₃ g ▷ ((e₂ ⊗ₘ e₁) ≫ runit (unitObj B)))) ⊗≫
      (tensorLeftComp₃ A ℓ₁ ℓ₂ ℓ₃).hom ▷
        (assocInv A (V ⊗ V') Q ≫ ((g ⊗ₘ 𝟙 (V ⊗ V')) ⊗ₘ 𝟙 Q) ≫ (lunit (V ⊗ V') ⊗ₘ 𝟙 Q) ≫ (e₂ ⊗ₘ e₁) ≫ runit (unitObj B)) ⊗≫
      (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ ℓ₃)) ◁ (assocInv A (V ⊗ V') Q ◁ (((tensorRightComp (g ⊗ₘ 𝟙 (V ⊗ V')) (lunit (V ⊗ V')) Q).hom ≫
          (tensorFun B).map₂ ((evalWindowMirror V' V g).hom ×ₘ 𝟙 (𝟙 Q))) ▷ ((e₂ ⊗ₘ e₁) ≫ runit (unitObj B)))) ⊗≫
      (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ ℓ₃)) ◁ (assocInv A (V ⊗ V') Q ◁
        ((tensorIdCompRight e₁ (assocInv A V V' ≫ ((g ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 V') ≫ (lunit V ⊗ₘ 𝟙 V')) e₂).hom ▷ runit (unitObj B))) ⊗≫
      (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ ℓ₃)) ◁ (assocInv A (V ⊗ V') Q ◁ (((tensorFun B).map₂ (((α_ _ _ _).hom ≫ assocInv A V V' ◁ (α_ _ _ _).hom ≫ evalGenMirror e₂ g) ×ₘ 𝟙 e₁) :
          ((assocInv A V V' ≫ ((g ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 V') ≫ (lunit V ⊗ₘ 𝟙 V')) ≫ e₂) ⊗ₘ 
          e₁ ⟶
            ((g ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗ₘ 
            e₁) ▷ runit (unitObj B))) ⊗≫
      (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ ℓ₃)) ◁ (assocInv A (V ⊗ V') Q ◁ (((tensorFun B).map₂ (((g ⊗ₘ e₂) ◁ unitorsAgreeIso.hom) ×ₘ 𝟙 e₁) :
          ((g ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗ₘ 
          e₁ ⟶ ((g ⊗ₘ e₂) ≫ runit (unitObj B)) ⊗ₘ e₁) ▷ runit (unitObj B))) ⊗≫
      (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ ℓ₃)) ◁ (assocInv A (V ⊗ V') Q ◁ ((compTensorRightId e₁ (g ⊗ₘ e₂) (runit (unitObj B))).inv ▷ runit (unitObj B))) ⊗≫
      𝟙 _ := by
  rw [evalGen_comp_evaluator_shift_mirror ℓ₁, evalGen_comp_evaluator_shift_mirror ℓ₂, evalGen_comp_evaluator_shift_mirror ℓ₃]
  have ex : ((𝟙 A ⊗ₘ ℓ₁) ≫ (𝟙 A ⊗ₘ ℓ₂) ≫ (𝟙 A ⊗ₘ ℓ₃)) ◁ (evalGenMirror ((e₂ ⊗ₘ e₁) ≫ runit (unitObj B)) g ⊗≫ (g ⊗ₘ ((e₂ ⊗ₘ e₁) ≫ runit (unitObj B))) ◁ unitorsAgreeIso.hom ⊗≫ (compTensorLeftId g (e₂ ⊗ₘ e₁) (runit (unitObj B))).inv ▷ runit (unitObj B) ⊗≫ 𝟙 _ : assocInv A (V ⊗ V') Q ≫ ((g ⊗ₘ 𝟙 (V ⊗ V')) ⊗ₘ 𝟙 Q) ≫ (lunit (V ⊗ V') ⊗ₘ 𝟙 Q) ≫ (e₂ ⊗ₘ e₁) ≫ runit (unitObj B) ⟶ (g ⊗ₘ (e₂ ⊗ₘ e₁)) ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ≫ runit (unitObj B)) ≫ (tensorLeftComp₃ A ℓ₁ ℓ₂ ℓ₃).hom ▷ ((g ⊗ₘ (e₂ ⊗ₘ e₁)) ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ≫ runit (unitObj B)) =
      (tensorLeftComp₃ A ℓ₁ ℓ₂ ℓ₃).hom ▷ (assocInv A (V ⊗ V') Q ≫ ((g ⊗ₘ 𝟙 (V ⊗ V')) ⊗ₘ 𝟙 Q) ≫ (lunit (V ⊗ V') ⊗ₘ 𝟙 Q) ≫ (e₂ ⊗ₘ e₁) ≫ runit (unitObj B)) ≫ (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ ℓ₃)) ◁ (evalGenMirror ((e₂ ⊗ₘ e₁) ≫ runit (unitObj B)) g ⊗≫ (g ⊗ₘ ((e₂ ⊗ₘ e₁) ≫ runit (unitObj B))) ◁ unitorsAgreeIso.hom ⊗≫ (compTensorLeftId g (e₂ ⊗ₘ e₁) (runit (unitObj B))).inv ▷ runit (unitObj B) ⊗≫ 𝟙 _ : assocInv A (V ⊗ V') Q ≫ ((g ⊗ₘ 𝟙 (V ⊗ V')) ⊗ₘ 𝟙 Q) ≫ (lunit (V ⊗ V') ⊗ₘ 𝟙 Q) ≫ (e₂ ⊗ₘ e₁) ≫ runit (unitObj B) ⟶ (g ⊗ₘ (e₂ ⊗ₘ e₁)) ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ≫ runit (unitObj B)) :=
    whisker_exchange _ _
  calc _ = 𝟙 _ ⊗≫ shiftCellMirror ℓ₁ g ▷ (ℓ₂ ≫ ℓ₃ ≫ (e₂ ⊗ₘ e₁) ≫ runit (unitObj B)) ⊗≫ (𝟙 A ⊗ₘ ℓ₁) ◁ (shiftCellMirror ℓ₂ g ▷ (ℓ₃ ≫ (e₂ ⊗ₘ e₁) ≫ runit (unitObj B))) ⊗≫ (𝟙 A ⊗ₘ ℓ₁) ◁ ((𝟙 A ⊗ₘ ℓ₂) ◁ (shiftCellMirror ℓ₃ g ▷ ((e₂ ⊗ₘ e₁) ≫ runit (unitObj B)))) ⊗≫ (𝟙 A ⊗ₘ ℓ₁) ◁ ((𝟙 A ⊗ₘ ℓ₂) ◁ ((𝟙 A ⊗ₘ ℓ₃) ◁ evalGenMirror ((e₂ ⊗ₘ e₁) ≫ runit (unitObj B)) g)) ⊗≫
          (𝟙 A ⊗ₘ ℓ₁) ◁ ((𝟙 A ⊗ₘ ℓ₂) ◁ ((tensorIdCompLeft g ℓ₃ ((e₂ ⊗ₘ e₁) ≫ runit (unitObj B))).hom ▷ lunit (unitObj B))) ⊗≫ (𝟙 A ⊗ₘ ℓ₁) ◁ ((tensorIdCompLeft g ℓ₂ (ℓ₃ ≫ (e₂ ⊗ₘ e₁) ≫ runit (unitObj B))).hom ▷ lunit (unitObj B)) ⊗≫
          ((tensorIdCompLeft g ℓ₁ (ℓ₂ ≫ ℓ₃ ≫ (e₂ ⊗ₘ e₁) ≫ runit (unitObj B))).hom ▷ lunit (unitObj B) ≫ (g ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ ℓ₃ ≫ (e₂ ⊗ₘ e₁) ≫ runit (unitObj B))) ◁ unitorsAgreeIso.hom ≫ (tensorIdCompLeft g ℓ₁ (ℓ₂ ≫ ℓ₃ ≫ (e₂ ⊗ₘ e₁) ≫ runit (unitObj B))).inv ▷ runit (unitObj B)) ⊗≫
          (𝟙 A ⊗ₘ ℓ₁) ◁ ((tensorIdCompLeft g ℓ₂ (ℓ₃ ≫ (e₂ ⊗ₘ e₁) ≫ runit (unitObj B))).inv ▷ runit (unitObj B)) ⊗≫ (𝟙 A ⊗ₘ ℓ₁) ◁ ((𝟙 A ⊗ₘ ℓ₂) ◁ ((tensorIdCompLeft g ℓ₃ ((e₂ ⊗ₘ e₁) ≫ runit (unitObj B))).inv ▷ runit (unitObj B))) ⊗≫ (𝟙 A ⊗ₘ ℓ₁) ◁ ((𝟙 A ⊗ₘ ℓ₂) ◁ ((𝟙 A ⊗ₘ ℓ₃) ◁ ((compTensorLeftId g (e₂ ⊗ₘ e₁) (runit (unitObj B))).inv ▷ runit (unitObj B)))) ⊗≫
          (tensorLeftComp₃ A ℓ₁ ℓ₂ ℓ₃).hom ▷ ((g ⊗ₘ (e₂ ⊗ₘ e₁)) ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ≫ runit (unitObj B)) ⊗≫ (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ ℓ₃)) ◁ ((g ⊗ₘ (e₂ ⊗ₘ e₁)) ◁ runitUnitMerge.hom) ⊗≫ (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ ℓ₃)) ◁ ((assocInvNat g e₂ e₁).hom ▷ ((runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ shiftCellMirror ℓ₁ g ▷ (ℓ₂ ≫ ℓ₃ ≫ (e₂ ⊗ₘ e₁) ≫ runit (unitObj B)) ⊗≫ (𝟙 A ⊗ₘ ℓ₁) ◁ (shiftCellMirror ℓ₂ g ▷ (ℓ₃ ≫ (e₂ ⊗ₘ e₁) ≫ runit (unitObj B))) ⊗≫ (𝟙 A ⊗ₘ ℓ₁) ◁ ((𝟙 A ⊗ₘ ℓ₂) ◁ (shiftCellMirror ℓ₃ g ▷ ((e₂ ⊗ₘ e₁) ≫ runit (unitObj B)))) ⊗≫ (𝟙 A ⊗ₘ ℓ₁) ◁ ((𝟙 A ⊗ₘ ℓ₂) ◁ ((𝟙 A ⊗ₘ ℓ₃) ◁ evalGenMirror ((e₂ ⊗ₘ e₁) ≫ runit (unitObj B)) g)) ⊗≫
          (𝟙 A ⊗ₘ ℓ₁) ◁ ((𝟙 A ⊗ₘ ℓ₂) ◁ ((tensorIdCompLeft g ℓ₃ ((e₂ ⊗ₘ e₁) ≫ runit (unitObj B))).hom ▷ lunit (unitObj B))) ⊗≫
          (𝟙 A ⊗ₘ ℓ₁) ◁ ((tensorIdCompLeft g ℓ₂ (ℓ₃ ≫ (e₂ ⊗ₘ e₁) ≫ runit (unitObj B))).hom ▷ lunit (unitObj B) ≫ (g ⊗ₘ (ℓ₂ ≫ ℓ₃ ≫ (e₂ ⊗ₘ e₁) ≫ runit (unitObj B))) ◁ unitorsAgreeIso.hom ≫ (tensorIdCompLeft g ℓ₂ (ℓ₃ ≫ (e₂ ⊗ₘ e₁) ≫ runit (unitObj B))).inv ▷ runit (unitObj B)) ⊗≫
          (𝟙 A ⊗ₘ ℓ₁) ◁ ((𝟙 A ⊗ₘ ℓ₂) ◁ ((tensorIdCompLeft g ℓ₃ ((e₂ ⊗ₘ e₁) ≫ runit (unitObj B))).inv ▷ runit (unitObj B))) ⊗≫ (𝟙 A ⊗ₘ ℓ₁) ◁ ((𝟙 A ⊗ₘ ℓ₂) ◁ ((𝟙 A ⊗ₘ ℓ₃) ◁ ((compTensorLeftId g (e₂ ⊗ₘ e₁) (runit (unitObj B))).inv ▷ runit (unitObj B)))) ⊗≫
          (tensorLeftComp₃ A ℓ₁ ℓ₂ ℓ₃).hom ▷ ((g ⊗ₘ (e₂ ⊗ₘ e₁)) ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ≫ runit (unitObj B)) ⊗≫ (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ ℓ₃)) ◁ ((g ⊗ₘ (e₂ ⊗ₘ e₁)) ◁ runitUnitMerge.hom) ⊗≫ (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ ℓ₃)) ◁ ((assocInvNat g e₂ e₁).hom ▷ ((runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ⊗≫ 𝟙 _ := by
        rw [tensorIdCompRight_upsilon_cancel_mirror ℓ₁ (ℓ₂ ≫ ℓ₃ ≫ (e₂ ⊗ₘ e₁) ≫ runit (unitObj B)) g]; bicategory
    _ = 𝟙 _ ⊗≫ shiftCellMirror ℓ₁ g ▷ (ℓ₂ ≫ ℓ₃ ≫ (e₂ ⊗ₘ e₁) ≫ runit (unitObj B)) ⊗≫ (𝟙 A ⊗ₘ ℓ₁) ◁ (shiftCellMirror ℓ₂ g ▷ (ℓ₃ ≫ (e₂ ⊗ₘ e₁) ≫ runit (unitObj B))) ⊗≫ (𝟙 A ⊗ₘ ℓ₁) ◁ ((𝟙 A ⊗ₘ ℓ₂) ◁ (shiftCellMirror ℓ₃ g ▷ ((e₂ ⊗ₘ e₁) ≫ runit (unitObj B)))) ⊗≫ (𝟙 A ⊗ₘ ℓ₁) ◁ ((𝟙 A ⊗ₘ ℓ₂) ◁ ((𝟙 A ⊗ₘ ℓ₃) ◁ evalGenMirror ((e₂ ⊗ₘ e₁) ≫ runit (unitObj B)) g)) ⊗≫
          (𝟙 A ⊗ₘ ℓ₁) ◁ ((𝟙 A ⊗ₘ ℓ₂) ◁ ((tensorIdCompLeft g ℓ₃ ((e₂ ⊗ₘ e₁) ≫ runit (unitObj B))).hom ▷ lunit (unitObj B) ≫ (g ⊗ₘ (ℓ₃ ≫ (e₂ ⊗ₘ e₁) ≫ runit (unitObj B))) ◁ unitorsAgreeIso.hom ≫ (tensorIdCompLeft g ℓ₃ ((e₂ ⊗ₘ e₁) ≫ runit (unitObj B))).inv ▷ runit (unitObj B))) ⊗≫
          (𝟙 A ⊗ₘ ℓ₁) ◁ ((𝟙 A ⊗ₘ ℓ₂) ◁ ((𝟙 A ⊗ₘ ℓ₃) ◁ ((compTensorLeftId g (e₂ ⊗ₘ e₁) (runit (unitObj B))).inv ▷ runit (unitObj B)))) ⊗≫
          (tensorLeftComp₃ A ℓ₁ ℓ₂ ℓ₃).hom ▷ ((g ⊗ₘ (e₂ ⊗ₘ e₁)) ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ≫ runit (unitObj B)) ⊗≫ (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ ℓ₃)) ◁ ((g ⊗ₘ (e₂ ⊗ₘ e₁)) ◁ runitUnitMerge.hom) ⊗≫ (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ ℓ₃)) ◁ ((assocInvNat g e₂ e₁).hom ▷ ((runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ⊗≫ 𝟙 _ := by
        rw [tensorIdCompRight_upsilon_cancel_mirror ℓ₂ (ℓ₃ ≫ (e₂ ⊗ₘ e₁) ≫ runit (unitObj B)) g]; bicategory
    _ = 𝟙 _ ⊗≫ shiftCellMirror ℓ₁ g ▷ (ℓ₂ ≫ ℓ₃ ≫ (e₂ ⊗ₘ e₁) ≫ runit (unitObj B)) ⊗≫ (𝟙 A ⊗ₘ ℓ₁) ◁ (shiftCellMirror ℓ₂ g ▷ (ℓ₃ ≫ (e₂ ⊗ₘ e₁) ≫ runit (unitObj B))) ⊗≫ (𝟙 A ⊗ₘ ℓ₁) ◁ ((𝟙 A ⊗ₘ ℓ₂) ◁ (shiftCellMirror ℓ₃ g ▷ ((e₂ ⊗ₘ e₁) ≫ runit (unitObj B)))) ⊗≫
          (((𝟙 A ⊗ₘ ℓ₁) ≫ (𝟙 A ⊗ₘ ℓ₂) ≫ (𝟙 A ⊗ₘ ℓ₃)) ◁ (evalGenMirror ((e₂ ⊗ₘ e₁) ≫ runit (unitObj B)) g ⊗≫ (g ⊗ₘ ((e₂ ⊗ₘ e₁) ≫ runit (unitObj B))) ◁ unitorsAgreeIso.hom ⊗≫ (compTensorLeftId g (e₂ ⊗ₘ e₁) (runit (unitObj B))).inv ▷ runit (unitObj B) ⊗≫ 𝟙 _ : assocInv A (V ⊗ V') Q ≫ ((g ⊗ₘ 𝟙 (V ⊗ V')) ⊗ₘ 𝟙 Q) ≫ (lunit (V ⊗ V') ⊗ₘ 𝟙 Q) ≫ (e₂ ⊗ₘ e₁) ≫ runit (unitObj B) ⟶ (g ⊗ₘ (e₂ ⊗ₘ e₁)) ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ≫ runit (unitObj B)) ≫ (tensorLeftComp₃ A ℓ₁ ℓ₂ ℓ₃).hom ▷ ((g ⊗ₘ (e₂ ⊗ₘ e₁)) ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ≫ runit (unitObj B))) ⊗≫ (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ ℓ₃)) ◁ ((g ⊗ₘ (e₂ ⊗ₘ e₁)) ◁ runitUnitMerge.hom) ⊗≫ (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ ℓ₃)) ◁ ((assocInvNat g e₂ e₁).hom ▷ ((runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ⊗≫ 𝟙 _ := by
        rw [tensorIdCompRight_upsilon_cancel_mirror ℓ₃ ((e₂ ⊗ₘ e₁) ≫ runit (unitObj B)) g]; bicategory
    _ = 𝟙 _ ⊗≫ shiftCellMirror ℓ₁ g ▷ (ℓ₂ ≫ ℓ₃ ≫ (e₂ ⊗ₘ e₁) ≫ runit (unitObj B)) ⊗≫ (𝟙 A ⊗ₘ ℓ₁) ◁ (shiftCellMirror ℓ₂ g ▷ (ℓ₃ ≫ (e₂ ⊗ₘ e₁) ≫ runit (unitObj B))) ⊗≫ (𝟙 A ⊗ₘ ℓ₁) ◁ ((𝟙 A ⊗ₘ ℓ₂) ◁ (shiftCellMirror ℓ₃ g ▷ ((e₂ ⊗ₘ e₁) ≫ runit (unitObj B)))) ⊗≫ (tensorLeftComp₃ A ℓ₁ ℓ₂ ℓ₃).hom ▷ (assocInv A (V ⊗ V') Q ≫ ((g ⊗ₘ 𝟙 (V ⊗ V')) ⊗ₘ 𝟙 Q) ≫ (lunit (V ⊗ V') ⊗ₘ 𝟙 Q) ≫ (e₂ ⊗ₘ e₁) ≫ runit (unitObj B)) ⊗≫ (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ ℓ₃)) ◁ (evalGenMirror ((e₂ ⊗ₘ e₁) ≫ runit (unitObj B)) g ⊗≫ (g ⊗ₘ ((e₂ ⊗ₘ e₁) ≫ runit (unitObj B))) ◁ unitorsAgreeIso.hom ⊗≫ (compTensorLeftId g (e₂ ⊗ₘ e₁) (runit (unitObj B))).inv ▷ runit (unitObj B) ⊗≫ (g ⊗ₘ (e₂ ⊗ₘ e₁)) ◁ runitUnitMerge.hom ⊗≫ (assocInvNat g e₂ e₁).hom ▷ ((runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)) ⊗≫ 𝟙 _ : assocInv A (V ⊗ V') Q ≫ ((g ⊗ₘ 𝟙 (V ⊗ V')) ⊗ₘ 𝟙 Q) ≫ (lunit (V ⊗ V') ⊗ₘ 𝟙 Q) ≫ (e₂ ⊗ₘ e₁) ≫ runit (unitObj B) ⟶ assocInv A (V ⊗ V') Q ≫ ((g ⊗ₘ e₂) ⊗ₘ e₁) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)) ⊗≫ 𝟙 _ := by
        rw [ex]; bicategory
    _ = _ := by
        rw [evalGen_tensor_evaluator_mirror]; bicategory


/-- `evalGen_comp_slot_mirror` solved for its last two cells: the evaluation of `g₂` under the parked `U_{X'⊗X} ⊗ g₁` followed by the merge
`tensorIdCompRight` is `k6Gen⁻¹` (`g₁` back into the slot), the two tensorator merges, and the evaluation of `g₁ ⊙ g₂`. -/
theorem evalGen_comp_slot_inv_mirror {X' X T A A' : B} (u : X ⊗ X' ⟶ T) (g₁ : A ⟶ A') (g₂ : A' ⟶ unitObj B) :
    ((g₁ ⊗ₘ 𝟙 (X ⊗ X')) ◁ evalGenMirror u g₂ ⊗≫ (tensorIdCompRight u g₁ g₂).hom ▷ lunit T ⊗≫ 𝟙 _ :
      (g₁ ⊗ₘ 𝟙 (X ⊗ X')) ≫ assocInv A' X X' ≫ ((g₂ ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ (lunit X ⊗ₘ 𝟙 X') ≫ u ⟶ ((g₁ ≫ g₂) ⊗ₘ u) ≫ lunit T) =
    𝟙 _ ⊗≫ (k6Gen g₁ X X').inv ▷ (((g₂ ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ (lunit X ⊗ₘ 𝟙 X') ≫ u) ⊗≫
      assocInv A X X' ◁ (((tensorRightComp (g₁ ⊗ₘ 𝟙 X) (g₂ ⊗ₘ 𝟙 X) X').hom ≫
        (tensorFun B).map₂ ((tensorRightComp g₁ g₂ X).hom ×ₘ 𝟙 (𝟙 X'))) ▷ ((lunit X ⊗ₘ 𝟙 X') ≫ u)) ⊗≫
      evalGenMirror u (g₁ ≫ g₂) ⊗≫ 𝟙 _ := by
  have hM : ((tensorRightComp (g₁ ⊗ₘ 𝟙 X) (g₂ ⊗ₘ 𝟙 X) X').hom ≫
        (tensorFun B).map₂ ((tensorRightComp g₁ g₂ X).hom ×ₘ 𝟙 (𝟙 X'))) ≫
      ((tensorFun B).map₂ ((tensorRightComp g₁ g₂ X).inv ×ₘ 𝟙 (𝟙 X')) ≫
        (tensorRightComp (g₁ ⊗ₘ 𝟙 X) (g₂ ⊗ₘ 𝟙 X) X').inv) = 𝟙 _ := by
    rw [Category.assoc, ← Category.assoc ((tensorFun B).map₂ _), ← map₂_snd_id_comp, Iso.hom_inv_id,
      show (𝟙 ((g₁ ⊗ₘ 𝟙 X) ≫ (g₂ ⊗ₘ 𝟙 X)) ×ₘ 𝟙 (𝟙 X') : ((g₁ ⊗ₘ 𝟙 X) ≫ (g₂ ⊗ₘ 𝟙 X), 𝟙 X') ⟶ ((g₁ ⊗ₘ 𝟙 X) ≫ (g₂ ⊗ₘ 𝟙 X), 𝟙 X')) =
        𝟙 _ from rfl, PrelaxFunctor.map₂_id, Category.id_comp, Iso.hom_inv_id]
  symm
  rw [evalGen_comp_slot_mirror]
  calc _ = 𝟙 _ ⊗≫ (k6Gen g₁ X X').inv ▷ (((g₂ ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ (lunit X ⊗ₘ 𝟙 X') ≫ u) ⊗≫
          assocInv A X X' ◁ ((((tensorRightComp (g₁ ⊗ₘ 𝟙 X) (g₂ ⊗ₘ 𝟙 X) X').hom ≫
            (tensorFun B).map₂ ((tensorRightComp g₁ g₂ X).hom ×ₘ 𝟙 (𝟙 X'))) ≫
            ((tensorFun B).map₂ ((tensorRightComp g₁ g₂ X).inv ×ₘ 𝟙 (𝟙 X')) ≫
            (tensorRightComp (g₁ ⊗ₘ 𝟙 X) (g₂ ⊗ₘ 𝟙 X) X').inv)) ▷ ((lunit X ⊗ₘ 𝟙 X') ≫ u)) ⊗≫
          (k6Gen g₁ X X').hom ▷ (((g₂ ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ (lunit X ⊗ₘ 𝟙 X') ≫ u) ⊗≫
          (g₁ ⊗ₘ 𝟙 (X ⊗ X')) ◁ evalGenMirror u g₂ ⊗≫ (tensorIdCompRight u g₁ g₂).hom ▷ lunit T ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((k6Gen g₁ X X').inv ≫ (k6Gen g₁ X X').hom) ▷ (((g₂ ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ (lunit X ⊗ₘ 𝟙 X') ≫ u) ⊗≫
          (g₁ ⊗ₘ 𝟙 (X ⊗ X')) ◁ evalGenMirror u g₂ ⊗≫ (tensorIdCompRight u g₁ g₂).hom ▷ lunit T ⊗≫ 𝟙 _ := by
        rw [hM, id_whiskerRight, whiskerLeft_id]; bicategory
    _ = _ := by
        rw [Iso.inv_hom_id, id_whiskerRight]; bicategory

section Core₂

variable {X₁' X₁ : B} (m₃ : Z ⊗ Z' ⟶ (V ⊗ V') ⊗ (X₁ ⊗ X₁')) (f₁ : X₁ ⊗ X₁' ⟶ unitObj B)

set_option maxHeartbeats 1600000 in
/-- **The bottom's evaluation core, with the R-evaluation.** Before the three letters the evaluator is `ℓ₁ ⊙ ℓ₂ ⊙ m₃ ⊙ u₀'` with
`u₀' = window_{X₁',X₁}(e₂) ⊙ f₁`, and `closeOpen`'s inner cell `ψ = evalGenMirror f₁ e₂ ; υ⁻¹ : u₀' ⟶ (f₁ ⊗ e₂) ⊙ L_I` sits under the outer window. `ψ`
passes the three `shiftCellMirror`s, `tensorLeftComp₃` and `evalWindowMirror` (all whiskered by the evaluator); under `U_{X₁'⊗X₁} ⊗ W₂` it meets
`tensorIdCompRight` (`υ⁻¹` exchanged past it) and `evalGen_comp_slot_inv_mirror` reads `(U ⊗ W₂) ◁ evalGenMirror f₁ e₂ ; tensorIdCompRight` as `k6Gen⁻¹`, the
merges and `evalGenMirror f₁ (W₂ ⊙ e₂)`: the `(X₁', X₁)`-evaluation of the slot `W₂ ⊙ e₂`, the top route's form. -/
theorem evalGen_three_letters_core₂_mirror :
    ((assocInv A X X' ≫ ((g ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ (lunit X ⊗ₘ 𝟙 X')) ◁ ((ℓ₁ ≫ ℓ₂ ≫ m₃) ◁ (evalGenMirror f₁ e₂ ⊗≫ (e₂ ⊗ₘ f₁) ◁ unitorsAgreeIso.hom ⊗≫ 𝟙 _ : assocInv (V ⊗ V') X₁ X₁' ≫ ((e₂ ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₁') ≫ (lunit X₁ ⊗ₘ 𝟙 X₁') ≫ f₁ ⟶ (e₂ ⊗ₘ f₁) ≫ runit (unitObj B))) ⊗≫ shiftCellMirror ℓ₁ g ▷ (ℓ₂ ≫ m₃ ≫ ((e₂ ⊗ₘ f₁) ≫ runit (unitObj B))) ⊗≫ (𝟙 A ⊗ₘ ℓ₁) ◁ (shiftCellMirror ℓ₂ g ▷ (m₃ ≫ ((e₂ ⊗ₘ f₁) ≫ runit (unitObj B)))) ⊗≫ (𝟙 A ⊗ₘ ℓ₁) ◁ ((𝟙 A ⊗ₘ ℓ₂) ◁ (shiftCellMirror m₃ g ▷ ((e₂ ⊗ₘ f₁) ≫ runit (unitObj B)))) ⊗≫ (tensorLeftComp₃ A ℓ₁ ℓ₂ m₃).hom ▷ ((assocInv A (V ⊗ V') (X₁ ⊗ X₁') ≫ ((g ⊗ₘ 𝟙 (V ⊗ V')) ⊗ₘ 𝟙 (X₁ ⊗ X₁')) ≫ (lunit (V ⊗ V') ⊗ₘ 𝟙 (X₁ ⊗ X₁'))) ≫ ((e₂ ⊗ₘ f₁) ≫ runit (unitObj B))) ⊗≫ (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ m₃)) ◁ (assocInv A (V ⊗ V') (X₁ ⊗ X₁') ◁ (((tensorRightComp (g ⊗ₘ 𝟙 (V ⊗ V')) (lunit (V ⊗ V')) (X₁ ⊗ X₁')).hom ≫ (tensorFun B).map₂ ((evalWindowMirror V' V g).hom ×ₘ 𝟙 (𝟙 (X₁ ⊗ X₁')))) ▷ ((e₂ ⊗ₘ f₁) ≫ runit (unitObj B)))) ⊗≫ (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ m₃)) ◁ (assocInv A (V ⊗ V') (X₁ ⊗ X₁') ◁ ((tensorIdCompRight f₁ (assocInv A V V' ≫ ((g ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 V') ≫ (lunit V ⊗ₘ 𝟙 V')) e₂).hom ▷ runit (unitObj B))) ⊗≫ 𝟙 _ :
      (assocInv A X X' ≫ ((g ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ (lunit X ⊗ₘ 𝟙 X')) ≫ (ℓ₁ ≫ ℓ₂ ≫ m₃) ≫ (assocInv (V ⊗ V') X₁ X₁' ≫ ((e₂ ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₁') ≫ (lunit X₁ ⊗ₘ 𝟙 X₁') ≫ f₁) ⟶ (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ m₃)) ≫ assocInv A (V ⊗ V') (X₁ ⊗ X₁') ≫ (((assocInv A V V' ≫ ((g ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 V') ≫ (lunit V ⊗ₘ 𝟙 V')) ≫ e₂) ⊗ₘ f₁) ≫ runit (unitObj B)) =
    𝟙 _ ⊗≫ shiftCellMirror ℓ₁ g ▷ (ℓ₂ ≫ m₃ ≫ (assocInv (V ⊗ V') X₁ X₁' ≫ ((e₂ ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₁') ≫ (lunit X₁ ⊗ₘ 𝟙 X₁') ≫ f₁)) ⊗≫ (𝟙 A ⊗ₘ ℓ₁) ◁ (shiftCellMirror ℓ₂ g ▷ (m₃ ≫ (assocInv (V ⊗ V') X₁ X₁' ≫ ((e₂ ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₁') ≫ (lunit X₁ ⊗ₘ 𝟙 X₁') ≫ f₁))) ⊗≫ (𝟙 A ⊗ₘ ℓ₁) ◁ ((𝟙 A ⊗ₘ ℓ₂) ◁ (shiftCellMirror m₃ g ▷ (assocInv (V ⊗ V') X₁ X₁' ≫ ((e₂ ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₁') ≫ (lunit X₁ ⊗ₘ 𝟙 X₁') ≫ f₁))) ⊗≫
      (tensorLeftComp₃ A ℓ₁ ℓ₂ m₃).hom ▷ ((assocInv A (V ⊗ V') (X₁ ⊗ X₁') ≫ ((g ⊗ₘ 𝟙 (V ⊗ V')) ⊗ₘ 𝟙 (X₁ ⊗ X₁')) ≫ (lunit (V ⊗ V') ⊗ₘ 𝟙 (X₁ ⊗ X₁'))) ≫ (assocInv (V ⊗ V') X₁ X₁' ≫ ((e₂ ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₁') ≫ (lunit X₁ ⊗ₘ 𝟙 X₁') ≫ f₁)) ⊗≫
      (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ m₃)) ◁ (assocInv A (V ⊗ V') (X₁ ⊗ X₁') ◁ (((tensorRightComp (g ⊗ₘ 𝟙 (V ⊗ V')) (lunit (V ⊗ V')) (X₁ ⊗ X₁')).hom ≫ (tensorFun B).map₂ ((evalWindowMirror V' V g).hom ×ₘ 𝟙 (𝟙 (X₁ ⊗ X₁')))) ▷ (assocInv (V ⊗ V') X₁ X₁' ≫ ((e₂ ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₁') ≫ (lunit X₁ ⊗ₘ 𝟙 X₁') ≫ f₁))) ⊗≫
      (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ m₃)) ◁ (assocInv A (V ⊗ V') (X₁ ⊗ X₁') ◁ ((k6Gen (assocInv A V V' ≫ ((g ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 V') ≫ (lunit V ⊗ₘ 𝟙 V')) X₁ X₁').inv ▷ (((e₂ ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₁') ≫ (lunit X₁ ⊗ₘ 𝟙 X₁') ≫ f₁))) ⊗≫
      (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ m₃)) ◁ (assocInv A (V ⊗ V') (X₁ ⊗ X₁') ◁ (assocInv (A ⊗ (V ⊗ V')) X₁ X₁' ◁ (((tensorRightComp ((assocInv A V V' ≫ ((g ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 V') ≫ (lunit V ⊗ₘ 𝟙 V')) ⊗ₘ 𝟙 X₁) (e₂ ⊗ₘ 𝟙 X₁) X₁').hom ≫ (tensorFun B).map₂ ((tensorRightComp (assocInv A V V' ≫ ((g ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 V') ≫ (lunit V ⊗ₘ 𝟙 V')) e₂ X₁).hom ×ₘ 𝟙 (𝟙 X₁'))) ▷ ((lunit X₁ ⊗ₘ 𝟙 X₁') ≫ f₁)))) ⊗≫
      (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ m₃)) ◁ (assocInv A (V ⊗ V') (X₁ ⊗ X₁') ◁ evalGenMirror f₁ ((assocInv A V V' ≫ ((g ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 V') ≫ (lunit V ⊗ₘ 𝟙 V')) ≫ e₂)) ⊗≫
      (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ m₃)) ◁ (assocInv A (V ⊗ V') (X₁ ⊗ X₁') ◁ ((((assocInv A V V' ≫ ((g ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 V') ≫ (lunit V ⊗ₘ 𝟙 V')) ≫ e₂) ⊗ₘ f₁) ◁ unitorsAgreeIso.hom)) ⊗≫ 𝟙 _ := by
  have ex1 := whisker_exchange (shiftCellMirror ℓ₁ g) (ℓ₂ ◁ (m₃ ◁ (evalGenMirror f₁ e₂ ⊗≫ (e₂ ⊗ₘ f₁) ◁ unitorsAgreeIso.hom ⊗≫ 𝟙 _ : assocInv (V ⊗ V') X₁ X₁' ≫ ((e₂ ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₁') ≫ (lunit X₁ ⊗ₘ 𝟙 X₁') ≫ f₁ ⟶ (e₂ ⊗ₘ f₁) ≫ runit (unitObj B))))
  have ex2 := whisker_exchange (shiftCellMirror ℓ₂ g) (m₃ ◁ (evalGenMirror f₁ e₂ ⊗≫ (e₂ ⊗ₘ f₁) ◁ unitorsAgreeIso.hom ⊗≫ 𝟙 _ : assocInv (V ⊗ V') X₁ X₁' ≫ ((e₂ ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₁') ≫ (lunit X₁ ⊗ₘ 𝟙 X₁') ≫ f₁ ⟶ (e₂ ⊗ₘ f₁) ≫ runit (unitObj B)))
  have ex3 := whisker_exchange (shiftCellMirror m₃ g) (evalGenMirror f₁ e₂ ⊗≫ (e₂ ⊗ₘ f₁) ◁ unitorsAgreeIso.hom ⊗≫ 𝟙 _ : assocInv (V ⊗ V') X₁ X₁' ≫ ((e₂ ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₁') ≫ (lunit X₁ ⊗ₘ 𝟙 X₁') ≫ f₁ ⟶ (e₂ ⊗ₘ f₁) ≫ runit (unitObj B))
  have ex4 := whisker_exchange (tensorLeftComp₃ A ℓ₁ ℓ₂ m₃).hom ((assocInv A (V ⊗ V') (X₁ ⊗ X₁') ≫ ((g ⊗ₘ 𝟙 (V ⊗ V')) ⊗ₘ 𝟙 (X₁ ⊗ X₁')) ≫ (lunit (V ⊗ V') ⊗ₘ 𝟙 (X₁ ⊗ X₁'))) ◁ (evalGenMirror f₁ e₂ ⊗≫ (e₂ ⊗ₘ f₁) ◁ unitorsAgreeIso.hom ⊗≫ 𝟙 _ : assocInv (V ⊗ V') X₁ X₁' ≫ ((e₂ ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₁') ≫ (lunit X₁ ⊗ₘ 𝟙 X₁') ≫ f₁ ⟶ (e₂ ⊗ₘ f₁) ≫ runit (unitObj B)))
  have ex5 := whisker_exchange ((tensorRightComp (g ⊗ₘ 𝟙 (V ⊗ V')) (lunit (V ⊗ V')) (X₁ ⊗ X₁')).hom ≫ (tensorFun B).map₂ ((evalWindowMirror V' V g).hom ×ₘ 𝟙 (𝟙 (X₁ ⊗ X₁')))) (evalGenMirror f₁ e₂ ⊗≫ (e₂ ⊗ₘ f₁) ◁ unitorsAgreeIso.hom ⊗≫ 𝟙 _ : assocInv (V ⊗ V') X₁ X₁' ≫ ((e₂ ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₁') ≫ (lunit X₁ ⊗ₘ 𝟙 X₁') ≫ f₁ ⟶ (e₂ ⊗ₘ f₁) ≫ runit (unitObj B))
  have ex6 := whisker_exchange (tensorIdCompRight f₁ (assocInv A V V' ≫ ((g ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 V') ≫ (lunit V ⊗ₘ 𝟙 V')) e₂).hom (unitorsAgreeIso (B := B)).hom
  calc _ = 𝟙 _ ⊗≫ (((assocInv A X X' ≫ ((g ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ (lunit X ⊗ₘ 𝟙 X')) ≫ ℓ₁) ◁ (ℓ₂ ◁ (m₃ ◁ (evalGenMirror f₁ e₂ ⊗≫ (e₂ ⊗ₘ f₁) ◁ unitorsAgreeIso.hom ⊗≫ 𝟙 _ : assocInv (V ⊗ V') X₁ X₁' ≫ ((e₂ ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₁') ≫ (lunit X₁ ⊗ₘ 𝟙 X₁') ≫ f₁ ⟶ (e₂ ⊗ₘ f₁) ≫ runit (unitObj B)))) ≫ shiftCellMirror ℓ₁ g ▷ (ℓ₂ ≫ m₃ ≫ ((e₂ ⊗ₘ f₁) ≫ runit (unitObj B)))) ⊗≫
          (𝟙 A ⊗ₘ ℓ₁) ◁ (shiftCellMirror ℓ₂ g ▷ (m₃ ≫ ((e₂ ⊗ₘ f₁) ≫ runit (unitObj B)))) ⊗≫
          (𝟙 A ⊗ₘ ℓ₁) ◁ ((𝟙 A ⊗ₘ ℓ₂) ◁ (shiftCellMirror m₃ g ▷ ((e₂ ⊗ₘ f₁) ≫ runit (unitObj B)))) ⊗≫
          (tensorLeftComp₃ A ℓ₁ ℓ₂ m₃).hom ▷ ((assocInv A (V ⊗ V') (X₁ ⊗ X₁') ≫ ((g ⊗ₘ 𝟙 (V ⊗ V')) ⊗ₘ 𝟙 (X₁ ⊗ X₁')) ≫ (lunit (V ⊗ V') ⊗ₘ 𝟙 (X₁ ⊗ X₁'))) ≫ ((e₂ ⊗ₘ f₁) ≫ runit (unitObj B))) ⊗≫
          (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ m₃)) ◁ (assocInv A (V ⊗ V') (X₁ ⊗ X₁') ◁ (((tensorRightComp (g ⊗ₘ 𝟙 (V ⊗ V')) (lunit (V ⊗ V')) (X₁ ⊗ X₁')).hom ≫ (tensorFun B).map₂ ((evalWindowMirror V' V g).hom ×ₘ 𝟙 (𝟙 (X₁ ⊗ X₁')))) ▷ ((e₂ ⊗ₘ f₁) ≫ runit (unitObj B)))) ⊗≫
          (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ m₃)) ◁ (assocInv A (V ⊗ V') (X₁ ⊗ X₁') ◁ ((tensorIdCompRight f₁ (assocInv A V V' ≫ ((g ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 V') ≫ (lunit V ⊗ₘ 𝟙 V')) e₂).hom ▷ runit (unitObj B))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ shiftCellMirror ℓ₁ g ▷ (ℓ₂ ≫ m₃ ≫ (assocInv (V ⊗ V') X₁ X₁' ≫ ((e₂ ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₁') ≫ (lunit X₁ ⊗ₘ 𝟙 X₁') ≫ f₁)) ⊗≫
          (𝟙 A ⊗ₘ ℓ₁) ◁ (((assocInv A Y Y' ≫ ((g ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Y') ≫ (lunit Y ⊗ₘ 𝟙 Y')) ≫ ℓ₂) ◁ (m₃ ◁ (evalGenMirror f₁ e₂ ⊗≫ (e₂ ⊗ₘ f₁) ◁ unitorsAgreeIso.hom ⊗≫ 𝟙 _ : assocInv (V ⊗ V') X₁ X₁' ≫ ((e₂ ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₁') ≫ (lunit X₁ ⊗ₘ 𝟙 X₁') ≫ f₁ ⟶ (e₂ ⊗ₘ f₁) ≫ runit (unitObj B))) ≫ shiftCellMirror ℓ₂ g ▷ (m₃ ≫ ((e₂ ⊗ₘ f₁) ≫ runit (unitObj B)))) ⊗≫
          (𝟙 A ⊗ₘ ℓ₁) ◁ ((𝟙 A ⊗ₘ ℓ₂) ◁ (shiftCellMirror m₃ g ▷ ((e₂ ⊗ₘ f₁) ≫ runit (unitObj B)))) ⊗≫
          (tensorLeftComp₃ A ℓ₁ ℓ₂ m₃).hom ▷ ((assocInv A (V ⊗ V') (X₁ ⊗ X₁') ≫ ((g ⊗ₘ 𝟙 (V ⊗ V')) ⊗ₘ 𝟙 (X₁ ⊗ X₁')) ≫ (lunit (V ⊗ V') ⊗ₘ 𝟙 (X₁ ⊗ X₁'))) ≫ ((e₂ ⊗ₘ f₁) ≫ runit (unitObj B))) ⊗≫
          (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ m₃)) ◁ (assocInv A (V ⊗ V') (X₁ ⊗ X₁') ◁ (((tensorRightComp (g ⊗ₘ 𝟙 (V ⊗ V')) (lunit (V ⊗ V')) (X₁ ⊗ X₁')).hom ≫ (tensorFun B).map₂ ((evalWindowMirror V' V g).hom ×ₘ 𝟙 (𝟙 (X₁ ⊗ X₁')))) ▷ ((e₂ ⊗ₘ f₁) ≫ runit (unitObj B)))) ⊗≫
          (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ m₃)) ◁ (assocInv A (V ⊗ V') (X₁ ⊗ X₁') ◁ ((tensorIdCompRight f₁ (assocInv A V V' ≫ ((g ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 V') ≫ (lunit V ⊗ₘ 𝟙 V')) e₂).hom ▷ runit (unitObj B))) ⊗≫ 𝟙 _ := by
        rw [ex1]; bicategory
    _ = 𝟙 _ ⊗≫ shiftCellMirror ℓ₁ g ▷ (ℓ₂ ≫ m₃ ≫ (assocInv (V ⊗ V') X₁ X₁' ≫ ((e₂ ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₁') ≫ (lunit X₁ ⊗ₘ 𝟙 X₁') ≫ f₁)) ⊗≫
          (𝟙 A ⊗ₘ ℓ₁) ◁ (shiftCellMirror ℓ₂ g ▷ (m₃ ≫ (assocInv (V ⊗ V') X₁ X₁' ≫ ((e₂ ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₁') ≫ (lunit X₁ ⊗ₘ 𝟙 X₁') ≫ f₁))) ⊗≫
          (𝟙 A ⊗ₘ ℓ₁) ◁ ((𝟙 A ⊗ₘ ℓ₂) ◁ (((assocInv A Z Z' ≫ ((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Z') ≫ (lunit Z ⊗ₘ 𝟙 Z')) ≫ m₃) ◁ (evalGenMirror f₁ e₂ ⊗≫ (e₂ ⊗ₘ f₁) ◁ unitorsAgreeIso.hom ⊗≫ 𝟙 _ : assocInv (V ⊗ V') X₁ X₁' ≫ ((e₂ ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₁') ≫ (lunit X₁ ⊗ₘ 𝟙 X₁') ≫ f₁ ⟶ (e₂ ⊗ₘ f₁) ≫ runit (unitObj B)) ≫ shiftCellMirror m₃ g ▷ ((e₂ ⊗ₘ f₁) ≫ runit (unitObj B)))) ⊗≫
          (tensorLeftComp₃ A ℓ₁ ℓ₂ m₃).hom ▷ ((assocInv A (V ⊗ V') (X₁ ⊗ X₁') ≫ ((g ⊗ₘ 𝟙 (V ⊗ V')) ⊗ₘ 𝟙 (X₁ ⊗ X₁')) ≫ (lunit (V ⊗ V') ⊗ₘ 𝟙 (X₁ ⊗ X₁'))) ≫ ((e₂ ⊗ₘ f₁) ≫ runit (unitObj B))) ⊗≫
          (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ m₃)) ◁ (assocInv A (V ⊗ V') (X₁ ⊗ X₁') ◁ (((tensorRightComp (g ⊗ₘ 𝟙 (V ⊗ V')) (lunit (V ⊗ V')) (X₁ ⊗ X₁')).hom ≫ (tensorFun B).map₂ ((evalWindowMirror V' V g).hom ×ₘ 𝟙 (𝟙 (X₁ ⊗ X₁')))) ▷ ((e₂ ⊗ₘ f₁) ≫ runit (unitObj B)))) ⊗≫
          (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ m₃)) ◁ (assocInv A (V ⊗ V') (X₁ ⊗ X₁') ◁ ((tensorIdCompRight f₁ (assocInv A V V' ≫ ((g ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 V') ≫ (lunit V ⊗ₘ 𝟙 V')) e₂).hom ▷ runit (unitObj B))) ⊗≫ 𝟙 _ := by
        rw [ex2]; bicategory
    _ = 𝟙 _ ⊗≫ shiftCellMirror ℓ₁ g ▷ (ℓ₂ ≫ m₃ ≫ (assocInv (V ⊗ V') X₁ X₁' ≫ ((e₂ ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₁') ≫ (lunit X₁ ⊗ₘ 𝟙 X₁') ≫ f₁)) ⊗≫ (𝟙 A ⊗ₘ ℓ₁) ◁ (shiftCellMirror ℓ₂ g ▷ (m₃ ≫ (assocInv (V ⊗ V') X₁ X₁' ≫ ((e₂ ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₁') ≫ (lunit X₁ ⊗ₘ 𝟙 X₁') ≫ f₁))) ⊗≫ (𝟙 A ⊗ₘ ℓ₁) ◁ ((𝟙 A ⊗ₘ ℓ₂) ◁ (shiftCellMirror m₃ g ▷ (assocInv (V ⊗ V') X₁ X₁' ≫ ((e₂ ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₁') ≫ (lunit X₁ ⊗ₘ 𝟙 X₁') ≫ f₁))) ⊗≫
          (((𝟙 A ⊗ₘ ℓ₁) ≫ (𝟙 A ⊗ₘ ℓ₂) ≫ (𝟙 A ⊗ₘ m₃)) ◁ ((assocInv A (V ⊗ V') (X₁ ⊗ X₁') ≫ ((g ⊗ₘ 𝟙 (V ⊗ V')) ⊗ₘ 𝟙 (X₁ ⊗ X₁')) ≫ (lunit (V ⊗ V') ⊗ₘ 𝟙 (X₁ ⊗ X₁'))) ◁ (evalGenMirror f₁ e₂ ⊗≫ (e₂ ⊗ₘ f₁) ◁ unitorsAgreeIso.hom ⊗≫ 𝟙 _ : assocInv (V ⊗ V') X₁ X₁' ≫ ((e₂ ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₁') ≫ (lunit X₁ ⊗ₘ 𝟙 X₁') ≫ f₁ ⟶ (e₂ ⊗ₘ f₁) ≫ runit (unitObj B))) ≫ (tensorLeftComp₃ A ℓ₁ ℓ₂ m₃).hom ▷ ((assocInv A (V ⊗ V') (X₁ ⊗ X₁') ≫ ((g ⊗ₘ 𝟙 (V ⊗ V')) ⊗ₘ 𝟙 (X₁ ⊗ X₁')) ≫ (lunit (V ⊗ V') ⊗ₘ 𝟙 (X₁ ⊗ X₁'))) ≫ ((e₂ ⊗ₘ f₁) ≫ runit (unitObj B)))) ⊗≫
          (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ m₃)) ◁ (assocInv A (V ⊗ V') (X₁ ⊗ X₁') ◁ (((tensorRightComp (g ⊗ₘ 𝟙 (V ⊗ V')) (lunit (V ⊗ V')) (X₁ ⊗ X₁')).hom ≫ (tensorFun B).map₂ ((evalWindowMirror V' V g).hom ×ₘ 𝟙 (𝟙 (X₁ ⊗ X₁')))) ▷ ((e₂ ⊗ₘ f₁) ≫ runit (unitObj B)))) ⊗≫
          (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ m₃)) ◁ (assocInv A (V ⊗ V') (X₁ ⊗ X₁') ◁ ((tensorIdCompRight f₁ (assocInv A V V' ≫ ((g ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 V') ≫ (lunit V ⊗ₘ 𝟙 V')) e₂).hom ▷ runit (unitObj B))) ⊗≫ 𝟙 _ := by
        rw [ex3]; bicategory
    _ = 𝟙 _ ⊗≫ shiftCellMirror ℓ₁ g ▷ (ℓ₂ ≫ m₃ ≫ (assocInv (V ⊗ V') X₁ X₁' ≫ ((e₂ ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₁') ≫ (lunit X₁ ⊗ₘ 𝟙 X₁') ≫ f₁)) ⊗≫ (𝟙 A ⊗ₘ ℓ₁) ◁ (shiftCellMirror ℓ₂ g ▷ (m₃ ≫ (assocInv (V ⊗ V') X₁ X₁' ≫ ((e₂ ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₁') ≫ (lunit X₁ ⊗ₘ 𝟙 X₁') ≫ f₁))) ⊗≫ (𝟙 A ⊗ₘ ℓ₁) ◁ ((𝟙 A ⊗ₘ ℓ₂) ◁ (shiftCellMirror m₃ g ▷ (assocInv (V ⊗ V') X₁ X₁' ≫ ((e₂ ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₁') ≫ (lunit X₁ ⊗ₘ 𝟙 X₁') ≫ f₁))) ⊗≫
          (tensorLeftComp₃ A ℓ₁ ℓ₂ m₃).hom ▷ ((assocInv A (V ⊗ V') (X₁ ⊗ X₁') ≫ ((g ⊗ₘ 𝟙 (V ⊗ V')) ⊗ₘ 𝟙 (X₁ ⊗ X₁')) ≫ (lunit (V ⊗ V') ⊗ₘ 𝟙 (X₁ ⊗ X₁'))) ≫ (assocInv (V ⊗ V') X₁ X₁' ≫ ((e₂ ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₁') ≫ (lunit X₁ ⊗ₘ 𝟙 X₁') ≫ f₁)) ⊗≫
          (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ m₃)) ◁ (assocInv A (V ⊗ V') (X₁ ⊗ X₁') ◁ ((((g ⊗ₘ 𝟙 (V ⊗ V')) ⊗ₘ 𝟙 (X₁ ⊗ X₁')) ≫ (lunit (V ⊗ V') ⊗ₘ 𝟙 (X₁ ⊗ X₁'))) ◁ (evalGenMirror f₁ e₂ ⊗≫ (e₂ ⊗ₘ f₁) ◁ unitorsAgreeIso.hom ⊗≫ 𝟙 _ : assocInv (V ⊗ V') X₁ X₁' ≫ ((e₂ ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₁') ≫ (lunit X₁ ⊗ₘ 𝟙 X₁') ≫ f₁ ⟶ (e₂ ⊗ₘ f₁) ≫ runit (unitObj B)) ≫ ((tensorRightComp (g ⊗ₘ 𝟙 (V ⊗ V')) (lunit (V ⊗ V')) (X₁ ⊗ X₁')).hom ≫ (tensorFun B).map₂ ((evalWindowMirror V' V g).hom ×ₘ 𝟙 (𝟙 (X₁ ⊗ X₁')))) ▷ ((e₂ ⊗ₘ f₁) ≫ runit (unitObj B)))) ⊗≫
          (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ m₃)) ◁ (assocInv A (V ⊗ V') (X₁ ⊗ X₁') ◁ ((tensorIdCompRight f₁ (assocInv A V V' ≫ ((g ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 V') ≫ (lunit V ⊗ₘ 𝟙 V')) e₂).hom ▷ runit (unitObj B))) ⊗≫ 𝟙 _ := by
        rw [ex4]; bicategory
    _ = 𝟙 _ ⊗≫ shiftCellMirror ℓ₁ g ▷ (ℓ₂ ≫ m₃ ≫ (assocInv (V ⊗ V') X₁ X₁' ≫ ((e₂ ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₁') ≫ (lunit X₁ ⊗ₘ 𝟙 X₁') ≫ f₁)) ⊗≫ (𝟙 A ⊗ₘ ℓ₁) ◁ (shiftCellMirror ℓ₂ g ▷ (m₃ ≫ (assocInv (V ⊗ V') X₁ X₁' ≫ ((e₂ ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₁') ≫ (lunit X₁ ⊗ₘ 𝟙 X₁') ≫ f₁))) ⊗≫ (𝟙 A ⊗ₘ ℓ₁) ◁ ((𝟙 A ⊗ₘ ℓ₂) ◁ (shiftCellMirror m₃ g ▷ (assocInv (V ⊗ V') X₁ X₁' ≫ ((e₂ ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₁') ≫ (lunit X₁ ⊗ₘ 𝟙 X₁') ≫ f₁))) ⊗≫
          (tensorLeftComp₃ A ℓ₁ ℓ₂ m₃).hom ▷ ((assocInv A (V ⊗ V') (X₁ ⊗ X₁') ≫ ((g ⊗ₘ 𝟙 (V ⊗ V')) ⊗ₘ 𝟙 (X₁ ⊗ X₁')) ≫ (lunit (V ⊗ V') ⊗ₘ 𝟙 (X₁ ⊗ X₁'))) ≫ (assocInv (V ⊗ V') X₁ X₁' ≫ ((e₂ ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₁') ≫ (lunit X₁ ⊗ₘ 𝟙 X₁') ≫ f₁)) ⊗≫
          (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ m₃)) ◁ (assocInv A (V ⊗ V') (X₁ ⊗ X₁') ◁ (((tensorRightComp (g ⊗ₘ 𝟙 (V ⊗ V')) (lunit (V ⊗ V')) (X₁ ⊗ X₁')).hom ≫ (tensorFun B).map₂ ((evalWindowMirror V' V g).hom ×ₘ 𝟙 (𝟙 (X₁ ⊗ X₁')))) ▷ (assocInv (V ⊗ V') X₁ X₁' ≫ ((e₂ ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₁') ≫ (lunit X₁ ⊗ₘ 𝟙 X₁') ≫ f₁))) ⊗≫
          (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ m₃)) ◁ (assocInv A (V ⊗ V') (X₁ ⊗ X₁') ◁ (((assocInv A V V' ≫ ((g ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 V') ≫ (lunit V ⊗ₘ 𝟙 V')) ⊗ₘ 𝟙 (X₁ ⊗ X₁')) ◁ evalGenMirror f₁ e₂)) ⊗≫
          (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ m₃)) ◁ (assocInv A (V ⊗ V') (X₁ ⊗ X₁') ◁ ((((assocInv A V V' ≫ ((g ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 V') ≫ (lunit V ⊗ₘ 𝟙 V')) ⊗ₘ 𝟙 (X₁ ⊗ X₁')) ≫ (e₂ ⊗ₘ f₁)) ◁ unitorsAgreeIso.hom ≫ (tensorIdCompRight f₁ (assocInv A V V' ≫ ((g ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 V') ≫ (lunit V ⊗ₘ 𝟙 V')) e₂).hom ▷ runit (unitObj B))) ⊗≫ 𝟙 _ := by
        rw [ex5]; bicategory
    _ = 𝟙 _ ⊗≫ shiftCellMirror ℓ₁ g ▷ (ℓ₂ ≫ m₃ ≫ (assocInv (V ⊗ V') X₁ X₁' ≫ ((e₂ ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₁') ≫ (lunit X₁ ⊗ₘ 𝟙 X₁') ≫ f₁)) ⊗≫ (𝟙 A ⊗ₘ ℓ₁) ◁ (shiftCellMirror ℓ₂ g ▷ (m₃ ≫ (assocInv (V ⊗ V') X₁ X₁' ≫ ((e₂ ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₁') ≫ (lunit X₁ ⊗ₘ 𝟙 X₁') ≫ f₁))) ⊗≫ (𝟙 A ⊗ₘ ℓ₁) ◁ ((𝟙 A ⊗ₘ ℓ₂) ◁ (shiftCellMirror m₃ g ▷ (assocInv (V ⊗ V') X₁ X₁' ≫ ((e₂ ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₁') ≫ (lunit X₁ ⊗ₘ 𝟙 X₁') ≫ f₁))) ⊗≫
          (tensorLeftComp₃ A ℓ₁ ℓ₂ m₃).hom ▷ ((assocInv A (V ⊗ V') (X₁ ⊗ X₁') ≫ ((g ⊗ₘ 𝟙 (V ⊗ V')) ⊗ₘ 𝟙 (X₁ ⊗ X₁')) ≫ (lunit (V ⊗ V') ⊗ₘ 𝟙 (X₁ ⊗ X₁'))) ≫ (assocInv (V ⊗ V') X₁ X₁' ≫ ((e₂ ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₁') ≫ (lunit X₁ ⊗ₘ 𝟙 X₁') ≫ f₁)) ⊗≫
          (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ m₃)) ◁ (assocInv A (V ⊗ V') (X₁ ⊗ X₁') ◁ (((tensorRightComp (g ⊗ₘ 𝟙 (V ⊗ V')) (lunit (V ⊗ V')) (X₁ ⊗ X₁')).hom ≫ (tensorFun B).map₂ ((evalWindowMirror V' V g).hom ×ₘ 𝟙 (𝟙 (X₁ ⊗ X₁')))) ▷ (assocInv (V ⊗ V') X₁ X₁' ≫ ((e₂ ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₁') ≫ (lunit X₁ ⊗ₘ 𝟙 X₁') ≫ f₁))) ⊗≫
          (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ m₃)) ◁ (assocInv A (V ⊗ V') (X₁ ⊗ X₁') ◁ (((assocInv A V V' ≫ ((g ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 V') ≫ (lunit V ⊗ₘ 𝟙 V')) ⊗ₘ 𝟙 (X₁ ⊗ X₁')) ◁ evalGenMirror f₁ e₂ ⊗≫ (tensorIdCompRight f₁ (assocInv A V V' ≫ ((g ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 V') ≫ (lunit V ⊗ₘ 𝟙 V')) e₂).hom ▷ lunit (unitObj B) ⊗≫ 𝟙 _ : ((assocInv A V V' ≫ ((g ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 V') ≫ (lunit V ⊗ₘ 𝟙 V')) ⊗ₘ 𝟙 (X₁ ⊗ X₁')) ≫ assocInv (V ⊗ V') X₁ X₁' ≫ ((e₂ ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₁') ≫ (lunit X₁ ⊗ₘ 𝟙 X₁') ≫ f₁ ⟶ (((assocInv A V V' ≫ ((g ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 V') ≫ (lunit V ⊗ₘ 𝟙 V')) ≫ e₂) ⊗ₘ f₁) ≫ lunit (unitObj B))) ⊗≫
          (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ m₃)) ◁ (assocInv A (V ⊗ V') (X₁ ⊗ X₁') ◁ ((((assocInv A V V' ≫ ((g ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 V') ≫ (lunit V ⊗ₘ 𝟙 V')) ≫ e₂) ⊗ₘ f₁) ◁ unitorsAgreeIso.hom)) ⊗≫ 𝟙 _ := by
        rw [ex6]; bicategory
    _ = _ := by
        rw [evalGen_comp_slot_inv_mirror]; bicategory


/-- **The bottom's evaluation core, third step (EV1).** The `(X₁', X₁)`-evaluation of the slot `W₂ ⊙ e₂`, `υ⁻¹`, then `f₁ ⊗ (the (V', V)-evaluation
of g ; υ⁻¹)` and `compTensorRightId⁻¹`, equals: the `(V', V)`-evaluation of `g` inside `U_{X₁'} ⊗ (U_{X₁} ⊗ (−))` first (`evalGen_natural_slot_mirror`,
with `υ⁻¹` exchanged past the two `f₁ ⊗ (−)` cells), then the `(X₁', X₁)`-evaluation of `(e₂ ⊗ g) ⊙ L_I`, `υ⁻¹`, `compTensorRightId⁻¹`: the top
route's normal form N3 at its tail. -/
theorem evalGen_three_letters_core₃_mirror :
    (evalGenMirror f₁ ((assocInv A V V' ≫ ((g ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 V') ≫ (lunit V ⊗ₘ 𝟙 V')) ≫ e₂) ⊗≫ (((assocInv A V V' ≫ ((g ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 V') ≫ (lunit V ⊗ₘ 𝟙 V')) ≫ e₂) ⊗ₘ f₁) ◁ unitorsAgreeIso.hom ⊗≫
      ((tensorFun B).map₂ (((α_ _ _ _).hom ≫ assocInv A V V' ◁ (α_ _ _ _).hom ≫ evalGenMirror e₂ g) ×ₘ 𝟙 f₁) : ((assocInv A V V' ≫ ((g ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 V') ≫ (lunit V ⊗ₘ 𝟙 V')) ≫ e₂) ⊗ₘ f₁ ⟶ ((g ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗ₘ f₁) ▷ runit (unitObj B) ⊗≫ ((tensorFun B).map₂ (((g ⊗ₘ e₂) ◁ unitorsAgreeIso.hom) ×ₘ 𝟙 f₁) : ((g ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗ₘ f₁ ⟶ ((g ⊗ₘ e₂) ≫ runit (unitObj B)) ⊗ₘ f₁) ▷ runit (unitObj B) ⊗≫ (compTensorRightId f₁ (g ⊗ₘ e₂) (runit (unitObj B))).inv ▷ runit (unitObj B) ⊗≫ 𝟙 _ :
      assocInv (A ⊗ (V ⊗ V')) X₁ X₁' ≫ ((((assocInv A V V' ≫ ((g ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 V') ≫ (lunit V ⊗ₘ 𝟙 V')) ≫ e₂) ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₁') ≫ (lunit X₁ ⊗ₘ 𝟙 X₁') ≫ f₁ ⟶ ((g ⊗ₘ e₂) ⊗ₘ f₁) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)) =
    𝟙 _ ⊗≫ assocInv (A ⊗ (V ⊗ V')) X₁ X₁' ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ ((((α_ _ _ _).hom ≫ assocInv A V V' ◁ (α_ _ _ _).hom ≫ evalGenMirror e₂ g) ≫ (g ⊗ₘ e₂) ◁ unitorsAgreeIso.hom : (assocInv A V V' ≫ ((g ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 V') ≫ (lunit V ⊗ₘ 𝟙 V')) ≫ e₂ ⟶ ((g ⊗ₘ e₂) ≫ runit (unitObj B))) ×ₘ 𝟙 (𝟙 X₁)) ×ₘ 𝟙 (𝟙 X₁')) ▷ ((lunit X₁ ⊗ₘ 𝟙 X₁') ≫ f₁)) ⊗≫ evalGenMirror f₁ ((g ⊗ₘ e₂) ≫ runit (unitObj B)) ⊗≫
      (((g ⊗ₘ e₂) ≫ runit (unitObj B)) ⊗ₘ f₁) ◁ unitorsAgreeIso.hom ⊗≫ (compTensorRightId f₁ (g ⊗ₘ e₂) (runit (unitObj B))).inv ▷ runit (unitObj B) ⊗≫ 𝟙 _ := by
  have ex1 := whisker_exchange ((tensorFun B).map₂ (((α_ _ _ _).hom ≫ assocInv A V V' ◁ (α_ _ _ _).hom ≫ evalGenMirror e₂ g) ×ₘ 𝟙 f₁) : ((assocInv A V V' ≫ ((g ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 V') ≫ (lunit V ⊗ₘ 𝟙 V')) ≫ e₂) ⊗ₘ f₁ ⟶ ((g ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗ₘ f₁) (unitorsAgreeIso (B := B)).hom
  have ex2 := whisker_exchange ((tensorFun B).map₂ (((g ⊗ₘ e₂) ◁ unitorsAgreeIso.hom) ×ₘ 𝟙 f₁) : ((g ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗ₘ f₁ ⟶ ((g ⊗ₘ e₂) ≫ runit (unitObj B)) ⊗ₘ f₁) (unitorsAgreeIso (B := B)).hom
  have hn := evalGen_natural_slot_mirror f₁ (((α_ _ _ _).hom ≫ assocInv A V V' ◁ (α_ _ _ _).hom ≫ evalGenMirror e₂ g) ≫ (g ⊗ₘ e₂) ◁ unitorsAgreeIso.hom : (assocInv A V V' ≫ ((g ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 V') ≫ (lunit V ⊗ₘ 𝟙 V')) ≫ e₂ ⟶ ((g ⊗ₘ e₂) ≫ runit (unitObj B)))
  calc _ = 𝟙 _ ⊗≫ evalGenMirror f₁ ((assocInv A V V' ≫ ((g ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 V') ≫ (lunit V ⊗ₘ 𝟙 V')) ≫ e₂) ⊗≫ ((((assocInv A V V' ≫ ((g ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 V') ≫ (lunit V ⊗ₘ 𝟙 V')) ≫ e₂) ⊗ₘ f₁) ◁ unitorsAgreeIso.hom ≫ ((tensorFun B).map₂ (((α_ _ _ _).hom ≫ assocInv A V V' ◁ (α_ _ _ _).hom ≫ evalGenMirror e₂ g) ×ₘ 𝟙 f₁) : ((assocInv A V V' ≫ ((g ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 V') ≫ (lunit V ⊗ₘ 𝟙 V')) ≫ e₂) ⊗ₘ f₁ ⟶ ((g ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗ₘ f₁) ▷ runit (unitObj B)) ⊗≫
          ((tensorFun B).map₂ (((g ⊗ₘ e₂) ◁ unitorsAgreeIso.hom) ×ₘ 𝟙 f₁) : ((g ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗ₘ f₁ ⟶ ((g ⊗ₘ e₂) ≫ runit (unitObj B)) ⊗ₘ f₁) ▷ runit (unitObj B) ⊗≫ (compTensorRightId f₁ (g ⊗ₘ e₂) (runit (unitObj B))).inv ▷ runit (unitObj B) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ evalGenMirror f₁ ((assocInv A V V' ≫ ((g ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 V') ≫ (lunit V ⊗ₘ 𝟙 V')) ≫ e₂) ⊗≫ ((tensorFun B).map₂ (((α_ _ _ _).hom ≫ assocInv A V V' ◁ (α_ _ _ _).hom ≫ evalGenMirror e₂ g) ×ₘ 𝟙 f₁) : ((assocInv A V V' ≫ ((g ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 V') ≫ (lunit V ⊗ₘ 𝟙 V')) ≫ e₂) ⊗ₘ f₁ ⟶ ((g ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗ₘ f₁) ▷ lunit (unitObj B) ⊗≫
          ((((g ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗ₘ f₁) ◁ unitorsAgreeIso.hom ≫ ((tensorFun B).map₂ (((g ⊗ₘ e₂) ◁ unitorsAgreeIso.hom) ×ₘ 𝟙 f₁) : ((g ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗ₘ f₁ ⟶ ((g ⊗ₘ e₂) ≫ runit (unitObj B)) ⊗ₘ f₁) ▷ runit (unitObj B)) ⊗≫
          (compTensorRightId f₁ (g ⊗ₘ e₂) (runit (unitObj B))).inv ▷ runit (unitObj B) ⊗≫ 𝟙 _ := by
        rw [ex1]; bicategory
    _ = 𝟙 _ ⊗≫ (evalGenMirror f₁ ((assocInv A V V' ≫ ((g ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 V') ≫ (lunit V ⊗ₘ 𝟙 V')) ≫ e₂) ≫ (((tensorFun B).map₂ (((α_ _ _ _).hom ≫ assocInv A V V' ◁ (α_ _ _ _).hom ≫ evalGenMirror e₂ g) ×ₘ 𝟙 f₁) : ((assocInv A V V' ≫ ((g ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 V') ≫ (lunit V ⊗ₘ 𝟙 V')) ≫ e₂) ⊗ₘ f₁ ⟶ ((g ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗ₘ f₁) ≫ ((tensorFun B).map₂ (((g ⊗ₘ e₂) ◁ unitorsAgreeIso.hom) ×ₘ 𝟙 f₁) : ((g ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗ₘ f₁ ⟶ ((g ⊗ₘ e₂) ≫ runit (unitObj B)) ⊗ₘ f₁)) ▷ lunit (unitObj B)) ⊗≫
          (((g ⊗ₘ e₂) ≫ runit (unitObj B)) ⊗ₘ f₁) ◁ unitorsAgreeIso.hom ⊗≫ (compTensorRightId f₁ (g ⊗ₘ e₂) (runit (unitObj B))).inv ▷ runit (unitObj B) ⊗≫ 𝟙 _ := by
        rw [ex2]; bicategory
    _ = _ := by
        rw [← map₂_snd_id_comp, ← hn]; bicategory

end Core₂

end Cattrace.MonoidalBicategory
