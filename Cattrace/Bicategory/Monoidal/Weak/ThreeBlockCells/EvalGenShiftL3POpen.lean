import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenShiftAssocInvCell
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotCellsComp2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotCellsComp3
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv

/-!
# The S-window transport past `L3P`, letterwise: the bricks of K1 (`post_link_assoc_k1`)

For `lem_three_block_openings_eval_link_post_assoc_k1` (EVAL_LINK_PLAN.md §5e-(I'), (K1); rightB's precisions of 2026-11-15 01:5xZ). The bottom
route of the evaluation link carries the S-window of the pair `(X', (Y⊗Z)⊗W)` past `L3P = a•_{X',Y⊗Z,W} ⊙ (a•_{X',Y,Z} ⊗ U_W) ⊙ a_{X'⊗Y,Z,W}`
(`shiftCell L3P g`, in letters `shiftCell_L3P`), re-opens the window of `(Z, W)` inside `U_{X'⊗Y} ⊗ (−)` (`tensorLeftComp`, `evalWindow Z W g`),
and passes the composite letter `W₂ = a_{Z,W,A} ⊙ (U_Z ⊗ (U_W ⊗ g)) ⊙ (U_Z ⊗ r_W)` through `a_{X',Y,−}` by `k16Gen X' Y W₂⁻¹` before splitting
it again. Three generic facts turn this into the LETTERWISE transport:
* `tensorLeftComp₃_window_reopen`: the thirteenth letter of `shiftCell_L3P` (the window of `(Z, W)` CLOSED: the 3-merge, `evalWindow⁻¹`,
  the 2-split) followed by the merge `tensorRightComp₃` of the three boxes and the re-opening (the 2-merge, `evalWindow`) is `tensorRightComp₃`
  on the three OPEN letters followed by the 3-merge alone — one `whisker_exchange` and the cancellation of `tensorLeftComp` and `evalWindow`.
* `shiftCell_L3P_open`: `shiftCell L3P g` followed by the re-opening is the first twelve letters of `shiftCell_L3P`, `tensorRightComp₃` on the
  open letters, and the 3-merge `tensorLeftComp₃ (X'⊗Y) a_{Z,W,A} (U⊗(U⊗g)) (U⊗r_W)`.
* `k16Gen_comp₃_inv`: the 3-merge, `k16Gen X Y (f ⊙ g ⊙ h)⁻¹` and the split of `U_X ⊗ (U_Y ⊗ (f ⊙ g ⊙ h))` into its three letters compose to
  the three letterwise `k16Gen X Y (−)⁻¹` (last letter first) — `k16Gen_comp_inv` (SlotCellsComp2) twice, the tensorators of the two splits
  cancelling the 3-merge and the F-split (`tensorLeftComp₃` is the iterated `tensorLeftComp`; `tensorLeftComp_natural_right`).
Over `[MonoidalBicategoryWeak B]`. G1 hand EG under the text protocol for G2, 2026-11-15.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **The closed window re-opened cancels to the 3-merge.** Under `U_Q ⊗ (−)` the window of `(Z, W)` for `g : A ⟶ I` is closed
(`tensorLeftComp₃ Q (a_{Z,W,A}) (U⊗(U⊗g)) (U⊗r_W)`, `U_Q ⊗ evalWindow⁻¹`, `tensorLeftComp⁻¹`: the thirteenth letter of `shiftCell_L3P`), the three
boxes `ℓ₁ ⊗ U_A`, `ℓ₂ ⊗ U_A`, `ℓ₃ ⊗ U_A` are merged (`tensorRightComp₃`), and the window is re-opened (`tensorLeftComp`, `U_Q ⊗ evalWindow`):
the result is `tensorRightComp₃` on the three OPEN letters followed by the 3-merge. Proof: `whisker_exchange` of the merge with the window
cells (they act on different factors), then `tensorLeftComp⁻¹ ≫ tensorLeftComp` and `evalWindow⁻¹ ≫ evalWindow` cancel. -/
theorem tensorLeftComp₃_window_reopen {P₀ P₁ P₂ Q Z W A : B} (ℓ₁ : P₀ ⟶ P₁) (ℓ₂ : P₁ ⟶ P₂) (ℓ₃ : P₂ ⟶ Q ⊗ (Z ⊗ W))
    (g : A ⟶ unitObj B) :
    (𝟙 _ ⊗≫ ((ℓ₁ ⊗ₘ 𝟙 A) ≫ (ℓ₂ ⊗ₘ 𝟙 A)) ◁ (((ℓ₃ ⊗ₘ 𝟙 A) ≫ assoc Q (Z ⊗ W) A) ◁ ((tensorLeftComp₃ Q (assoc Z W A) (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ g)) (𝟙 Z ⊗ₘ runit W)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Q) ×ₘ (evalWindow Z W g).inv) ≫ (tensorLeftComp Q (𝟙 (Z ⊗ W) ⊗ₘ g) (runit (Z ⊗ W))).inv)) ⊗≫ (tensorRightComp₃ ℓ₁ ℓ₂ ℓ₃ A).hom ▷ (assoc Q (Z ⊗ W) A ≫ (𝟙 Q ⊗ₘ (𝟙 (Z ⊗ W) ⊗ₘ g)) ≫ (𝟙 Q ⊗ₘ runit (Z ⊗ W))) ⊗≫ ((ℓ₁ ≫ ℓ₂ ≫ ℓ₃) ⊗ₘ 𝟙 A) ◁ (assoc Q (Z ⊗ W) A ◁ ((tensorLeftComp Q (𝟙 (Z ⊗ W) ⊗ₘ g) (runit (Z ⊗ W))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Q) ×ₘ (evalWindow Z W g).hom))) ⊗≫ 𝟙 _ :
      ((ℓ₁ ⊗ₘ 𝟙 A) ≫ (ℓ₂ ⊗ₘ 𝟙 A)) ≫ (((ℓ₃ ⊗ₘ 𝟙 A) ≫ assoc Q (Z ⊗ W) A) ≫ (𝟙 Q ⊗ₘ assoc Z W A) ≫ (𝟙 Q ⊗ₘ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ g))) ≫ (𝟙 Q ⊗ₘ (𝟙 Z ⊗ₘ runit W))) ⟶ ((ℓ₁ ≫ ℓ₂ ≫ ℓ₃) ⊗ₘ 𝟙 A) ≫ (assoc Q (Z ⊗ W) A ≫ (𝟙 Q ⊗ₘ (assoc Z W A ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ g)) ≫ (𝟙 Z ⊗ₘ runit W))))) =
    (𝟙 _ ⊗≫ (tensorRightComp₃ ℓ₁ ℓ₂ ℓ₃ A).hom ▷ (assoc Q (Z ⊗ W) A ≫ (𝟙 Q ⊗ₘ assoc Z W A) ≫ (𝟙 Q ⊗ₘ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ g))) ≫ (𝟙 Q ⊗ₘ (𝟙 Z ⊗ₘ runit W))) ⊗≫ ((ℓ₁ ≫ ℓ₂ ≫ ℓ₃) ⊗ₘ 𝟙 A) ◁ (assoc Q (Z ⊗ W) A ◁ (tensorLeftComp₃ Q (assoc Z W A) (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ g)) (𝟙 Z ⊗ₘ runit W)).hom) ⊗≫ 𝟙 _ :
      ((ℓ₁ ⊗ₘ 𝟙 A) ≫ (ℓ₂ ⊗ₘ 𝟙 A)) ≫ (((ℓ₃ ⊗ₘ 𝟙 A) ≫ assoc Q (Z ⊗ W) A) ≫ (𝟙 Q ⊗ₘ assoc Z W A) ≫ (𝟙 Q ⊗ₘ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ g))) ≫ (𝟙 Q ⊗ₘ (𝟙 Z ⊗ₘ runit W))) ⟶ ((ℓ₁ ≫ ℓ₂ ≫ ℓ₃) ⊗ₘ 𝟙 A) ≫ (assoc Q (Z ⊗ W) A ≫ (𝟙 Q ⊗ₘ (assoc Z W A ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ g)) ≫ (𝟙 Z ⊗ₘ runit W))))) := by
  have hc : (tensorLeftComp₃ Q (assoc Z W A) (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ g)) (𝟙 Z ⊗ₘ runit W)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Q) ×ₘ (evalWindow Z W g).inv) ≫ (tensorLeftComp Q (𝟙 (Z ⊗ W) ⊗ₘ g) (runit (Z ⊗ W))).inv ≫ ((tensorLeftComp Q (𝟙 (Z ⊗ W) ⊗ₘ g) (runit (Z ⊗ W))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Q) ×ₘ (evalWindow Z W g).hom)) = (tensorLeftComp₃ Q (assoc Z W A) (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ g)) (𝟙 Z ⊗ₘ runit W)).hom := by
    simp only [Iso.inv_hom_id_assoc]
    rw [← map₂_fst_id_comp, Iso.inv_hom_id,
      show (𝟙 (𝟙 Q) ×ₘ 𝟙 (assoc Z W A ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ g)) ≫ (𝟙 Z ⊗ₘ runit W)) : (𝟙 Q, assoc Z W A ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ g)) ≫ (𝟙 Z ⊗ₘ runit W)) ⟶ (𝟙 Q, assoc Z W A ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ g)) ≫ (𝟙 Z ⊗ₘ runit W))) = 𝟙 (𝟙 Q, assoc Z W A ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ g)) ≫ (𝟙 Z ⊗ₘ runit W)) from rfl,
      PrelaxFunctor.map₂_id, Category.comp_id]
  calc _ = 𝟙 _ ⊗≫ (((ℓ₁ ⊗ₘ 𝟙 A) ≫ (ℓ₂ ⊗ₘ 𝟙 A) ≫ (ℓ₃ ⊗ₘ 𝟙 A)) ◁ (assoc Q (Z ⊗ W) A ◁ ((tensorLeftComp₃ Q (assoc Z W A) (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ g)) (𝟙 Z ⊗ₘ runit W)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Q) ×ₘ (evalWindow Z W g).inv) ≫ (tensorLeftComp Q (𝟙 (Z ⊗ W) ⊗ₘ g) (runit (Z ⊗ W))).inv)) ≫ (tensorRightComp₃ ℓ₁ ℓ₂ ℓ₃ A).hom ▷ (assoc Q (Z ⊗ W) A ≫ (𝟙 Q ⊗ₘ (𝟙 (Z ⊗ W) ⊗ₘ g)) ≫ (𝟙 Q ⊗ₘ runit (Z ⊗ W)))) ⊗≫ ((ℓ₁ ≫ ℓ₂ ≫ ℓ₃) ⊗ₘ 𝟙 A) ◁ (assoc Q (Z ⊗ W) A ◁ ((tensorLeftComp Q (𝟙 (Z ⊗ W) ⊗ₘ g) (runit (Z ⊗ W))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Q) ×ₘ (evalWindow Z W g).hom))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((tensorRightComp₃ ℓ₁ ℓ₂ ℓ₃ A).hom ▷ (assoc Q (Z ⊗ W) A ≫ (𝟙 Q ⊗ₘ assoc Z W A) ≫ (𝟙 Q ⊗ₘ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ g))) ≫ (𝟙 Q ⊗ₘ (𝟙 Z ⊗ₘ runit W))) ≫ ((ℓ₁ ≫ ℓ₂ ≫ ℓ₃) ⊗ₘ 𝟙 A) ◁ (assoc Q (Z ⊗ W) A ◁ ((tensorLeftComp₃ Q (assoc Z W A) (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ g)) (𝟙 Z ⊗ₘ runit W)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Q) ×ₘ (evalWindow Z W g).inv) ≫ (tensorLeftComp Q (𝟙 (Z ⊗ W) ⊗ₘ g) (runit (Z ⊗ W))).inv))) ⊗≫ ((ℓ₁ ≫ ℓ₂ ≫ ℓ₃) ⊗ₘ 𝟙 A) ◁ (assoc Q (Z ⊗ W) A ◁ ((tensorLeftComp Q (𝟙 (Z ⊗ W) ⊗ₘ g) (runit (Z ⊗ W))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Q) ×ₘ (evalWindow Z W g).hom))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (tensorRightComp₃ ℓ₁ ℓ₂ ℓ₃ A).hom ▷ (assoc Q (Z ⊗ W) A ≫ (𝟙 Q ⊗ₘ assoc Z W A) ≫ (𝟙 Q ⊗ₘ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ g))) ≫ (𝟙 Q ⊗ₘ (𝟙 Z ⊗ₘ runit W))) ⊗≫ ((ℓ₁ ≫ ℓ₂ ≫ ℓ₃) ⊗ₘ 𝟙 A) ◁ (assoc Q (Z ⊗ W) A ◁ ((tensorLeftComp₃ Q (assoc Z W A) (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ g)) (𝟙 Z ⊗ₘ runit W)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Q) ×ₘ (evalWindow Z W g).inv) ≫ (tensorLeftComp Q (𝟙 (Z ⊗ W) ⊗ₘ g) (runit (Z ⊗ W))).inv ≫ ((tensorLeftComp Q (𝟙 (Z ⊗ W) ⊗ₘ g) (runit (Z ⊗ W))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Q) ×ₘ (evalWindow Z W g).hom)))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [hc]

/-- **`shiftCell L3P g` followed by the re-opening of the window of `(Z, W)`, letterwise**: the first twelve letters of `shiftCell_L3P`
(the window of `(Y⊗Z, W)` opened inside `U_{X'} ⊗ (−)`, the counit of `a• ⊗ U`, the pentagonator at `(X', Y⊗Z, W, A)`, `k16Gen X' (Y⊗Z)` at
`U_W ⊗ g` and at `r_W`, the unit of `a`, the two `blockInterchange`s and `assocNatFirst⁻¹` of `a•_{X',Y,Z} ⊗ U_W`, `k16Gen (X'⊗Y) Z⁻¹` at `r_W`
and at `U_W ⊗ g`, the pentagonator at `(X'⊗Y, Z, W, A)` inverted), then `tensorRightComp₃` on the three OPEN letters `U_{X'⊗Y} ⊗ a_{Z,W,A}`,
`U_{X'⊗Y} ⊗ (U_Z ⊗ (U_W ⊗ g))`, `U_{X'⊗Y} ⊗ (U_Z ⊗ r_W)`, then the 3-merge `tensorLeftComp₃`. Proof: `shiftCell_L3P`, then
`tensorLeftComp₃_window_reopen` on its last two letters and the re-opening. -/
theorem shiftCell_L3P_open (X' Y Z W : B) {A : B} (g : A ⟶ unitObj B) :
    shiftCell (assocInv X' (Y ⊗ Z) W ≫ (assocInv X' Y Z ⊗ₘ 𝟙 W) ≫ assoc (X' ⊗ Y) Z W) g ≫
        (((assocInv X' (Y ⊗ Z) W) ≫ (assocInv X' Y Z ⊗ₘ 𝟙 W) ≫ (assoc (X' ⊗ Y) Z W)) ⊗ₘ 𝟙 A) ◁ (assoc (X' ⊗ Y) (Z ⊗ W) A ◁ ((tensorLeftComp (X' ⊗ Y) (𝟙 (Z ⊗ W) ⊗ₘ g) (runit (Z ⊗ W))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (X' ⊗ Y)) ×ₘ (evalWindow Z W g).hom))) =
      𝟙 _ ⊗≫
        (assoc X' ((Y ⊗ Z) ⊗ W) A ◁ (((tensorLeftComp X' (𝟙 ((Y ⊗ Z) ⊗ W) ⊗ₘ g) (runit ((Y ⊗ Z) ⊗ W))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (evalWindow (Y ⊗ Z) W g).hom) ≫ (tensorLeftComp₃ X' (assoc (Y ⊗ Z) W A) (𝟙 (Y ⊗ Z) ⊗ₘ (𝟙 W ⊗ₘ g)) (𝟙 (Y ⊗ Z) ⊗ₘ runit W)).inv) ▷ assocInv X' (Y ⊗ Z) W)) ▷ ((assocInv X' Y Z ⊗ₘ 𝟙 W) ≫ assoc (X' ⊗ Y) Z W) ⊗≫ ((whiskerRightEquivCounit (assocCounit X' (Y ⊗ Z) W) A).inv ▷ (assoc X' ((Y ⊗ Z) ⊗ W) A ≫ (𝟙 X' ⊗ₘ assoc (Y ⊗ Z) W A) ≫ (𝟙 X' ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ (𝟙 W ⊗ₘ g))) ≫ (𝟙 X' ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ runit W)) ≫ assocInv X' (Y ⊗ Z) W)) ▷ ((assocInv X' Y Z ⊗ₘ 𝟙 W) ≫ assoc (X' ⊗ Y) Z W) ⊗≫ ((assocInv X' (Y ⊗ Z) W ⊗ₘ 𝟙 A) ◁ ((pentagonator X' (Y ⊗ Z) W A).hom ▷ ((𝟙 X' ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ (𝟙 W ⊗ₘ g))) ≫ (𝟙 X' ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ runit W)) ≫ assocInv X' (Y ⊗ Z) W))) ▷ ((assocInv X' Y Z ⊗ₘ 𝟙 W) ≫ assoc (X' ⊗ Y) Z W) ⊗≫ ((assocInv X' (Y ⊗ Z) W ⊗ₘ 𝟙 A) ◁ (assoc (X' ⊗ (Y ⊗ Z)) W A ◁ ((k16Gen X' (Y ⊗ Z) (𝟙 W ⊗ₘ g)).hom ▷ ((𝟙 X' ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ runit W)) ≫ assocInv X' (Y ⊗ Z) W)))) ▷ ((assocInv X' Y Z ⊗ₘ 𝟙 W) ≫ assoc (X' ⊗ Y) Z W) ⊗≫ ((assocInv X' (Y ⊗ Z) W ⊗ₘ 𝟙 A) ◁ (assoc (X' ⊗ (Y ⊗ Z)) W A ◁ ((𝟙 (X' ⊗ (Y ⊗ Z)) ⊗ₘ (𝟙 W ⊗ₘ g)) ◁ ((k16Gen X' (Y ⊗ Z) (runit W)).hom ▷ assocInv X' (Y ⊗ Z) W)))) ▷ ((assocInv X' Y Z ⊗ₘ 𝟙 W) ≫ assoc (X' ⊗ Y) Z W) ⊗≫ ((assocInv X' (Y ⊗ Z) W ⊗ₘ 𝟙 A) ◁ (assoc (X' ⊗ (Y ⊗ Z)) W A ◁ ((𝟙 (X' ⊗ (Y ⊗ Z)) ⊗ₘ (𝟙 W ⊗ₘ g)) ◁ ((𝟙 (X' ⊗ (Y ⊗ Z)) ⊗ₘ runit W) ◁ (assocUnit X' (Y ⊗ Z) W).inv)))) ▷ ((assocInv X' Y Z ⊗ₘ 𝟙 W) ≫ assoc (X' ⊗ Y) Z W) ⊗≫ (assocInv X' (Y ⊗ Z) W ⊗ₘ 𝟙 A) ◁ ((assoc (X' ⊗ (Y ⊗ Z)) W A ◁ (𝟙 (X' ⊗ (Y ⊗ Z)) ⊗ₘ (𝟙 W ⊗ₘ g)) ◁ (blockInterchange (assocInv X' Y Z) (runit W)).hom) ▷ assoc (X' ⊗ Y) Z W) ⊗≫ (assocInv X' (Y ⊗ Z) W ⊗ₘ 𝟙 A) ◁ ((assoc (X' ⊗ (Y ⊗ Z)) W A ◁ ((blockInterchange (assocInv X' Y Z) (𝟙 W ⊗ₘ g)).hom ▷ (𝟙 ((X' ⊗ Y) ⊗ Z) ⊗ₘ runit W))) ▷ assoc (X' ⊗ Y) Z W) ⊗≫ (assocInv X' (Y ⊗ Z) W ⊗ₘ 𝟙 A) ◁ (((assocNatFirst (assocInv X' Y Z) W A).inv ▷ ((𝟙 ((X' ⊗ Y) ⊗ Z) ⊗ₘ (𝟙 W ⊗ₘ g)) ≫ (𝟙 ((X' ⊗ Y) ⊗ Z) ⊗ₘ runit W))) ▷ assoc (X' ⊗ Y) Z W) ⊗≫ ((assocInv X' (Y ⊗ Z) W ⊗ₘ 𝟙 A) ≫ ((assocInv X' Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 A)) ◁ ((assoc ((X' ⊗ Y) ⊗ Z) W A ≫ (𝟙 ((X' ⊗ Y) ⊗ Z) ⊗ₘ (𝟙 W ⊗ₘ g))) ◁ (k16Gen (X' ⊗ Y) Z (runit W)).inv) ⊗≫ ((assocInv X' (Y ⊗ Z) W ⊗ₘ 𝟙 A) ≫ ((assocInv X' Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 A)) ◁ (assoc ((X' ⊗ Y) ⊗ Z) W A ◁ ((k16Gen (X' ⊗ Y) Z (𝟙 W ⊗ₘ g)).inv ▷ (𝟙 (X' ⊗ Y) ⊗ₘ (𝟙 Z ⊗ₘ runit W)))) ⊗≫ ((assocInv X' (Y ⊗ Z) W ⊗ₘ 𝟙 A) ≫ ((assocInv X' Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 A)) ◁ ((pentagonator (X' ⊗ Y) Z W A).inv ▷ ((𝟙 (X' ⊗ Y) ⊗ₘ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ g))) ≫ (𝟙 (X' ⊗ Y) ⊗ₘ (𝟙 Z ⊗ₘ runit W)))) ⊗≫
        (tensorRightComp₃ (assocInv X' (Y ⊗ Z) W) (assocInv X' Y Z ⊗ₘ 𝟙 W) (assoc (X' ⊗ Y) Z W) A).hom ▷ (assoc (X' ⊗ Y) (Z ⊗ W) A ≫ (𝟙 (X' ⊗ Y) ⊗ₘ assoc Z W A) ≫ (𝟙 (X' ⊗ Y) ⊗ₘ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ g))) ≫ (𝟙 (X' ⊗ Y) ⊗ₘ (𝟙 Z ⊗ₘ runit W))) ⊗≫
        (((assocInv X' (Y ⊗ Z) W) ≫ (assocInv X' Y Z ⊗ₘ 𝟙 W) ≫ (assoc (X' ⊗ Y) Z W)) ⊗ₘ 𝟙 A) ◁ (assoc (X' ⊗ Y) (Z ⊗ W) A ◁ (tensorLeftComp₃ (X' ⊗ Y) (assoc Z W A) (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ g)) (𝟙 Z ⊗ₘ runit W)).hom) ⊗≫ 𝟙 _ := by
  rw [shiftCell_L3P]
  calc _ = 𝟙 _ ⊗≫ (assoc X' ((Y ⊗ Z) ⊗ W) A ◁ (((tensorLeftComp X' (𝟙 ((Y ⊗ Z) ⊗ W) ⊗ₘ g) (runit ((Y ⊗ Z) ⊗ W))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (evalWindow (Y ⊗ Z) W g).hom) ≫ (tensorLeftComp₃ X' (assoc (Y ⊗ Z) W A) (𝟙 (Y ⊗ Z) ⊗ₘ (𝟙 W ⊗ₘ g)) (𝟙 (Y ⊗ Z) ⊗ₘ runit W)).inv) ▷ assocInv X' (Y ⊗ Z) W)) ▷ ((assocInv X' Y Z ⊗ₘ 𝟙 W) ≫ assoc (X' ⊗ Y) Z W) ⊗≫ ((whiskerRightEquivCounit (assocCounit X' (Y ⊗ Z) W) A).inv ▷ (assoc X' ((Y ⊗ Z) ⊗ W) A ≫ (𝟙 X' ⊗ₘ assoc (Y ⊗ Z) W A) ≫ (𝟙 X' ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ (𝟙 W ⊗ₘ g))) ≫ (𝟙 X' ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ runit W)) ≫ assocInv X' (Y ⊗ Z) W)) ▷ ((assocInv X' Y Z ⊗ₘ 𝟙 W) ≫ assoc (X' ⊗ Y) Z W) ⊗≫ ((assocInv X' (Y ⊗ Z) W ⊗ₘ 𝟙 A) ◁ ((pentagonator X' (Y ⊗ Z) W A).hom ▷ ((𝟙 X' ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ (𝟙 W ⊗ₘ g))) ≫ (𝟙 X' ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ runit W)) ≫ assocInv X' (Y ⊗ Z) W))) ▷ ((assocInv X' Y Z ⊗ₘ 𝟙 W) ≫ assoc (X' ⊗ Y) Z W) ⊗≫ ((assocInv X' (Y ⊗ Z) W ⊗ₘ 𝟙 A) ◁ (assoc (X' ⊗ (Y ⊗ Z)) W A ◁ ((k16Gen X' (Y ⊗ Z) (𝟙 W ⊗ₘ g)).hom ▷ ((𝟙 X' ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ runit W)) ≫ assocInv X' (Y ⊗ Z) W)))) ▷ ((assocInv X' Y Z ⊗ₘ 𝟙 W) ≫ assoc (X' ⊗ Y) Z W) ⊗≫ ((assocInv X' (Y ⊗ Z) W ⊗ₘ 𝟙 A) ◁ (assoc (X' ⊗ (Y ⊗ Z)) W A ◁ ((𝟙 (X' ⊗ (Y ⊗ Z)) ⊗ₘ (𝟙 W ⊗ₘ g)) ◁ ((k16Gen X' (Y ⊗ Z) (runit W)).hom ▷ assocInv X' (Y ⊗ Z) W)))) ▷ ((assocInv X' Y Z ⊗ₘ 𝟙 W) ≫ assoc (X' ⊗ Y) Z W) ⊗≫ ((assocInv X' (Y ⊗ Z) W ⊗ₘ 𝟙 A) ◁ (assoc (X' ⊗ (Y ⊗ Z)) W A ◁ ((𝟙 (X' ⊗ (Y ⊗ Z)) ⊗ₘ (𝟙 W ⊗ₘ g)) ◁ ((𝟙 (X' ⊗ (Y ⊗ Z)) ⊗ₘ runit W) ◁ (assocUnit X' (Y ⊗ Z) W).inv)))) ▷ ((assocInv X' Y Z ⊗ₘ 𝟙 W) ≫ assoc (X' ⊗ Y) Z W) ⊗≫ (assocInv X' (Y ⊗ Z) W ⊗ₘ 𝟙 A) ◁ ((assoc (X' ⊗ (Y ⊗ Z)) W A ◁ (𝟙 (X' ⊗ (Y ⊗ Z)) ⊗ₘ (𝟙 W ⊗ₘ g)) ◁ (blockInterchange (assocInv X' Y Z) (runit W)).hom) ▷ assoc (X' ⊗ Y) Z W) ⊗≫ (assocInv X' (Y ⊗ Z) W ⊗ₘ 𝟙 A) ◁ ((assoc (X' ⊗ (Y ⊗ Z)) W A ◁ ((blockInterchange (assocInv X' Y Z) (𝟙 W ⊗ₘ g)).hom ▷ (𝟙 ((X' ⊗ Y) ⊗ Z) ⊗ₘ runit W))) ▷ assoc (X' ⊗ Y) Z W) ⊗≫ (assocInv X' (Y ⊗ Z) W ⊗ₘ 𝟙 A) ◁ (((assocNatFirst (assocInv X' Y Z) W A).inv ▷ ((𝟙 ((X' ⊗ Y) ⊗ Z) ⊗ₘ (𝟙 W ⊗ₘ g)) ≫ (𝟙 ((X' ⊗ Y) ⊗ Z) ⊗ₘ runit W))) ▷ assoc (X' ⊗ Y) Z W) ⊗≫ ((assocInv X' (Y ⊗ Z) W ⊗ₘ 𝟙 A) ≫ ((assocInv X' Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 A)) ◁ ((assoc ((X' ⊗ Y) ⊗ Z) W A ≫ (𝟙 ((X' ⊗ Y) ⊗ Z) ⊗ₘ (𝟙 W ⊗ₘ g))) ◁ (k16Gen (X' ⊗ Y) Z (runit W)).inv) ⊗≫ ((assocInv X' (Y ⊗ Z) W ⊗ₘ 𝟙 A) ≫ ((assocInv X' Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 A)) ◁ (assoc ((X' ⊗ Y) ⊗ Z) W A ◁ ((k16Gen (X' ⊗ Y) Z (𝟙 W ⊗ₘ g)).inv ▷ (𝟙 (X' ⊗ Y) ⊗ₘ (𝟙 Z ⊗ₘ runit W)))) ⊗≫ ((assocInv X' (Y ⊗ Z) W ⊗ₘ 𝟙 A) ≫ ((assocInv X' Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 A)) ◁ ((pentagonator (X' ⊗ Y) Z W A).inv ▷ ((𝟙 (X' ⊗ Y) ⊗ₘ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ g))) ≫ (𝟙 (X' ⊗ Y) ⊗ₘ (𝟙 Z ⊗ₘ runit W)))) ⊗≫
        (𝟙 _ ⊗≫ (((assocInv X' (Y ⊗ Z) W) ⊗ₘ 𝟙 A) ≫ ((assocInv X' Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 A)) ◁ ((((assoc (X' ⊗ Y) Z W) ⊗ₘ 𝟙 A) ≫ assoc (X' ⊗ Y) (Z ⊗ W) A) ◁ ((tensorLeftComp₃ (X' ⊗ Y) (assoc Z W A) (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ g)) (𝟙 Z ⊗ₘ runit W)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (X' ⊗ Y)) ×ₘ (evalWindow Z W g).inv) ≫ (tensorLeftComp (X' ⊗ Y) (𝟙 (Z ⊗ W) ⊗ₘ g) (runit (Z ⊗ W))).inv)) ⊗≫ (tensorRightComp₃ (assocInv X' (Y ⊗ Z) W) (assocInv X' Y Z ⊗ₘ 𝟙 W) (assoc (X' ⊗ Y) Z W) A).hom ▷ (assoc (X' ⊗ Y) (Z ⊗ W) A ≫ (𝟙 (X' ⊗ Y) ⊗ₘ (𝟙 (Z ⊗ W) ⊗ₘ g)) ≫ (𝟙 (X' ⊗ Y) ⊗ₘ runit (Z ⊗ W))) ⊗≫ (((assocInv X' (Y ⊗ Z) W) ≫ (assocInv X' Y Z ⊗ₘ 𝟙 W) ≫ (assoc (X' ⊗ Y) Z W)) ⊗ₘ 𝟙 A) ◁ (assoc (X' ⊗ Y) (Z ⊗ W) A ◁ ((tensorLeftComp (X' ⊗ Y) (𝟙 (Z ⊗ W) ⊗ₘ g) (runit (Z ⊗ W))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (X' ⊗ Y)) ×ₘ (evalWindow Z W g).hom))) ⊗≫ 𝟙 _ :
      (((assocInv X' (Y ⊗ Z) W) ⊗ₘ 𝟙 A) ≫ ((assocInv X' Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 A)) ≫ ((((assoc (X' ⊗ Y) Z W) ⊗ₘ 𝟙 A) ≫ assoc (X' ⊗ Y) (Z ⊗ W) A) ≫ (𝟙 (X' ⊗ Y) ⊗ₘ assoc Z W A) ≫ (𝟙 (X' ⊗ Y) ⊗ₘ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ g))) ≫ (𝟙 (X' ⊗ Y) ⊗ₘ (𝟙 Z ⊗ₘ runit W))) ⟶ (((assocInv X' (Y ⊗ Z) W) ≫ (assocInv X' Y Z ⊗ₘ 𝟙 W) ≫ (assoc (X' ⊗ Y) Z W)) ⊗ₘ 𝟙 A) ≫ (assoc (X' ⊗ Y) (Z ⊗ W) A ≫ (𝟙 (X' ⊗ Y) ⊗ₘ (assoc Z W A ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ g)) ≫ (𝟙 Z ⊗ₘ runit W))))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [tensorLeftComp₃_window_reopen]
        bicategory

/-- `U_f ⊗ e.hom` then `U_f ⊗ e.inv` is the identity (`⊗` on 2-cells with identity first component, at an iso). -/
@[reassoc]
theorem map₂_fst_id_hom_inv {X X' Y Y' : B} (f : X ⟶ X') {g g' : Y ⟶ Y'} (e : g ≅ g') :
    ((tensorFun B).map₂ (𝟙 f ×ₘ e.hom) ≫ (tensorFun B).map₂ (𝟙 f ×ₘ e.inv) :
        (tensorFun B).map (f ×ₘ g) ⟶ (tensorFun B).map (f ×ₘ g)) = 𝟙 _ := by
  rw [← map₂_fst_id_comp, Iso.hom_inv_id, show (𝟙 f ×ₘ 𝟙 g : (f, g) ⟶ (f, g)) = 𝟙 (f, g) from rfl, PrelaxFunctor.map₂_id]

/-- `U_f ⊗ e.inv` then `U_f ⊗ e.hom` is the identity. -/
@[reassoc]
theorem map₂_fst_id_inv_hom {X X' Y Y' : B} (f : X ⟶ X') {g g' : Y ⟶ Y'} (e : g ≅ g') :
    ((tensorFun B).map₂ (𝟙 f ×ₘ e.inv) ≫ (tensorFun B).map₂ (𝟙 f ×ₘ e.hom) :
        (tensorFun B).map (f ×ₘ g') ⟶ (tensorFun B).map (f ×ₘ g')) = 𝟙 _ := by
  rw [← map₂_fst_id_comp, Iso.inv_hom_id, show (𝟙 f ×ₘ 𝟙 g' : (f, g') ⟶ (f, g')) = 𝟙 (f, g') from rfl, PrelaxFunctor.map₂_id]

/-- **`k16Gen` at a three-letter composite, letterwise.** The 3-merge `tensorLeftComp₃ (X⊗Y) f g h`, `k16Gen X Y (f ⊙ g ⊙ h)⁻¹` and the split
of `U_X ⊗ (U_Y ⊗ (f ⊙ g ⊙ h))` into `U_X ⊗ (U_Y ⊗ f) ⊙ U_X ⊗ (U_Y ⊗ g) ⊙ U_X ⊗ (U_Y ⊗ h)` compose to the three letterwise cells
`k16Gen X Y h⁻¹` under `U_{X⊗Y} ⊗ f ⊙ U_{X⊗Y} ⊗ g`, `k16Gen X Y g⁻¹` under `U_{X⊗Y} ⊗ f`, `k16Gen X Y f⁻¹`. Proof: `k16Gen_comp_inv` at
`(f, g ⊙ h)` and at `(g, h)`; the 2-splits at their heads cancel the 3-merge, their merges behind `a` cancel the F-split
(`tensorLeftComp₃ = whiskerLeftIso _ tensorLeftComp ≪≫ tensorLeftComp`, the naturality `tensorLeftComp_natural_right` of the merge in its
second letter). -/
theorem k16Gen_comp₃_inv (X Y : B) {Z₀ Z₁ Z₂ Z₃ : B} (f : Z₀ ⟶ Z₁) (g : Z₁ ⟶ Z₂) (h : Z₂ ⟶ Z₃) :
    (tensorLeftComp₃ (X ⊗ Y) f g h).hom ▷ assoc X Y Z₃ ≫ (k16Gen X Y (f ≫ g ≫ h)).inv ≫
        assoc X Y Z₀ ◁ ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorLeftComp₃ Y f g h).inv) ≫
          (tensorLeftComp₃ X (𝟙 Y ⊗ₘ f) (𝟙 Y ⊗ₘ g) (𝟙 Y ⊗ₘ h)).inv) =
      𝟙 _ ⊗≫ ((𝟙 (X ⊗ Y) ⊗ₘ f) ≫ (𝟙 (X ⊗ Y) ⊗ₘ g)) ◁ (k16Gen X Y h).inv ⊗≫
        (𝟙 (X ⊗ Y) ⊗ₘ f) ◁ ((k16Gen X Y g).inv ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ h))) ⊗≫
        (k16Gen X Y f).inv ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ g)) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ h))) ⊗≫ 𝟙 _ := by
  rw [k16Gen_comp_inv X Y f (g ≫ h), k16Gen_comp_inv X Y g h]
  simp only [tensorLeftComp₃, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, comp_whiskerRight,
    whiskerLeft_comp, Category.assoc]
  -- the head: the 2-splits of k16Gen_comp_inv against the 3-merge
  rw [hom_inv_whiskerRight_assoc, associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, hom_inv_whiskerRight,
    whiskerLeft_id, Category.id_comp]
  -- the tail: the merges of k16Gen_comp_inv behind `a` against the F-split
  have hN : ((tensorLeftComp X (𝟙 Y ⊗ₘ g) (𝟙 Y ⊗ₘ h)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorLeftComp Y g h).hom)) ≫
      ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorLeftComp Y g h).inv) ≫ (tensorLeftComp X (𝟙 Y ⊗ₘ g) (𝟙 Y ⊗ₘ h)).inv) = 𝟙 _ := by
    rw [Category.assoc, map₂_fst_id_hom_inv_assoc, Iso.hom_inv_id]
  slice_lhs 13 14 => rw [map₂_fst_id_comp, whiskerLeft_comp, ← Category.assoc, ← whiskerLeft_comp, map₂_fst_id_hom_inv, whiskerLeft_id,
    Category.id_comp]
  slice_lhs 12 13 => rw [← whiskerLeft_comp, ← DualPair.tensorLeftComp_natural_right, whiskerLeft_comp]
  slice_lhs 13 14 => rw [whiskerLeft_hom_inv]
  simp only [Category.id_comp]
  slice_lhs 7 8 => rw [← whiskerLeft_comp, ← whiskerLeft_comp]
  slice_lhs 11 12 => rw [← whiskerLeft_comp, ← whiskerLeft_comp]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, associator_naturality_right_assoc]
  slice_lhs 10 11 => rw [← whiskerLeft_comp, ← whiskerLeft_comp, hN, whiskerLeft_id, whiskerLeft_id]
  simp only [Category.comp_id]
  bicategory

end Cattrace.MonoidalBicategory
