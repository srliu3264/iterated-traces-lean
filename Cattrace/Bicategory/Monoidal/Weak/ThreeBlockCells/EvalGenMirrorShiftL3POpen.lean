import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenMirrorShiftAssocInvCell
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCellsComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCellsNatural
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural

/-!
# The S-window transport past `L3P`, letterwise: the bricks of K1 (`post_link_assoc_k1`)

For `lem_three_block_openings_eval_link_post_assoc_k1` (EVAL_LINK_PLAN.md §5e-(I'), (K1); rightB's precisions of 2026-11-15 01:5xZ). The bottom
route of the evaluation link carries the S-window of the pair `(X', (Y⊗Z)⊗W)` past `L3P = a•_{X',Y⊗Z,W} ⊙ (a•_{X',Y,Z} ⊗ U_W) ⊙ a_{X'⊗Y,Z,W}`
(`shiftCellMirror L3P g`, in letters `shiftCell_L3P_mirror`), re-opens the window of `(Z, W)` inside `U_{X'⊗Y} ⊗ (−)` (`tensorRightComp`, `evalWindowMirror Z W g`),
and passes the composite letter `W₂ = a_{Z,W,A} ⊙ (U_Z ⊗ (U_W ⊗ g)) ⊙ (U_Z ⊗ r_W)` through `a_{X',Y,−}` by `k6Gen X' Y W₂⁻¹` before splitting
it again. Three generic facts turn this into the LETTERWISE transport:
* `tensorLeftComp₃_window_reopen_mirror`: the thirteenth letter of `shiftCell_L3P_mirror` (the window of `(Z, W)` CLOSED: the 3-merge, `evalWindowMirror⁻¹`,
  the 2-split) followed by the merge `tensorLeftComp₃` of the three boxes and the re-opening (the 2-merge, `evalWindowMirror`) is `tensorLeftComp₃`
  on the three OPEN letters followed by the 3-merge alone — one `whisker_exchange` and the cancellation of `tensorRightComp` and `evalWindowMirror`.
* `shiftCell_L3P_open_mirror`: `shiftCellMirror L3P g` followed by the re-opening is the first twelve letters of `shiftCell_L3P_mirror`, `tensorLeftComp₃` on the
  open letters, and the 3-merge `tensorRightComp₃ (X'⊗Y) a_{Z,W,A} (U⊗(U⊗g)) (U⊗r_W)`.
* `k16Gen_comp₃_inv_mirror`: the 3-merge, `k6Gen X Y (f ⊙ g ⊙ h)⁻¹` and the split of `U_X ⊗ (U_Y ⊗ (f ⊙ g ⊙ h))` into its three letters compose to
  the three letterwise `k6Gen X Y (−)⁻¹` (last letter first) — `k6Gen_comp_inv` (SlotCellsComp2) twice, the tensorators of the two splits
  cancelling the 3-merge and the F-split (`tensorRightComp₃` is the iterated `tensorRightComp`; `tensorRightComp_natural_right`).
Over `[MonoidalBicategoryWeak B]`. G1 hand EG under the text protocol for G2, 2026-11-15.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **The closed window re-opened cancels to the 3-merge.** Under `U_Q ⊗ (−)` the window of `(Z, W)` for `g : A ⟶ I` is closed
(`tensorRightComp₃ Q (a_{Z,W,A}) (U⊗(U⊗g)) (U⊗r_W)`, `U_Q ⊗ evalWindowMirror⁻¹`, `tensorRightComp⁻¹`: the thirteenth letter of `shiftCell_L3P_mirror`), the three
boxes `ℓ₁ ⊗ U_A`, `ℓ₂ ⊗ U_A`, `ℓ₃ ⊗ U_A` are merged (`tensorLeftComp₃`), and the window is re-opened (`tensorRightComp`, `U_Q ⊗ evalWindowMirror`):
the result is `tensorLeftComp₃` on the three OPEN letters followed by the 3-merge. Proof: `whisker_exchange` of the merge with the window
cells (they act on different factors), then `tensorRightComp⁻¹ ≫ tensorRightComp` and `evalWindowMirror⁻¹ ≫ evalWindowMirror` cancel. -/
theorem tensorLeftComp₃_window_reopen_mirror {P₀ P₁ P₂ Q Z W A : B} (ℓ₁ : P₀ ⟶ P₁) (ℓ₂ : P₁ ⟶ P₂) (ℓ₃ : P₂ ⟶ (W ⊗ Z) ⊗ Q)
    (g : A ⟶ unitObj B) :
    (𝟙 _ ⊗≫ ((𝟙 A ⊗ₘ ℓ₁) ≫ (𝟙 A ⊗ₘ ℓ₂)) ◁ (((𝟙 A ⊗ₘ ℓ₃) ≫ assocInv A (W ⊗ Z) Q) ◁ ((tensorRightComp₃ (assocInv A W Z) ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) (lunit W ⊗ₘ 𝟙 Z) Q).hom ≫ (tensorFun B).map₂ ((evalWindowMirror Z W g).inv ×ₘ 𝟙 (𝟙 Q)) ≫ (tensorRightComp (g ⊗ₘ 𝟙 (W ⊗ Z)) (lunit (W ⊗ Z)) Q).inv)) ⊗≫ (tensorLeftComp₃ A ℓ₁ ℓ₂ ℓ₃).hom ▷ (assocInv A (W ⊗ Z) Q ≫ ((g ⊗ₘ 𝟙 (W ⊗ Z)) ⊗ₘ 𝟙 Q) ≫ (lunit (W ⊗ Z) ⊗ₘ 𝟙 Q)) ⊗≫ (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ ℓ₃)) ◁ (assocInv A (W ⊗ Z) Q ◁ ((tensorRightComp (g ⊗ₘ 𝟙 (W ⊗ Z)) (lunit (W ⊗ Z)) Q).hom ≫ (tensorFun B).map₂ ((evalWindowMirror Z W g).hom ×ₘ 𝟙 (𝟙 Q)))) ⊗≫ 𝟙 _ :
      ((𝟙 A ⊗ₘ ℓ₁) ≫ (𝟙 A ⊗ₘ ℓ₂)) ≫ (((𝟙 A ⊗ₘ ℓ₃) ≫ assocInv A (W ⊗ Z) Q) ≫ (assocInv A W Z ⊗ₘ 𝟙 Q) ≫ (((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Q) ≫ ((lunit W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Q)) ⟶ (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ ℓ₃)) ≫ (assocInv A (W ⊗ Z) Q ≫ ((assocInv A W Z ≫ ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (lunit W ⊗ₘ 𝟙 Z)) ⊗ₘ 𝟙 Q))) =
    (𝟙 _ ⊗≫ (tensorLeftComp₃ A ℓ₁ ℓ₂ ℓ₃).hom ▷ (assocInv A (W ⊗ Z) Q ≫ (assocInv A W Z ⊗ₘ 𝟙 Q) ≫ (((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Q) ≫ ((lunit W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Q)) ⊗≫ (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ ℓ₃)) ◁ (assocInv A (W ⊗ Z) Q ◁ (tensorRightComp₃ (assocInv A W Z) ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) (lunit W ⊗ₘ 𝟙 Z) Q).hom) ⊗≫ 𝟙 _ :
      ((𝟙 A ⊗ₘ ℓ₁) ≫ (𝟙 A ⊗ₘ ℓ₂)) ≫ (((𝟙 A ⊗ₘ ℓ₃) ≫ assocInv A (W ⊗ Z) Q) ≫ (assocInv A W Z ⊗ₘ 𝟙 Q) ≫ (((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Q) ≫ ((lunit W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Q)) ⟶ (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ ℓ₃)) ≫ (assocInv A (W ⊗ Z) Q ≫ ((assocInv A W Z ≫ ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (lunit W ⊗ₘ 𝟙 Z)) ⊗ₘ 𝟙 Q))) := by
  have hc : (tensorRightComp₃ (assocInv A W Z) ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) (lunit W ⊗ₘ 𝟙 Z) Q).hom ≫ (tensorFun B).map₂ ((evalWindowMirror Z W g).inv ×ₘ 𝟙 (𝟙 Q)) ≫ (tensorRightComp (g ⊗ₘ 𝟙 (W ⊗ Z)) (lunit (W ⊗ Z)) Q).inv ≫ ((tensorRightComp (g ⊗ₘ 𝟙 (W ⊗ Z)) (lunit (W ⊗ Z)) Q).hom ≫ (tensorFun B).map₂ ((evalWindowMirror Z W g).hom ×ₘ 𝟙 (𝟙 Q))) = (tensorRightComp₃ (assocInv A W Z) ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) (lunit W ⊗ₘ 𝟙 Z) Q).hom := by
    simp only [Iso.inv_hom_id_assoc]
    rw [← map₂_snd_id_comp, Iso.inv_hom_id,
      show (𝟙 (assocInv A W Z ≫ ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (lunit W ⊗ₘ 𝟙 Z)) ×ₘ 𝟙 (𝟙 Q) : (assocInv A W Z ≫ ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (lunit W ⊗ₘ 𝟙 Z), 𝟙 Q) ⟶ (assocInv A W Z ≫ ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (lunit W ⊗ₘ 𝟙 Z), 𝟙 Q)) = 𝟙 (assocInv A W Z ≫ ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (lunit W ⊗ₘ 𝟙 Z), 𝟙 Q) from rfl,
      PrelaxFunctor.map₂_id, Category.comp_id]
  calc _ = 𝟙 _ ⊗≫ (((𝟙 A ⊗ₘ ℓ₁) ≫ (𝟙 A ⊗ₘ ℓ₂) ≫ (𝟙 A ⊗ₘ ℓ₃)) ◁ (assocInv A (W ⊗ Z) Q ◁ ((tensorRightComp₃ (assocInv A W Z) ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) (lunit W ⊗ₘ 𝟙 Z) Q).hom ≫ (tensorFun B).map₂ ((evalWindowMirror Z W g).inv ×ₘ 𝟙 (𝟙 Q)) ≫ (tensorRightComp (g ⊗ₘ 𝟙 (W ⊗ Z)) (lunit (W ⊗ Z)) Q).inv)) ≫ (tensorLeftComp₃ A ℓ₁ ℓ₂ ℓ₃).hom ▷ (assocInv A (W ⊗ Z) Q ≫ ((g ⊗ₘ 𝟙 (W ⊗ Z)) ⊗ₘ 𝟙 Q) ≫ (lunit (W ⊗ Z) ⊗ₘ 𝟙 Q))) ⊗≫ (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ ℓ₃)) ◁ (assocInv A (W ⊗ Z) Q ◁ ((tensorRightComp (g ⊗ₘ 𝟙 (W ⊗ Z)) (lunit (W ⊗ Z)) Q).hom ≫ (tensorFun B).map₂ ((evalWindowMirror Z W g).hom ×ₘ 𝟙 (𝟙 Q)))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((tensorLeftComp₃ A ℓ₁ ℓ₂ ℓ₃).hom ▷ (assocInv A (W ⊗ Z) Q ≫ (assocInv A W Z ⊗ₘ 𝟙 Q) ≫ (((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Q) ≫ ((lunit W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Q)) ≫ (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ ℓ₃)) ◁ (assocInv A (W ⊗ Z) Q ◁ ((tensorRightComp₃ (assocInv A W Z) ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) (lunit W ⊗ₘ 𝟙 Z) Q).hom ≫ (tensorFun B).map₂ ((evalWindowMirror Z W g).inv ×ₘ 𝟙 (𝟙 Q)) ≫ (tensorRightComp (g ⊗ₘ 𝟙 (W ⊗ Z)) (lunit (W ⊗ Z)) Q).inv))) ⊗≫ (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ ℓ₃)) ◁ (assocInv A (W ⊗ Z) Q ◁ ((tensorRightComp (g ⊗ₘ 𝟙 (W ⊗ Z)) (lunit (W ⊗ Z)) Q).hom ≫ (tensorFun B).map₂ ((evalWindowMirror Z W g).hom ×ₘ 𝟙 (𝟙 Q)))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (tensorLeftComp₃ A ℓ₁ ℓ₂ ℓ₃).hom ▷ (assocInv A (W ⊗ Z) Q ≫ (assocInv A W Z ⊗ₘ 𝟙 Q) ≫ (((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Q) ≫ ((lunit W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Q)) ⊗≫ (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂ ≫ ℓ₃)) ◁ (assocInv A (W ⊗ Z) Q ◁ ((tensorRightComp₃ (assocInv A W Z) ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) (lunit W ⊗ₘ 𝟙 Z) Q).hom ≫ (tensorFun B).map₂ ((evalWindowMirror Z W g).inv ×ₘ 𝟙 (𝟙 Q)) ≫ (tensorRightComp (g ⊗ₘ 𝟙 (W ⊗ Z)) (lunit (W ⊗ Z)) Q).inv ≫ ((tensorRightComp (g ⊗ₘ 𝟙 (W ⊗ Z)) (lunit (W ⊗ Z)) Q).hom ≫ (tensorFun B).map₂ ((evalWindowMirror Z W g).hom ×ₘ 𝟙 (𝟙 Q))))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [hc]

/-- **`shiftCellMirror L3P g` followed by the re-opening of the window of `(Z, W)`, letterwise**: the first twelve letters of `shiftCell_L3P_mirror`
(the window of `(Y⊗Z, W)` opened inside `U_{X'} ⊗ (−)`, the counit of `a• ⊗ U`, the pentagonator at `(X', Y⊗Z, W, A)`, `k6Gen X' (Y⊗Z)` at
`U_W ⊗ g` and at `r_W`, the unit of `a`, the two `blockInterchange`s and `assocNatFirst⁻¹` of `a•_{X',Y,Z} ⊗ U_W`, `k6Gen (X'⊗Y) Z⁻¹` at `r_W`
and at `U_W ⊗ g`, the pentagonator at `(X'⊗Y, Z, W, A)` inverted), then `tensorLeftComp₃` on the three OPEN letters `U_{X'⊗Y} ⊗ a_{Z,W,A}`,
`U_{X'⊗Y} ⊗ (U_Z ⊗ (U_W ⊗ g))`, `U_{X'⊗Y} ⊗ (U_Z ⊗ r_W)`, then the 3-merge `tensorRightComp₃`. Proof: `shiftCell_L3P_mirror`, then
`tensorLeftComp₃_window_reopen_mirror` on its last two letters and the re-opening. -/
theorem shiftCell_L3P_open_mirror (X' Y Z W : B) {A : B} (g : A ⟶ unitObj B) :
    shiftCellMirror (assoc W (Z ⊗ Y) X' ≫ (𝟙 W ⊗ₘ assoc Z Y X') ≫ assocInv W Z (Y ⊗ X')) g ≫
        (𝟙 A ⊗ₘ ((assoc W (Z ⊗ Y) X') ≫ (𝟙 W ⊗ₘ assoc Z Y X') ≫ (assocInv W Z (Y ⊗ X')))) ◁ (assocInv A (W ⊗ Z) (Y ⊗ X') ◁ ((tensorRightComp (g ⊗ₘ 𝟙 (W ⊗ Z)) (lunit (W ⊗ Z)) (Y ⊗ X')).hom ≫ (tensorFun B).map₂ ((evalWindowMirror Z W g).hom ×ₘ 𝟙 (𝟙 (Y ⊗ X'))))) =
      𝟙 _ ⊗≫
        (assocInv A (W ⊗ (Z ⊗ Y)) X' ◁ (((tensorRightComp (g ⊗ₘ 𝟙 (W ⊗ (Z ⊗ Y))) (lunit (W ⊗ (Z ⊗ Y))) X').hom ≫ (tensorFun B).map₂ ((evalWindowMirror (Z ⊗ Y) W g).hom ×ₘ 𝟙 (𝟙 X')) ≫ (tensorRightComp₃ (assocInv A W (Z ⊗ Y)) ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 (Z ⊗ Y)) (lunit W ⊗ₘ 𝟙 (Z ⊗ Y)) X').inv) ▷ assoc W (Z ⊗ Y) X')) ▷ ((𝟙 W ⊗ₘ assoc Z Y X') ≫ assocInv W Z (Y ⊗ X')) ⊗≫ ((whiskerLeftEquivCounit A (assocUnit W (Z ⊗ Y) X').symm).inv ▷ (assocInv A (W ⊗ (Z ⊗ Y)) X' ≫ (assocInv A W (Z ⊗ Y) ⊗ₘ 𝟙 X') ≫ (((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 (Z ⊗ Y)) ⊗ₘ 𝟙 X') ≫ ((lunit W ⊗ₘ 𝟙 (Z ⊗ Y)) ⊗ₘ 𝟙 X') ≫ assoc W (Z ⊗ Y) X')) ▷ ((𝟙 W ⊗ₘ assoc Z Y X') ≫ assocInv W Z (Y ⊗ X')) ⊗≫ ((𝟙 A ⊗ₘ assoc W (Z ⊗ Y) X') ◁ ((pentRev A W (Z ⊗ Y) X').hom ▷ ((((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 (Z ⊗ Y)) ⊗ₘ 𝟙 X') ≫ ((lunit W ⊗ₘ 𝟙 (Z ⊗ Y)) ⊗ₘ 𝟙 X') ≫ assoc W (Z ⊗ Y) X'))) ▷ ((𝟙 W ⊗ₘ assoc Z Y X') ≫ assocInv W Z (Y ⊗ X')) ⊗≫ ((𝟙 A ⊗ₘ assoc W (Z ⊗ Y) X') ◁ (assocInv A W ((Z ⊗ Y) ⊗ X') ◁ ((k6Gen (g ⊗ₘ 𝟙 W) (Z ⊗ Y) X').hom ▷ (((lunit W ⊗ₘ 𝟙 (Z ⊗ Y)) ⊗ₘ 𝟙 X') ≫ assoc W (Z ⊗ Y) X')))) ▷ ((𝟙 W ⊗ₘ assoc Z Y X') ≫ assocInv W Z (Y ⊗ X')) ⊗≫ ((𝟙 A ⊗ₘ assoc W (Z ⊗ Y) X') ◁ (assocInv A W ((Z ⊗ Y) ⊗ X') ◁ (((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 ((Z ⊗ Y) ⊗ X')) ◁ ((k6Gen (lunit W) (Z ⊗ Y) X').hom ▷ assoc W (Z ⊗ Y) X')))) ▷ ((𝟙 W ⊗ₘ assoc Z Y X') ≫ assocInv W Z (Y ⊗ X')) ⊗≫ ((𝟙 A ⊗ₘ assoc W (Z ⊗ Y) X') ◁ (assocInv A W ((Z ⊗ Y) ⊗ X') ◁ (((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 ((Z ⊗ Y) ⊗ X')) ◁ ((lunit W ⊗ₘ 𝟙 ((Z ⊗ Y) ⊗ X')) ◁ (assocCounit W (Z ⊗ Y) X').hom)))) ▷ ((𝟙 W ⊗ₘ assoc Z Y X') ≫ assocInv W Z (Y ⊗ X')) ⊗≫ (𝟙 A ⊗ₘ assoc W (Z ⊗ Y) X') ◁ ((assocInv A W ((Z ⊗ Y) ⊗ X') ◁ ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 ((Z ⊗ Y) ⊗ X')) ◁ (blockInterchange (lunit W) (assoc Z Y X')).inv) ▷ assocInv W Z (Y ⊗ X')) ⊗≫ (𝟙 A ⊗ₘ assoc W (Z ⊗ Y) X') ◁ ((assocInv A W ((Z ⊗ Y) ⊗ X') ◁ ((blockInterchange (g ⊗ₘ 𝟙 W) (assoc Z Y X')).inv ▷ (lunit W ⊗ₘ 𝟙 (Z ⊗ (Y ⊗ X'))))) ▷ assocInv W Z (Y ⊗ X')) ⊗≫ (𝟙 A ⊗ₘ assoc W (Z ⊗ Y) X') ◁ (((assocInvNatLast A W (assoc Z Y X')).inv ▷ (((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 (Z ⊗ (Y ⊗ X'))) ≫ (lunit W ⊗ₘ 𝟙 (Z ⊗ (Y ⊗ X'))))) ▷ assocInv W Z (Y ⊗ X')) ⊗≫ ((𝟙 A ⊗ₘ assoc W (Z ⊗ Y) X') ≫ (𝟙 A ⊗ₘ (𝟙 W ⊗ₘ assoc Z Y X'))) ◁ ((assocInv A W (Z ⊗ (Y ⊗ X')) ≫ ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 (Z ⊗ (Y ⊗ X')))) ◁ (k6Gen (lunit W) Z (Y ⊗ X')).inv) ⊗≫ ((𝟙 A ⊗ₘ assoc W (Z ⊗ Y) X') ≫ (𝟙 A ⊗ₘ (𝟙 W ⊗ₘ assoc Z Y X'))) ◁ (assocInv A W (Z ⊗ (Y ⊗ X')) ◁ ((k6Gen (g ⊗ₘ 𝟙 W) Z (Y ⊗ X')).inv ▷ ((lunit W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 (Y ⊗ X')))) ⊗≫ ((𝟙 A ⊗ₘ assoc W (Z ⊗ Y) X') ≫ (𝟙 A ⊗ₘ (𝟙 W ⊗ₘ assoc Z Y X'))) ◁ ((pentRev A W Z (Y ⊗ X')).inv ▷ ((((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 (Y ⊗ X')) ≫ ((lunit W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 (Y ⊗ X')))) ⊗≫
        (tensorLeftComp₃ A (assoc W (Z ⊗ Y) X') (𝟙 W ⊗ₘ assoc Z Y X') (assocInv W Z (Y ⊗ X'))).hom ▷ (assocInv A (W ⊗ Z) (Y ⊗ X') ≫ (assocInv A W Z ⊗ₘ 𝟙 (Y ⊗ X')) ≫ (((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 (Y ⊗ X')) ≫ ((lunit W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 (Y ⊗ X'))) ⊗≫
        (𝟙 A ⊗ₘ ((assoc W (Z ⊗ Y) X') ≫ (𝟙 W ⊗ₘ assoc Z Y X') ≫ (assocInv W Z (Y ⊗ X')))) ◁ (assocInv A (W ⊗ Z) (Y ⊗ X') ◁ (tensorRightComp₃ (assocInv A W Z) ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) (lunit W ⊗ₘ 𝟙 Z) (Y ⊗ X')).hom) ⊗≫ 𝟙 _ := by
  rw [shiftCell_L3P_mirror]
  calc _ = 𝟙 _ ⊗≫ (assocInv A (W ⊗ (Z ⊗ Y)) X' ◁ (((tensorRightComp (g ⊗ₘ 𝟙 (W ⊗ (Z ⊗ Y))) (lunit (W ⊗ (Z ⊗ Y))) X').hom ≫ (tensorFun B).map₂ ((evalWindowMirror (Z ⊗ Y) W g).hom ×ₘ 𝟙 (𝟙 X')) ≫ (tensorRightComp₃ (assocInv A W (Z ⊗ Y)) ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 (Z ⊗ Y)) (lunit W ⊗ₘ 𝟙 (Z ⊗ Y)) X').inv) ▷ assoc W (Z ⊗ Y) X')) ▷ ((𝟙 W ⊗ₘ assoc Z Y X') ≫ assocInv W Z (Y ⊗ X')) ⊗≫ ((whiskerLeftEquivCounit A (assocUnit W (Z ⊗ Y) X').symm).inv ▷ (assocInv A (W ⊗ (Z ⊗ Y)) X' ≫ (assocInv A W (Z ⊗ Y) ⊗ₘ 𝟙 X') ≫ (((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 (Z ⊗ Y)) ⊗ₘ 𝟙 X') ≫ ((lunit W ⊗ₘ 𝟙 (Z ⊗ Y)) ⊗ₘ 𝟙 X') ≫ assoc W (Z ⊗ Y) X')) ▷ ((𝟙 W ⊗ₘ assoc Z Y X') ≫ assocInv W Z (Y ⊗ X')) ⊗≫ ((𝟙 A ⊗ₘ assoc W (Z ⊗ Y) X') ◁ ((pentRev A W (Z ⊗ Y) X').hom ▷ ((((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 (Z ⊗ Y)) ⊗ₘ 𝟙 X') ≫ ((lunit W ⊗ₘ 𝟙 (Z ⊗ Y)) ⊗ₘ 𝟙 X') ≫ assoc W (Z ⊗ Y) X'))) ▷ ((𝟙 W ⊗ₘ assoc Z Y X') ≫ assocInv W Z (Y ⊗ X')) ⊗≫ ((𝟙 A ⊗ₘ assoc W (Z ⊗ Y) X') ◁ (assocInv A W ((Z ⊗ Y) ⊗ X') ◁ ((k6Gen (g ⊗ₘ 𝟙 W) (Z ⊗ Y) X').hom ▷ (((lunit W ⊗ₘ 𝟙 (Z ⊗ Y)) ⊗ₘ 𝟙 X') ≫ assoc W (Z ⊗ Y) X')))) ▷ ((𝟙 W ⊗ₘ assoc Z Y X') ≫ assocInv W Z (Y ⊗ X')) ⊗≫ ((𝟙 A ⊗ₘ assoc W (Z ⊗ Y) X') ◁ (assocInv A W ((Z ⊗ Y) ⊗ X') ◁ (((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 ((Z ⊗ Y) ⊗ X')) ◁ ((k6Gen (lunit W) (Z ⊗ Y) X').hom ▷ assoc W (Z ⊗ Y) X')))) ▷ ((𝟙 W ⊗ₘ assoc Z Y X') ≫ assocInv W Z (Y ⊗ X')) ⊗≫ ((𝟙 A ⊗ₘ assoc W (Z ⊗ Y) X') ◁ (assocInv A W ((Z ⊗ Y) ⊗ X') ◁ (((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 ((Z ⊗ Y) ⊗ X')) ◁ ((lunit W ⊗ₘ 𝟙 ((Z ⊗ Y) ⊗ X')) ◁ (assocCounit W (Z ⊗ Y) X').hom)))) ▷ ((𝟙 W ⊗ₘ assoc Z Y X') ≫ assocInv W Z (Y ⊗ X')) ⊗≫ (𝟙 A ⊗ₘ assoc W (Z ⊗ Y) X') ◁ ((assocInv A W ((Z ⊗ Y) ⊗ X') ◁ ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 ((Z ⊗ Y) ⊗ X')) ◁ (blockInterchange (lunit W) (assoc Z Y X')).inv) ▷ assocInv W Z (Y ⊗ X')) ⊗≫ (𝟙 A ⊗ₘ assoc W (Z ⊗ Y) X') ◁ ((assocInv A W ((Z ⊗ Y) ⊗ X') ◁ ((blockInterchange (g ⊗ₘ 𝟙 W) (assoc Z Y X')).inv ▷ (lunit W ⊗ₘ 𝟙 (Z ⊗ (Y ⊗ X'))))) ▷ assocInv W Z (Y ⊗ X')) ⊗≫ (𝟙 A ⊗ₘ assoc W (Z ⊗ Y) X') ◁ (((assocInvNatLast A W (assoc Z Y X')).inv ▷ (((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 (Z ⊗ (Y ⊗ X'))) ≫ (lunit W ⊗ₘ 𝟙 (Z ⊗ (Y ⊗ X'))))) ▷ assocInv W Z (Y ⊗ X')) ⊗≫ ((𝟙 A ⊗ₘ assoc W (Z ⊗ Y) X') ≫ (𝟙 A ⊗ₘ (𝟙 W ⊗ₘ assoc Z Y X'))) ◁ ((assocInv A W (Z ⊗ (Y ⊗ X')) ≫ ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 (Z ⊗ (Y ⊗ X')))) ◁ (k6Gen (lunit W) Z (Y ⊗ X')).inv) ⊗≫ ((𝟙 A ⊗ₘ assoc W (Z ⊗ Y) X') ≫ (𝟙 A ⊗ₘ (𝟙 W ⊗ₘ assoc Z Y X'))) ◁ (assocInv A W (Z ⊗ (Y ⊗ X')) ◁ ((k6Gen (g ⊗ₘ 𝟙 W) Z (Y ⊗ X')).inv ▷ ((lunit W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 (Y ⊗ X')))) ⊗≫ ((𝟙 A ⊗ₘ assoc W (Z ⊗ Y) X') ≫ (𝟙 A ⊗ₘ (𝟙 W ⊗ₘ assoc Z Y X'))) ◁ ((pentRev A W Z (Y ⊗ X')).inv ▷ ((((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 (Y ⊗ X')) ≫ ((lunit W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 (Y ⊗ X')))) ⊗≫
        (𝟙 _ ⊗≫ ((𝟙 A ⊗ₘ (assoc W (Z ⊗ Y) X')) ≫ (𝟙 A ⊗ₘ (𝟙 W ⊗ₘ assoc Z Y X'))) ◁ (((𝟙 A ⊗ₘ (assocInv W Z (Y ⊗ X'))) ≫ assocInv A (W ⊗ Z) (Y ⊗ X')) ◁ ((tensorRightComp₃ (assocInv A W Z) ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) (lunit W ⊗ₘ 𝟙 Z) (Y ⊗ X')).hom ≫ (tensorFun B).map₂ ((evalWindowMirror Z W g).inv ×ₘ 𝟙 (𝟙 (Y ⊗ X'))) ≫ (tensorRightComp (g ⊗ₘ 𝟙 (W ⊗ Z)) (lunit (W ⊗ Z)) (Y ⊗ X')).inv)) ⊗≫ (tensorLeftComp₃ A (assoc W (Z ⊗ Y) X') (𝟙 W ⊗ₘ assoc Z Y X') (assocInv W Z (Y ⊗ X'))).hom ▷ (assocInv A (W ⊗ Z) (Y ⊗ X') ≫ ((g ⊗ₘ 𝟙 (W ⊗ Z)) ⊗ₘ 𝟙 (Y ⊗ X')) ≫ (lunit (W ⊗ Z) ⊗ₘ 𝟙 (Y ⊗ X'))) ⊗≫ (𝟙 A ⊗ₘ ((assoc W (Z ⊗ Y) X') ≫ (𝟙 W ⊗ₘ assoc Z Y X') ≫ (assocInv W Z (Y ⊗ X')))) ◁ (assocInv A (W ⊗ Z) (Y ⊗ X') ◁ ((tensorRightComp (g ⊗ₘ 𝟙 (W ⊗ Z)) (lunit (W ⊗ Z)) (Y ⊗ X')).hom ≫ (tensorFun B).map₂ ((evalWindowMirror Z W g).hom ×ₘ 𝟙 (𝟙 (Y ⊗ X'))))) ⊗≫ 𝟙 _ :
      ((𝟙 A ⊗ₘ (assoc W (Z ⊗ Y) X')) ≫ (𝟙 A ⊗ₘ (𝟙 W ⊗ₘ assoc Z Y X'))) ≫ (((𝟙 A ⊗ₘ (assocInv W Z (Y ⊗ X'))) ≫ assocInv A (W ⊗ Z) (Y ⊗ X')) ≫ (assocInv A W Z ⊗ₘ 𝟙 (Y ⊗ X')) ≫ (((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 (Y ⊗ X')) ≫ ((lunit W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 (Y ⊗ X'))) ⟶ (𝟙 A ⊗ₘ ((assoc W (Z ⊗ Y) X') ≫ (𝟙 W ⊗ₘ assoc Z Y X') ≫ (assocInv W Z (Y ⊗ X')))) ≫ (assocInv A (W ⊗ Z) (Y ⊗ X') ≫ ((assocInv A W Z ≫ ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (lunit W ⊗ₘ 𝟙 Z)) ⊗ₘ 𝟙 (Y ⊗ X')))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [tensorLeftComp₃_window_reopen_mirror]
        bicategory

/-- `U_f ⊗ e.hom` then `U_f ⊗ e.inv` is the identity (`⊗` on 2-cells with identity first component, at an iso). -/
@[reassoc]
theorem map₂_fst_id_hom_inv_mirror {X X' Y Y' : B} (f : X ⟶ X') {g g' : Y ⟶ Y'} (e : g ≅ g') :
    ((tensorFun B).map₂ (e.hom ×ₘ 𝟙 f) ≫ (tensorFun B).map₂ (e.inv ×ₘ 𝟙 f) :
        (tensorFun B).map (g ×ₘ f) ⟶ (tensorFun B).map (g ×ₘ f)) = 𝟙 _ := by
  rw [← map₂_snd_id_comp, Iso.hom_inv_id, show (𝟙 g ×ₘ 𝟙 f : (g, f) ⟶ (g, f)) = 𝟙 (g, f) from rfl, PrelaxFunctor.map₂_id]

/-- `U_f ⊗ e.inv` then `U_f ⊗ e.hom` is the identity. -/
@[reassoc]
theorem map₂_fst_id_inv_hom_mirror {X X' Y Y' : B} (f : X ⟶ X') {g g' : Y ⟶ Y'} (e : g ≅ g') :
    ((tensorFun B).map₂ (e.inv ×ₘ 𝟙 f) ≫ (tensorFun B).map₂ (e.hom ×ₘ 𝟙 f) :
        (tensorFun B).map (g' ×ₘ f) ⟶ (tensorFun B).map (g' ×ₘ f)) = 𝟙 _ := by
  rw [← map₂_snd_id_comp, Iso.inv_hom_id, show (𝟙 g' ×ₘ 𝟙 f : (g', f) ⟶ (g', f)) = 𝟙 (g', f) from rfl, PrelaxFunctor.map₂_id]

/-- **`k6Gen` at a three-letter composite, letterwise.** The 3-merge `tensorRightComp₃ (X⊗Y) f g h`, `k6Gen X Y (f ⊙ g ⊙ h)⁻¹` and the split
of `U_X ⊗ (U_Y ⊗ (f ⊙ g ⊙ h))` into `U_X ⊗ (U_Y ⊗ f) ⊙ U_X ⊗ (U_Y ⊗ g) ⊙ U_X ⊗ (U_Y ⊗ h)` compose to the three letterwise cells
`k6Gen X Y h⁻¹` under `U_{X⊗Y} ⊗ f ⊙ U_{X⊗Y} ⊗ g`, `k6Gen X Y g⁻¹` under `U_{X⊗Y} ⊗ f`, `k6Gen X Y f⁻¹`. Proof: `k6Gen_comp_inv` at
`(f, g ⊙ h)` and at `(g, h)`; the 2-splits at their heads cancel the 3-merge, their merges behind `a` cancel the F-split
(`tensorRightComp₃ = whiskerLeftIso _ tensorRightComp ≪≫ tensorRightComp`, the naturality `tensorRightComp_natural_right` of the merge in its
second letter). -/
theorem k16Gen_comp₃_inv_mirror (X Y : B) {Z₀ Z₁ Z₂ Z₃ : B} (f : Z₀ ⟶ Z₁) (g : Z₁ ⟶ Z₂) (h : Z₂ ⟶ Z₃) :
    (tensorRightComp₃ f g h (Y ⊗ X)).hom ▷ assocInv Z₃ Y X ≫ (k6Gen (f ≫ g ≫ h) Y X).inv ≫
        assocInv Z₀ Y X ◁ ((tensorFun B).map₂ ((tensorRightComp₃ f g h Y).inv ×ₘ 𝟙 (𝟙 X)) ≫
          (tensorRightComp₃ (f ⊗ₘ 𝟙 Y) (g ⊗ₘ 𝟙 Y) (h ⊗ₘ 𝟙 Y) X).inv) =
      𝟙 _ ⊗≫ ((f ⊗ₘ 𝟙 (Y ⊗ X)) ≫ (g ⊗ₘ 𝟙 (Y ⊗ X))) ◁ (k6Gen h Y X).inv ⊗≫
        (f ⊗ₘ 𝟙 (Y ⊗ X)) ◁ ((k6Gen g Y X).inv ▷ ((h ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ⊗≫
        (k6Gen f Y X).inv ▷ (((g ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ ((h ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ⊗≫ 𝟙 _ := by
  rw [k6Gen_comp_inv X Y f (g ≫ h), k6Gen_comp_inv X Y g h]
  simp only [tensorRightComp₃, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, comp_whiskerRight,
    whiskerLeft_comp, Category.assoc]
  -- the head: the 2-splits of k6Gen_comp_inv against the 3-merge
  rw [hom_inv_whiskerRight_assoc, associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, hom_inv_whiskerRight,
    whiskerLeft_id, Category.id_comp]
  -- the tail: the merges of k6Gen_comp_inv behind `a` against the F-split
  have hN : ((tensorRightComp (g ⊗ₘ 𝟙 Y) (h ⊗ₘ 𝟙 Y) X).hom ≫ (tensorFun B).map₂ ((tensorRightComp g h Y).hom ×ₘ 𝟙 (𝟙 X))) ≫
      ((tensorFun B).map₂ ((tensorRightComp g h Y).inv ×ₘ 𝟙 (𝟙 X)) ≫ (tensorRightComp (g ⊗ₘ 𝟙 Y) (h ⊗ₘ 𝟙 Y) X).inv) = 𝟙 _ := by
    rw [Category.assoc, map₂_fst_id_hom_inv_mirror_assoc, Iso.hom_inv_id]
  slice_lhs 13 14 => rw [map₂_snd_id_comp, whiskerLeft_comp, ← Category.assoc, ← whiskerLeft_comp, map₂_fst_id_hom_inv_mirror, whiskerLeft_id,
    Category.id_comp]
  slice_lhs 12 13 => rw [← whiskerLeft_comp, ← tensorRightComp_natural_right, whiskerLeft_comp]
  slice_lhs 13 14 => rw [whiskerLeft_hom_inv]
  simp only [Category.id_comp]
  slice_lhs 7 8 => rw [← whiskerLeft_comp, ← whiskerLeft_comp]
  slice_lhs 11 12 => rw [← whiskerLeft_comp, ← whiskerLeft_comp]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, associator_naturality_right_assoc]
  slice_lhs 10 11 => rw [← whiskerLeft_comp, ← whiskerLeft_comp, hN, whiskerLeft_id, whiskerLeft_id]
  simp only [Category.comp_id]
  bicategory

end Cattrace.MonoidalBicategory
