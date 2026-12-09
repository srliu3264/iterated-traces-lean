import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_S1H_4
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailParts1
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailParts2
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailParts3
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailParts4

/-! # `XiCoreL_S1Id_TailParts`: the s1-extraction chain at the frame-Z filling on the refined stations (head)

G2 worker ad5f, 2026-10-27, for `XiCoreL_S1Id_Tail` (stage (C) of a652's plan). Assembles the four pieces
`XiCoreL_S1Id_TailParts1 … 4`: `xcLS1_tail_chainS d` is `xcLS1_cellH`'s chain on the refined stations (the pair `u` as the two strands
`A, A*`, the atoms at the ten atoms as in `xcLS1_chainLHS`), `xcLS1_tail_heq d` says it is `xcLS1_cellH d (xcLS1_tail_H d)` up to the
retyping, `xcLS1_tail_cellHs d` is `xcLS1_cellH d (xcLS1_tail_H d)` retyped on the refined stations; `xcLS1_tail_subst d`
(XiCoreL_S1Id_TailSubst) is the equation between the two on that type. `xcLS1_tail_H d` is `A ⊗ d.dual` by `rfl`, so `xcLS1_tail_cellHs d` is `xcLS1_cellH d (A ⊗ d.dual)`
retyped (the Tail's `xcLS1_ladder` is stated at `A ⊗ d.dual`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- `xcLS1_cellH` on the refined stations: the four pieces composed. -/
def xcLS1_tail_chainS (d : TwoDualizableData A) :
    (xcLS1_tail_S d (xcLS1_HWZ d)).eval ≅ (xcLS1_tail_S d (xcLS1_HWPi d)).eval :=
  xcLS1_tail_chainS_1 d ≪≫ xcLS1_tail_chainS_2 d ≪≫ xcLS1_tail_chainS_3 d ≪≫ xcLS1_tail_chainS_4 d

/-- The chain on the refined stations is `xcLS1_cellH` at the filling `xcLS1_tail_H d` (the pair as one strand), up to the
retyping of the stations (`xcLS1_tail_heq_1 … 4`). -/
theorem xcLS1_tail_heq (d : TwoDualizableData A) :
    HEq (xcLS1_tail_chainS d) (xcLS1_cellH d (xcLS1_tail_H d)) := by
  delta xcLS1_tail_chainS xcLS1_cellH
  refine tbc_heq_isoTrans (Obj.eval_fill_subst _ _ _) (Obj.eval_fill_subst _ _ _) (tbc_eval_fill_subst _ _ (xcLS1_HWZ d))
    (tbc_eval_fill_subst _ _ (xcLS1_HW4 d)) (tbc_eval_fill_subst _ _ (xcLS1_HWPi d)) (xcLS1_tail_heq_1 d) ?_
  refine tbc_heq_isoTrans (Obj.eval_fill_subst _ _ _) (Obj.eval_fill_subst _ _ _) (tbc_eval_fill_subst _ _ (xcLS1_HW4 d))
    (tbc_eval_fill_subst _ _ (xcLS1_HW8 d)) (tbc_eval_fill_subst _ _ (xcLS1_HWPi d)) (xcLS1_tail_heq_2 d) ?_
  exact tbc_heq_isoTrans (Obj.eval_fill_subst _ _ _) (Obj.eval_fill_subst _ _ _) (tbc_eval_fill_subst _ _ (xcLS1_HW8 d))
    (tbc_eval_fill_subst _ _ (xcLS1_HW12 d)) (tbc_eval_fill_subst _ _ (xcLS1_HWPi d)) (xcLS1_tail_heq_3 d) (xcLS1_tail_heq_4 d)

/-- `xcLS1_cellH d (xcLS1_tail_H d)` retyped on the refined stations (the 1-cells are the same: `Obj.fill (A ⊗ A*) (atom none)`
and `atom A ⊗ atom A*` evaluate to `A ⊗ A*`); `dsimp` evaluates the words first, so that the check is linear. -/
def xcLS1_tail_cellHs (d : TwoDualizableData A) :
    (xcLS1_tail_S d (xcLS1_HWZ d)).eval ≅ (xcLS1_tail_S d (xcLS1_HWPi d)).eval := by
  dsimp only [xcLS1_tail_S, xcLS1_tail_σ, xcLS1_tail_H, Word.subst, Word.fill, Obj.subst, Obj.fill, Word.eval, Obj.eval]
  exact xcLS1_cellH d (xcLS1_tail_H d)

end

end TwoDualizableData

end Cattrace
