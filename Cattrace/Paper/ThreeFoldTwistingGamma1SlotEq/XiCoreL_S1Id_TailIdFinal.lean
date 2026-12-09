import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailSubst
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailIdFinal0

/-! # `XiCoreL_S1Id_TailIdFinal`

G2 worker ad5f, 2026-10-27, for `XiCoreL_S1Id_Tail` (the identification of `xcLS1_chainLHS` with the refined chain
`xcLS1_tail_chainS`, stated with the prefix `P` and the tail `Q` as parameters with the braids of the three braidings `G2a^Z G2b^Z G1`
and of `s8`). **The identification in the Tail's form**: `xcLS1_chainLHS` at the ten atoms is `xcLS1_tail_cellHs d` (`xcLS1_cellH d (A ⊗ d.dual)`
retyped) whiskered by the prefix `P` and the tail `Q`, from `xcLS1_tail_chainLHS_eq_cS` through `xcLS1_tailId_cS_eq` and `xcLS1_tail_subst`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option maxHeartbeats 4000000 in
/-- **`xcLS1_chainLHS` is `xcLS1_cellH d (A ⊗ d.dual)`, retyped on the refined stations, whiskered by the prefix and the tail.**
The form the Tail assembly uses: `xcLS1_tail_cellHs d` is `xcLS1_cellH d (xcLS1_tail_H d)` by `delta`, and `xcLS1_tail_H d` is
`A ⊗ d.dual` by `rfl`. -/
theorem xcLS1_tail_chainLHS_eq' (d : TwoDualizableData A) (P : Word (xcLS1_tailId_src₀ d) (xcLS1_tailId_src d)) (Q : Word (xcLS1_tailId_tgt d) (xcLS1_tailId_tgt₀ d))
    (hP : P.braidsAux [] = xcLS1_tailId_prefixB d) (hQ : Q.braidsAux [] = xcLS1_tailId_suffixB d) :
    xcLS1_chainLHS (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A) =
      rebr (xcLS1_WZ (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (P.comp ((xcLS1_tail_S d (xcLS1_HWZ d)).comp Q)) (xcLS1_tailId_brS_0 d P Q hP hQ).symm ≪≫
        (wlIso P (wrIso (xcLS1_tail_cellHs d) Q) ≪≫ rebr (P.comp ((xcLS1_tail_S d (xcLS1_HWPi d)).comp Q)) (xcLS1_WPi (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (xcLS1_tailId_brS_14 d P Q hP hQ)) := by
  rw [xcLS1_tail_chainLHS_eq_cS d P Q hP hQ, xcLS1_tail_subst, xcLS1_tailId_cS_eq]
  rfl

end TwoDualizableData

end Cattrace
