import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailId

/-! # `XiCoreL_S1Id_TailIdFinal0`

G2 worker ad5f, 2026-10-27, for `XiCoreL_S1Id_Tail` (the identification of `xcLS1_chainLHS` with the refined chain
`xcLS1_tail_chainS`, stated with the prefix `P` and the tail `Q` as parameters with the braids of the three braidings `G2a^Z G2b^Z G1`
and of `s8`). `xcLS1_tail_chainLHS_eq` with the bookkeeping cells stated at the refined stations as `xcLS1_tail_S d (xcLS1_HWZ d)` /
`xcLS1_tail_S d (xcLS1_HWPi d)` (the type of `xcLS1_tail_chainS`) instead of their written-out forms. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option maxHeartbeats 4000000 in
/-- `xcLS1_tail_chainLHS_eq` at the refined stations in their `xcLS1_tail_S` form. -/
theorem xcLS1_tail_chainLHS_eq_cS (d : TwoDualizableData A) (P : Word (xcLS1_tailId_src₀ d) (xcLS1_tailId_src d)) (Q : Word (xcLS1_tailId_tgt d) (xcLS1_tailId_tgt₀ d))
    (hP : P.braidsAux [] = xcLS1_tailId_prefixB d) (hQ : Q.braidsAux [] = xcLS1_tailId_suffixB d) :
    xcLS1_chainLHS (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A) =
      rebr (xcLS1_WZ (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (P.comp ((xcLS1_tail_S d (xcLS1_HWZ d)).comp Q)) (xcLS1_tailId_brS_0 d P Q hP hQ).symm ≪≫
        (wlIso P (wrIso (xcLS1_tailId_cS d) Q) ≪≫ rebr (P.comp ((xcLS1_tail_S d (xcLS1_HWPi d)).comp Q)) (xcLS1_WPi (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (xcLS1_tailId_brS_14 d P Q hP hQ)) := by
  rw [xcLS1_tail_chainLHS_eq d P Q hP hQ]
  rfl

end TwoDualizableData

end Cattrace
