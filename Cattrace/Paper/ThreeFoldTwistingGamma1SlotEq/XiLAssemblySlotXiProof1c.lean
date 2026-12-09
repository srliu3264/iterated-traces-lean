import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplB3Plain
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplB4Plain

/-! # `XiLAssemblySlotXiProof1c`: helper of `XiLAssemblySlotXi` (G3 worker a8b00, 2026-10-27): the template chains `xL_tmpl<P> d A` of B3, B4 as their plain
parts (`xL_tmplA1_eq_P<j>` of G1's `XiCoreL_TmplA1EqLhs`, `xL_<P>pF_k` of the `XiCoreL_Tmpl<P>Plain` modules), by the part lemmas.-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section
set_option maxHeartbeats 4000000 in
/-- The template chain `xL_tmplB3 d A` as its plain parts. -/
theorem xla_tmplB3_plain (d : TwoDualizableData A) :
    xL_tmplB3 d A =
      ((xL_B3pF_1 d ≪≫
 (xL_B3pF_2 d ≪≫
 (xL_B3pF_3 d ≪≫
 xL_B3pF_4 d))) ≪≫
 ((xL_B3pF_5 d ≪≫
 (xL_B3pF_6 d ≪≫
 (xL_B3pF_7 d ≪≫
 xL_B3pF_8 d))) ≪≫
 ((xL_B3pF_9 d ≪≫

        (xL_B3pF_10 d ≪≫
 (xL_B3pF_11 d ≪≫
 xL_B3pF_12 d))) ≪≫
 (xL_B3pF_13 d ≪≫
 (xL_B3pF_14 d ≪≫
 (xL_B3pF_15 d ≪≫
 xL_B3pF_16 d)))))) := by
  unfold xL_tmplB3
  rw [xL_tmplB3_part_1, xL_tmplB3_part_2, xL_tmplB3_part_3, xL_tmplB3_part_4]
  rfl

set_option maxHeartbeats 4000000 in
/-- The template chain `xL_tmplB4 d A` as its plain parts. -/
theorem xla_tmplB4_plain (d : TwoDualizableData A) :
    xL_tmplB4 d A =
      ((xL_B4pF_1 d ≪≫
 (xL_B4pF_2 d ≪≫
 (xL_B4pF_3 d ≪≫
 xL_B4pF_4 d))) ≪≫
 ((xL_B4pF_5 d ≪≫
 (xL_B4pF_6 d ≪≫
 (xL_B4pF_7 d ≪≫
 xL_B4pF_8 d))) ≪≫
 ((xL_B4pF_9 d ≪≫

        (xL_B4pF_10 d ≪≫
 (xL_B4pF_11 d ≪≫
 xL_B4pF_12 d))) ≪≫
 xL_B4pF_13 d))) := by
  unfold xL_tmplB4
  rw [xL_tmplB4_part_1, xL_tmplB4_part_2, xL_tmplB4_part_3, xL_tmplB4_part_4]
  rfl

end

end TwoDualizableData

end Cattrace
