import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplA1EqLhs
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplA2Plain
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplA3Plain

/-! # `XiLAssemblySlotXiProof1a`: helper of `XiLAssemblySlotXi` (G3 worker a8b00, 2026-10-27): the template chains `xL_tmpl<P> d A` of A1, A2, A3 as their plain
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
/-- The template chain `xL_tmplA1 d A` as its plain parts. -/
theorem xla_tmplA1_plain (d : TwoDualizableData A) :
    xL_tmplA1 d A =
      (xL_tmplA1_eq_P1 d ≪≫
 (xL_tmplA1_eq_P2 d ≪≫
 (xL_tmplA1_eq_P3 d ≪≫
 xL_tmplA1_eq_P4 d))) := by
  unfold xL_tmplA1
  rw [xL_tmplA1_eq_plain1, xL_tmplA1_eq_plain2, xL_tmplA1_eq_plain3, xL_tmplA1_eq_plain4]
  rfl

set_option maxHeartbeats 4000000 in
/-- The template chain `xL_tmplA2 d A` as its plain parts. -/
theorem xla_tmplA2_plain (d : TwoDualizableData A) :
    xL_tmplA2 d A =
      ((xL_A2pF_1 d ≪≫
 (xL_A2pF_2 d ≪≫
 (xL_A2pF_3 d ≪≫
 xL_A2pF_4 d))) ≪≫
 ((xL_A2pF_5 d ≪≫
 (xL_A2pF_6 d ≪≫
 (xL_A2pF_7 d ≪≫
 xL_A2pF_8 d))) ≪≫
 ((xL_A2pF_9 d ≪≫

        (xL_A2pF_10 d ≪≫
 (xL_A2pF_11 d ≪≫
 xL_A2pF_12 d))) ≪≫
 (xL_A2pF_13 d ≪≫
 (xL_A2pF_14 d ≪≫
 (xL_A2pF_15 d ≪≫
 xL_A2pF_16 d)))))) := by
  unfold xL_tmplA2
  rw [xL_tmplA2_part_1, xL_tmplA2_part_2, xL_tmplA2_part_3, xL_tmplA2_part_4]
  rfl

set_option maxHeartbeats 4000000 in
/-- The template chain `xL_tmplA3 d A` as its plain parts. -/
theorem xla_tmplA3_plain (d : TwoDualizableData A) :
    xL_tmplA3 d A =
      (xL_A3pF_1 d ≪≫
 (xL_A3pF_2 d ≪≫
 xL_A3pF_3 d)) := by
  unfold xL_tmplA3
  rw [xL_tmplA3_part_1]

end

end TwoDualizableData

end Cattrace
