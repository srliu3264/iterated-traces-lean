import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplB1Plain
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplB2Plain

/-! # `XiLAssemblySlotXiProof1b`: helper of `XiLAssemblySlotXi` (G3 worker a8b00, 2026-10-27): the template chains `xL_tmpl<P> d A` of B1, B2 as their plain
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
/-- The template chain `xL_tmplB1 d A` as its plain parts. -/
theorem xla_tmplB1_plain (d : TwoDualizableData A) :
    xL_tmplB1 d A =
      ((xL_B1pF_1 d ≪≫
 (xL_B1pF_2 d ≪≫
 (xL_B1pF_3 d ≪≫
 xL_B1pF_4 d))) ≪≫
 ((xL_B1pF_5 d ≪≫
 (xL_B1pF_6 d ≪≫
 (xL_B1pF_7 d ≪≫
 xL_B1pF_8 d))) ≪≫
 ((xL_B1pF_9 d ≪≫

        (xL_B1pF_10 d ≪≫
 (xL_B1pF_11 d ≪≫
 xL_B1pF_12 d))) ≪≫
 (xL_B1pF_13 d ≪≫
 (xL_B1pF_14 d ≪≫
 (xL_B1pF_15 d ≪≫
 xL_B1pF_16 d)))))) := by
  unfold xL_tmplB1
  rw [xL_tmplB1_part_1, xL_tmplB1_part_2, xL_tmplB1_part_3, xL_tmplB1_part_4]
  rfl

set_option maxHeartbeats 4000000 in
/-- The template chain `xL_tmplB2 d A` as its plain parts. -/
theorem xla_tmplB2_plain (d : TwoDualizableData A) :
    xL_tmplB2 d A =
      ((xL_B2pF_1 d ≪≫
 (xL_B2pF_2 d ≪≫
 (xL_B2pF_3 d ≪≫
 xL_B2pF_4 d))) ≪≫
 ((xL_B2pF_5 d ≪≫
 (xL_B2pF_6 d ≪≫
 (xL_B2pF_7 d ≪≫
 xL_B2pF_8 d))) ≪≫
 ((xL_B2pF_9 d ≪≫

        (xL_B2pF_10 d ≪≫
 (xL_B2pF_11 d ≪≫
 xL_B2pF_12 d))) ≪≫
 (xL_B2pF_13 d ≪≫
 (xL_B2pF_14 d ≪≫
 (xL_B2pF_15 d ≪≫
 xL_B2pF_16 d)))))) := by
  unfold xL_tmplB2
  rw [xL_tmplB2_part_1, xL_tmplB2_part_2, xL_tmplB2_part_3, xL_tmplB2_part_4]
  rfl

end

end TwoDualizableData

end Cattrace
