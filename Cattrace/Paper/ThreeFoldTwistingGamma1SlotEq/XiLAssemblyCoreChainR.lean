import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreChain

/-! # `XiLAssemblyCoreChainR`: the right half of the left Ξ core's `rw` chain (v2 of `xla_core`)

G3 left holder of `gamma1Slot_xi`, 2026-10-30; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreChainR`; prefix `xlc_`; 0 sorry of its own.
`xlc_core_right : gamma1SlotXi Z₁ ≪≫ xla_bB = NF` (the normal form of XiLAssemblyCoreChain): the B opening unfolded, `xcLS1_tail` (moves 40–52 + S4 51–52),
SEG-B, T2 (`xlc_whiskerOf_eq`), T3 (`xlc_s4Tail_eq`), T5 (`xlc_c7_conj`), T4 (`xlc_sigmaB_symm_eq`), then the tail glue. In its own module for the 60 s limit. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

set_option maxHeartbeats 1000000 in
/-- SEG-B through the retyped carry. -/
theorem xlc_segB_r (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eBCarry39Step1 d M N P ≪≫ g1eBCarry39Step2 d M N P ≪≫ g1eBCarry39Step3 d M N P ≪≫ g1eBCarry39Step4 d M N P ≪≫ g1eBCarry39Step5 d M N P ≪≫ g1eBCarry39Step6 d M N P ≪≫ g1eBCarry39Step7 d M N P ≪≫ g1eBCarry39Step8 d M N P ≪≫ g1eBCarry39Step9 d M N P ≪≫ g1eBCarry39Step10 d M N P ≪≫ g1eBCarry39Step11 d M N P ≪≫ g1eBCarry39Step12 d M N P ≪≫ g1eBCarry39Step13 d M N P ≪≫ g1eBCarry39Step14 d M N P ≪≫ g1eBCarry39Step15 d M N P ≪≫ g1eBCarry39Step16 d M N P ≪≫ g1eBCarry39Step17 d M N P ≪≫ g1eBCarry39Step18 d M N P ≪≫ g1eBCarry39Step19 d M N P ≪≫ g1eBCarry39Step20 d M N P ≪≫ g1eBCarry39Step21 d M N P ≪≫ g1eBCarry39Step22 d M N P ≪≫ g1eBCarry39Step23 d M N P ≪≫ g1eBCarry39Step24 d M N P ≪≫ g1eBCarry39Step25 d M N P ≪≫ g1eBCarry39Step26 d M N P ≪≫ g1eBCarry39Step27 d M N P ≪≫ g1eBCarry39Step28 d M N P ≪≫ g1eBCarry39Step29 d M N P ≪≫ g1eBCarry39Step30 d M N P ≪≫ g1eBCarry39Step31 d M N P ≪≫ g1eBCarry39Step32 d M N P ≪≫ g1eBCarry39Step33 d M N P ≪≫ g1eBCarry39Step34 d M N P ≪≫ g1eBCarry39Step35 d M N P ≪≫ g1eBCarry39Step36 d M N P ≪≫ g1eBCarry39Step37 d M N P ≪≫ g1eBCarry39Step38 d M N P ≪≫ g1eBCarry39Step39 d M N P ≪≫ xcLS1_bridge1 d M N P ≪≫ xcLS1_bridge2 d M N P =
      xlc_openT_B d M N P ≪≫
        xlc_whiskT d M N P (rebr (gamma1SlotPiPrimeWord d) (Word.fill A (xL_B1W0 d)) (xla_slotA_br2 d).symm : _ ≅ _) ≪≫
        xlc_KB d M N P ≪≫ xlc_segIC d M N P ≪≫
        xra_frameIso d M N P (rebr (xcLAZ_W0 (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (xcLS1_W39braid d) (xlc_brAZ39 d) : _ ≅ _) ≪≫
        (xlc_c7ToEnd d M N P (xcLS1_W39braid d).eval).symm ≪≫ (xlc_regroup39 d M N P).symm :=
  xlc_segB d M N P

set_option maxHeartbeats 4000000 in
/-- **The right half**: `gamma1SlotXi Z₁ ≪≫ xla_bB` in the normal form (`xcLS1_tail`, SEG-B, T2, T3, T5, T4, the tail glue; the combinatorics in
`xlc_assemble_right`). -/
theorem xlc_core_right (d : TwoDualizableData A) (M N P : A ⟶ A) :
    gamma1SlotXi d M N P (gamma1SlotZ1 d) ≪≫ xla_bB d M N P = gamma1SlotXi d M N P (gamma1SlotZ1 d) ≪≫ g1eBOp39A d M N P ≪≫ g1eBOp39B d M N P ≪≫ xlc_openT_B d M N P ≪≫
        xlc_whiskT d M N P (rebr (gamma1SlotPiPrimeWord d) (Word.fill A (xL_B1W0 d)) (xla_slotA_br2 d).symm : _ ≅ _) ≪≫
        xlc_KB d M N P ≪≫ xlc_segIC d M N P ≪≫ xlc_segS1 d M N P ≪≫ xlc_segC2 d M N P := by
  unfold xla_bB g1eBOpenNB g1eBBr39 g1eBCarry39
  exact xlc_assemble_right (xcLS1_tail d M N P) (xlc_segB_r d M N P) (xlc_whiskerOf_eq d M N P _) (xlc_s4Tail_eq d M N P)
    (xlc_c7_conj d M N P _) (xlc_sigmaB_symm_eq d M N P) (xlc_tail_glue d M N P _ _ _)

end

end TwoDualizableData

end Cattrace
