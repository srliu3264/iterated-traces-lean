import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyBridges
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegF
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegA
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegB
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegL
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegT
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyTailOpen
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_Tail
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_S1ChainEq

/-! # `XiLAssemblyCoreChain`: the two halves of the left Ξ core's `rw` chain (v2 of `xla_core`)

G3 left holder of `gamma1Slot_xi`, 2026-10-30; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreChain`; prefix `xlc_`; 0 sorry of its own.
`xlc_core_left : xla_bA ≪≫ xiRCore = NF` (here) and `xlc_core_right : gamma1SlotXi Z₁ ≪≫ xla_bB = NF` (XiLAssemblyCoreChainR), where the normal form `NF` is the B side's opening
written through the frames: `gamma1SlotXi Z₁ ≪≫ Op39A ≪≫ Op39B ≪≫ xlc_openT_B ≪≫ xlc_whiskT (rebr PiPrime (B1W0 at A)) ≪≫ xlc_carryT (xL_B1W0 d) ≪≫
xlc_segIC ≪≫ xlc_segS1 ≪≫ xlc_segC2`. `xla_core` (XiLAssembly) is `xlc_core_left.trans xlc_core_right.symm`.
Left: `xra_gammaXi_frame`, `xlc_gammaChain_eq` (SEG-F), the A opening unfolded, SEG-A, SEG-L, `xla_slotXi_eq` (the slot's cell at `A` is `slotBraidCompat`
up to the two `rebr`s), T1, `xla_tailOpen_sq`. Right: the B opening unfolded, `xcLS1_tail` (moves 40–52 + S4 51–52), SEG-B, T2, T3, T5, T4, then
`xcLS1_chainEq` and the `rebr` algebra (`rebr xcLAZ_W0 xcLS1_WZ` is the identity cell: the two words are the same text), `xra_frameIso_trans`.
Technique: the goals contain `Word.fill A (xL_?1W0 d)` typed by `Obj.fill`, which is not type-correct at `instances` transparency, so `simp`/`rw`
cannot match there, and the definitional identification `xlc_lift (xL_?1W0 d) = (xlc_W? d).eval` costs seconds each time the unifier meets it.
So: the combinatorics is done ONCE in generic lemmas over abstract isos (`xlc_assemble_left/right`, proved by `simp`/`rw` on small terms), the two
carries are retyped once at the ten-strand words (`xlc_KA`, `xlc_KB`) with the segment identities restated through them (`xlc_segA_r`, `xlc_segL_r`,
`xlc_segB_r`), and each half closes by one `exact` whose unifications are then syntactic. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

section Pull

variable {C : Type u} [Category.{v} C]


/-- **Generic assembly of the left half**: the five segment identities of the A side imply the identity of the full chains. -/
theorem xlc_assemble_left {O0 O1 O2 O3 O4 O5 O6 O7 O8 O9 O10 O11 O12 F1 F2 F3 F4 G1 H1 H2 : C}
    {t : O0 ≅ O1} {c : O1 ≅ O2} {j1 : O2 ≅ O3} {j2 : O3 ≅ O4} {j3 : O4 ≅ O5} {j4 : O5 ≅ O6} {s : O6 ≅ O7}
    {sJ : O7 ≅ O8} {sL : O8 ≅ O9} {sIC : O9 ≅ O10} {sS1 : O10 ≅ O11} {sC2 : O11 ≅ O12}
    {oA : O1 ≅ F1} {wJ : F1 ≅ F2} {kA : F2 ≅ O8} {wS : F2 ≅ F3} {kB : F3 ≅ O9} {wSlot : F1 ≅ F4} {wP : F4 ≅ F3}
    {xO : O1 ≅ G1} {oB : G1 ≅ F4} {gX : O0 ≅ H1} {a1 : H1 ≅ H2} {a2 : H2 ≅ G1}
    (hA : c ≪≫ j1 ≪≫ j2 ≪≫ j3 ≪≫ j4 ≪≫ s ≪≫ sJ = oA ≪≫ wJ ≪≫ kA) (hL : kA ≪≫ sL = wS ≪≫ kB) (hW : wJ ≪≫ wS = wSlot ≪≫ wP)
    (hT : oA ≪≫ wSlot = xO ≪≫ oB) (hO : gX ≪≫ a1 ≪≫ a2 = t ≪≫ xO) :
    (((t ≪≫ c) ≪≫ (j1 ≪≫ j2 ≪≫ j3 ≪≫ j4)) ≪≫ s) ≪≫ (sJ ≪≫ sL ≪≫ sIC ≪≫ sS1 ≪≫ sC2) =
      gX ≪≫ a1 ≪≫ a2 ≪≫ oB ≪≫ wP ≪≫ kB ≪≫ sIC ≪≫ sS1 ≪≫ sC2 := by
  have hA' := congrArg (· ≪≫ (sL ≪≫ sIC ≪≫ sS1 ≪≫ sC2)) hA
  have hL' := congrArg (· ≪≫ (sIC ≪≫ sS1 ≪≫ sC2)) hL
  have hW' := congrArg (· ≪≫ (kB ≪≫ sIC ≪≫ sS1 ≪≫ sC2)) hW
  have hT' := congrArg (· ≪≫ (wP ≪≫ kB ≪≫ sIC ≪≫ sS1 ≪≫ sC2)) hT
  have hO' := congrArg (· ≪≫ (oB ≪≫ wP ≪≫ kB ≪≫ sIC ≪≫ sS1 ≪≫ sC2)) hO
  simp only [Iso.trans_assoc] at hA' hL' hW' hT' hO' ⊢
  rw [hA', hL', hW', hT', ← hO']

/-- **Generic assembly of the right half**: the seven identities of the B side (the sink's carries, SEG-B, T2, T3, T5, T4, the tail glue) imply the
identity of the full chains. -/
theorem xlc_assemble_right {Q0 Q1 Q2 P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 P16 P17 P18 P19 P20 P21 P22 P23 P24 P25 P26 P27 P28 P29 P30 P31 P32 P33 P34 P35 P36 P37 P38 P39 P40 P41 P42 P43 P44 P45 P46 P47 P48 P49 P50 P51 P52 R1 R2 R3 R4 R5 R6 U1 U2 E1 E2 E3 E4 E5 E6 E7 E8 K2 : C}
    {gX : Q0 ≅ Q1} {a1 : Q1 ≅ Q2} {a2 : Q2 ≅ P0} {st1 : P0 ≅ P1} {st2 : P1 ≅ P2} {st3 : P2 ≅ P3} {st4 : P3 ≅ P4} {st5 : P4 ≅ P5} {st6 : P5 ≅ P6} {st7 : P6 ≅ P7} {st8 : P7 ≅ P8} {st9 : P8 ≅ P9} {st10 : P9 ≅ P10} {st11 : P10 ≅ P11} {st12 : P11 ≅ P12} {st13 : P12 ≅ P13} {st14 : P13 ≅ P14} {st15 : P14 ≅ P15} {st16 : P15 ≅ P16} {st17 : P16 ≅ P17} {st18 : P17 ≅ P18} {st19 : P18 ≅ P19} {st20 : P19 ≅ P20} {st21 : P20 ≅ P21} {st22 : P21 ≅ P22} {st23 : P22 ≅ P23} {st24 : P23 ≅ P24} {st25 : P24 ≅ P25} {st26 : P25 ≅ P26} {st27 : P26 ≅ P27} {st28 : P27 ≅ P28} {st29 : P28 ≅ P29} {st30 : P29 ≅ P30} {st31 : P30 ≅ P31} {st32 : P31 ≅ P32} {st33 : P32 ≅ P33} {st34 : P33 ≅ P34} {st35 : P34 ≅ P35} {st36 : P35 ≅ P36} {st37 : P36 ≅ P37} {st38 : P37 ≅ P38} {st39 : P38 ≅ P39} {st40 : P39 ≅ P40} {st41 : P40 ≅ P41} {st42 : P41 ≅ P42} {st43 : P42 ≅ P43} {st44 : P43 ≅ P44} {st45 : P44 ≅ P45} {st46 : P45 ≅ P46} {st47 : P46 ≅ P47} {st48 : P47 ≅ P48} {st49 : P48 ≅ P49} {st50 : P49 ≅ P50} {st51 : P50 ≅ P51} {st52 : P51 ≅ P52}
    {s51 : P52 ≅ R1} {s52 : R1 ≅ R2} {s53 : R2 ≅ R3} {s54 : R3 ≅ R4} {s55 : R4 ≅ R5} {σB : R5 ≅ R6}
    {br1 : P39 ≅ U1} {br2 : U1 ≅ U2} {wOf : U2 ≅ R2}
    {oB : P0 ≅ E1} {wP : E1 ≅ E2} {kB : E2 ≅ E3} {sIC : E3 ≅ E4} {fI0 : E4 ≅ E5} {c7a : E6 ≅ E5} {rg39 : U2 ≅ E6}
    {wE : E6 ≅ E7} {rg52 : R2 ≅ E7} {c7b : E7 ≅ E8} {rg55 : R5 ≅ E8} {fI1 : E5 ≅ E8} {fIr : E8 ≅ R6}
    {sS1 : E4 ≅ K2} {sC2 : K2 ≅ R6}
    (hTail : st40 ≪≫ st41 ≪≫ st42 ≪≫ st43 ≪≫ st44 ≪≫ st45 ≪≫ st46 ≪≫ st47 ≪≫ st48 ≪≫ st49 ≪≫ st50 ≪≫ st51 ≪≫ st52 ≪≫ s51 ≪≫ s52 = br1 ≪≫ br2 ≪≫ wOf)
    (hB : st1 ≪≫ st2 ≪≫ st3 ≪≫ st4 ≪≫ st5 ≪≫ st6 ≪≫ st7 ≪≫ st8 ≪≫ st9 ≪≫ st10 ≪≫ st11 ≪≫ st12 ≪≫ st13 ≪≫ st14 ≪≫ st15 ≪≫ st16 ≪≫ st17 ≪≫ st18 ≪≫ st19 ≪≫ st20 ≪≫ st21 ≪≫ st22 ≪≫ st23 ≪≫ st24 ≪≫ st25 ≪≫ st26 ≪≫ st27 ≪≫ st28 ≪≫ st29 ≪≫ st30 ≪≫ st31 ≪≫ st32 ≪≫ st33 ≪≫ st34 ≪≫ st35 ≪≫ st36 ≪≫ st37 ≪≫ st38 ≪≫ st39 ≪≫ br1 ≪≫ br2 = oB ≪≫ wP ≪≫ kB ≪≫ sIC ≪≫ fI0 ≪≫ c7a.symm ≪≫ rg39.symm)
    (h2 : wOf = rg39 ≪≫ wE ≪≫ rg52.symm) (h3 : s53 ≪≫ s54 ≪≫ s55 = rg52 ≪≫ c7b ≪≫ rg55.symm)
    (h5 : c7a.symm ≪≫ wE ≪≫ c7b = fI1) (h4 : σB = rg55 ≪≫ fIr) (hG : fI0 ≪≫ fI1 ≪≫ fIr = sS1 ≪≫ sC2) :
    gX ≪≫ ((a1 ≪≫ a2 ≪≫ (st1 ≪≫ st2 ≪≫ st3 ≪≫ st4 ≪≫ st5 ≪≫ st6 ≪≫ st7 ≪≫ st8 ≪≫ st9 ≪≫ st10 ≪≫ st11 ≪≫ st12 ≪≫ st13 ≪≫ st14 ≪≫ st15 ≪≫ st16 ≪≫ st17 ≪≫ st18 ≪≫ st19 ≪≫ st20 ≪≫ st21 ≪≫ st22 ≪≫ st23 ≪≫ st24 ≪≫ st25 ≪≫ st26 ≪≫ st27 ≪≫ st28 ≪≫ st29 ≪≫ st30 ≪≫ st31 ≪≫ st32 ≪≫ st33 ≪≫ st34 ≪≫ st35 ≪≫ st36 ≪≫ st37 ≪≫ st38 ≪≫ st39 ≪≫ st40 ≪≫ st41 ≪≫ st42 ≪≫ st43 ≪≫ st44 ≪≫ st45 ≪≫ st46 ≪≫ st47 ≪≫ st48 ≪≫ st49 ≪≫ st50 ≪≫ st51 ≪≫ st52)) ≪≫ s51 ≪≫ s52 ≪≫ s53 ≪≫ s54 ≪≫ s55) ≪≫ σB =
      gX ≪≫ a1 ≪≫ a2 ≪≫ oB ≪≫ wP ≪≫ kB ≪≫ sIC ≪≫ sS1 ≪≫ sC2 := by
  have hTail' := congrArg (· ≪≫ (s53 ≪≫ s54 ≪≫ s55 ≪≫ σB)) hTail
  have hB' := congrArg (· ≪≫ (wOf ≪≫ s53 ≪≫ s54 ≪≫ s55 ≪≫ σB)) hB
  have h3' := congrArg (· ≪≫ σB) h3
  have h5' := congrArg (· ≪≫ fIr) h5
  simp only [Iso.trans_assoc] at hTail' hB' h3' h5' ⊢
  rw [hTail', hB', h2]
  simp only [Iso.trans_assoc, Iso.symm_self_id_assoc]
  rw [h3']
  simp only [Iso.trans_assoc, Iso.symm_self_id_assoc]
  rw [h4]
  simp only [Iso.trans_assoc, Iso.symm_self_id_assoc]
  rw [h5', hG]

end Pull

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- `xlc_whiskT` is multiplicative. -/
theorem xlc_whiskT_trans (d : TwoDualizableData A) (M N P : A ⟶ A) {g g' g'' : xlc_src8 d ⟶ xlc_tgt8 d} (θ : g ≅ g') (η : g' ≅ g'') :
    xlc_whiskT d M N P θ ≪≫ xlc_whiskT d M N P η = xlc_whiskT d M N P (θ ≪≫ η) := by
  simp only [xlc_whiskT, xra_wL_trans, xra_wR_trans]

/-- The slot's cell at `A` after the first bookkeeping `rebr` is `slotBraidCompat` followed by the inverse of the second (`xla_slotXi_eq`). -/
theorem xlc_slotA_rebr_eq (d : TwoDualizableData A) :
    (rebr (gamma1SlotPiJWord d) (Word.fill A (xL_A1W0 d)) (xla_slotA_br1 d) : _ ≅ _) ≪≫ xla_slotA d =
      slotBraidCompat d ≪≫ (rebr (gamma1SlotPiPrimeWord d) (Word.fill A (xL_B1W0 d)) (xla_slotA_br2 d).symm : _ ≅ _) := by
  erw [xla_slotXi_eq, Iso.trans_assoc, Iso.trans_assoc, ← rebr_symm (Word.fill A (xL_B1W0 d)) (gamma1SlotPiPrimeWord d) (xla_slotA_br2 d),
    Iso.self_symm_id, Iso.trans_refl]
  rfl

/-- T1 in the form the chain uses: the opened `A` word with the slot's cell is the slot's `Ξ^Z` at the opened words then the `B` opening. -/
theorem xlc_openT_A_slot (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xlc_openT_A d M N P ≪≫ xlc_whiskT d M N P (slotBraidCompat d) = xla_slotXiOpen d M N P ≪≫ xlc_openT_B d M N P := by
  rw [xlc_slotXiOpen_eq, Iso.trans_assoc, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]

/-- T5 in the form the chain uses: the `C7` passes conjugate a block cell in the C7-first frame to the same cell in γ₁'s frame. -/
theorem xlc_c7_conj (d : TwoDualizableData A) (M N P : A ⟶ A) {f g : xra_tenSrc d ⟶ xra_tenTgt d} (θ : f ≅ g) :
    (xlc_c7ToEnd d M N P f).symm ≪≫ xlc_whiskEPc d M N P θ ≪≫ xlc_c7ToEnd d M N P g = xra_frameIso' d M N P θ := by
  rw [← xlc_c7ToEnd_nat, ← Iso.trans_assoc, Iso.symm_self_id, Iso.refl_trans]

/-- `rebr xcLAZ_W0 xcLS1_WZ` is the identity cell (the two words are the same text). -/
theorem xlc_rebr_AZ_WZ (d : TwoDualizableData A) (h : (xcLAZ_W0 (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).braids = (xcLS1_WZ (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).braids) :
    (rebr (xcLAZ_W0 (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (xcLS1_WZ (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) h : _ ≅ _) = Iso.refl _ :=
  rebr_eq_cell (Cell.refl _) h

/-- The two bookkeeping cells around Π' compose (`xcLS1_W52braid = gamma1PiPrimeWord` textually). -/
theorem xlc_rebr_WPi_C2 (d : TwoDualizableData A) (h₁ : (xcLS1_WPi (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).braids = (xcLS1_W52braid d).braids)
    (h₂ : (gamma1PiPrimeWord d).braids = (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A).braids) :
    (rebr (xcLS1_WPi (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (xcLS1_W52braid d) h₁ : _ ≅ _) ≪≫ (rebr (gamma1PiPrimeWord d) (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A) h₂ : _ ≅ _) =
      (rebr (xcLS1_WPi (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A) (h₁.trans h₂) : _ ≅ _) :=
  rebr_trans _ _ _ h₁ h₂

/-- `xra_frameIso` of a Word-level iso is `xra_frameIso'` of it (`xra_retype` is the identity by structure eta). -/
theorem xlc_frameIso_eq' (d : TwoDualizableData A) (M N P : A ⟶ A) {w₁ w₂ : xra_TenWord d} (η : w₁.eval ≅ w₂.eval) :
    xra_frameIso' d M N P η = xra_frameIso d M N P η := rfl

set_option maxHeartbeats 1000000 in
/-- The two whiskered cells of the opened slot frame merge into the slot's `Ξ^Z` and the second bookkeeping `rebr`. -/
theorem xlc_whisk_merge (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xlc_whiskT d M N P (rebr (gamma1SlotPiJWord d) (Word.fill A (xL_A1W0 d)) (xla_slotA_br1 d) : _ ≅ _) ≪≫ xlc_whiskT d M N P (xla_slotA d) =
      xlc_whiskT d M N P (slotBraidCompat d) ≪≫
        xlc_whiskT d M N P (rebr (gamma1SlotPiPrimeWord d) (Word.fill A (xL_B1W0 d)) (xla_slotA_br2 d).symm : _ ≅ _) := by
  erw [xlc_whiskT_trans, xlc_slotA_rebr_eq, ← xlc_whiskT_trans]
  rfl

set_option maxHeartbeats 1000000 in
/-- The Word-level tail glue: the three bookkeeping cells around `xcLS1_chainLHS` compose to `xcLS1_cell` and `rebr xcLS1_WPi tenWordC2`. -/
theorem xlc_tail_glue_word (d : TwoDualizableData A)
    (h₀ : (xcLAZ_W0 (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).braids = (xcLS1_W39braid d).braids)
    (h₁ : (xcLS1_W39braid d).braids = (xcLS1_WZ (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).braids) (h₂ : (xcLS1_WPi (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).braids = (xcLS1_W52braid d).braids) :
    (rebr (xcLAZ_W0 (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (xcLS1_W39braid d) h₀ : _ ≅ _) ≪≫
        ((rebr (xcLS1_W39braid d) (xcLS1_WZ (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) h₁ : _ ≅ _) ≪≫ xcLS1_chainLHS (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A) ≪≫ (rebr (xcLS1_WPi (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (xcLS1_W52braid d) h₂ : _ ≅ _)) ≪≫
        (rebr (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A) (gamma1PiPrimeWord d) rfl : _ ≅ _).symm =
      xcLS1_cell (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A) ≪≫ (rebr (xcLS1_WPi (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A) (xlc_brC2 d) : _ ≅ _) := by
  erw [rebr_symm, ← Iso.trans_assoc, ← Iso.trans_assoc, rebr_trans, xlc_rebr_AZ_WZ, Iso.refl_trans, xcLS1_chainEq, Iso.trans_assoc,
    xlc_rebr_WPi_C2]

set_option maxHeartbeats 1000000 in
/-- **The tail glue** in γ₁'s frame: the three frame cells of the right side after T2–T5 are `xlc_segS1 ≪≫ xlc_segC2`. -/
theorem xlc_tail_glue (d : TwoDualizableData A) (M N P : A ⟶ A)
    (h₀ : (xcLAZ_W0 (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).braids = (xcLS1_W39braid d).braids)
    (h₁ : (xcLS1_W39braid d).braids = (xcLS1_WZ (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).braids) (h₂ : (xcLS1_WPi (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).braids = (xcLS1_W52braid d).braids) :
    xra_frameIso d M N P (rebr (xcLAZ_W0 (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (xcLS1_W39braid d) h₀ : _ ≅ _) ≪≫
        xra_frameIso' d M N P ((rebr (xcLS1_W39braid d) (xcLS1_WZ (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) h₁ : _ ≅ _) ≪≫ xcLS1_chainLHS (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A) ≪≫
          (rebr (xcLS1_WPi (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (xcLS1_W52braid d) h₂ : _ ≅ _)) ≪≫
        xra_frameIso d M N P (rebr (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A) (gamma1PiPrimeWord d) rfl : _ ≅ _).symm =
      xlc_segS1 d M N P ≪≫ xlc_segC2 d M N P := by
  have e : xra_frameIso' d M N P ((rebr (xcLS1_W39braid d) (xcLS1_WZ (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) h₁ : _ ≅ _) ≪≫ xcLS1_chainLHS (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A) ≪≫
      (rebr (xcLS1_WPi (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (xcLS1_W52braid d) h₂ : _ ≅ _)) =
    xra_frameIso d M N P ((rebr (xcLS1_W39braid d) (xcLS1_WZ (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) h₁ : _ ≅ _) ≪≫ xcLS1_chainLHS (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A) ≪≫
      (rebr (xcLS1_WPi (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (xcLS1_W52braid d) h₂ : _ ≅ _)) := rfl
  rw [e]
  erw [xra_frameIso_trans, xra_frameIso_trans, xlc_tail_glue_word]
  unfold xlc_segS1 xlc_segC2
  erw [xra_frameIso_trans]

set_option maxHeartbeats 1000000 in
/-- The A-side transport-form carry retyped at the ten-strand word `xlc_WA` (`xlc_lift (xL_A1W0 d) = (xlc_WA d).eval` definitionally; the
identification is made ONCE here, so that the chain's unifications are syntactic). -/
def xlc_KA (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xlc_frameT d M N P (Word.fill A (xL_A1W0 d)).eval ≅ xiRWordA d M N P (xlc_WA d) := xlc_carryT d M N P (xL_A1W0 d)

set_option maxHeartbeats 1000000 in
/-- The B-side transport-form carry retyped at `xlc_WB`. -/
def xlc_KB (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xlc_frameT d M N P (Word.fill A (xL_B1W0 d)).eval ≅ xiRWordA d M N P (xlc_WB d) := xlc_carryT d M N P (xL_B1W0 d)

set_option maxHeartbeats 1000000 in
/-- SEG-A through the retyped carry. -/
theorem xlc_segA_r (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eACarry35 d M N P ≪≫ gamma1JStep38 d M N P ≪≫ gamma1JStep39 d M N P ≪≫ gamma1JStep40 d M N P ≪≫ gamma1JStep41 d M N P ≪≫
        (xiRSigmaA d M N P (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A) rfl).symm ≪≫ xlc_segJ d M N P =
      xlc_openT_A d M N P ≪≫ xlc_whiskT d M N P (rebr (gamma1SlotPiJWord d) (Word.fill A (xL_A1W0 d)) (xla_slotA_br1 d) : _ ≅ _) ≪≫ xlc_KA d M N P :=
  xlc_segA d M N P

set_option maxHeartbeats 1000000 in
/-- SEG-L through the retyped carries. -/
theorem xlc_segL_r (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xlc_KA d M N P ≪≫ xlc_segLift d M N P = xlc_whiskT d M N P (xla_slotA d) ≪≫ xlc_KB d M N P :=
  xlc_segL d M N P

set_option maxHeartbeats 4000000 in
/-- **The left half**: `xla_bA ≪≫ xiRCore` in the normal form (SEG-F, SEG-A, SEG-L, the slot cell, T1, the tail-opening square; the combinatorics in
`xlc_assemble_left`). -/
theorem xlc_core_left (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xla_bA d M N P ≪≫ xiRCore d M N P (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A) (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A) rfl rfl =
      gamma1SlotXi d M N P (gamma1SlotZ1 d) ≪≫ g1eBOp39A d M N P ≪≫ g1eBOp39B d M N P ≪≫ xlc_openT_B d M N P ≪≫
        xlc_whiskT d M N P (rebr (gamma1SlotPiPrimeWord d) (Word.fill A (xL_B1W0 d)) (xla_slotA_br2 d).symm : _ ≅ _) ≪≫
        xlc_KB d M N P ≪≫ xlc_segIC d M N P ≪≫ xlc_segS1 d M N P ≪≫ xlc_segC2 d M N P := by
  rw [xra_gammaXi_frame, xlc_gammaChain_eq]
  unfold xla_bA xlc_chain g1eAOpenNA g1eABr35
  exact xlc_assemble_left (xlc_segA_r d M N P) (xlc_segL_r d M N P) (xlc_whisk_merge d M N P) (xlc_openT_A_slot d M N P) (xla_tailOpen_sq d M N P)

end

end TwoDualizableData

end Cattrace
