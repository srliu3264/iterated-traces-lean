import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreConv
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreFrames

/-! # `XiLAssemblyCoreCarry`: the carry of `E*_8` and `P` in transport form (v2 of `xla_core`), part 4

DEFINITIONS MODULE (G3 left holder of `gamma1Slot_xi`, 2026-10-30; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreCarry`;
prefix `xlc_`; 0 sorry). `xlc_carryT w : xlc_frameT (w at A) ≅ xra_frameOf (xlc_lift w)` — the two openings' carries of `E*_8` and `P` from the tail
of the opened slot frame to the front of γ₁'s frame, written ONCE, generic in the slot hole word `w : Word xlc_sw xlc_tw`, with the passages through
the braid block as the hole-word transports `(Word.transport (xL_srcIns d) w)⁻¹`, `(Word.transport (xla_boxIns d P) w)⁻¹` (the ladders' form) between
the insertion-form conversions of `XiLAssemblyCoreConv`, and the event passes as G4's own bricks. SEG-A: `g1eACarry35 ≪≫ J38…41 ≪≫ σ_A⁻¹ ≪≫ xlc_segJ
= xlc_openT_A ≪≫ xlc_whiskT (rebr …) ≪≫ xlc_carryT (xL_A1W0 d)`; SEG-B likewise at `xL_B1W0 d` (modules XiLAssemblyCoreSegA/SegB). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-! ## The carry of `E*_8` and `P` in transport form, generic in the hole word -/

/-- The braid block of a slot hole word `w` lifted to the bundle, re-nested to the ten-strand objects: `xL_rIn ⊙ (w at Zb) ⊙ xL_rOut` as a 1-cell
(for `w = xL_A1W0 d` it is `(xlc_WA d).eval` definitionally, `(Word.fill Zb w).eval = (Word.fill A (w.subst σ₃)).eval` for the closed words). -/
abbrev xlc_lift (d : TwoDualizableData A) (w : Word (xlc_sw d) (xlc_tw d)) : xra_tenSrc d ⟶ xra_tenTgt d :=
  (xL_rIn (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).eval ≫ ((Word.fill (A ⊗ (d.dual ⊗ A)) w).eval ≫ (xL_rOut (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).eval)

/-- `E*_8`'s source carried back through the braid block `w`: `(Word.transport (xL_srcIns d) w)⁻¹` between the two insertion-form conversions.
From `w at A` followed by G4's E8 (target form, strand 1) to G4's E8 (source form, strand 5) followed by the lifted block. -/
def xlc_srcThrough (d : TwoDualizableData A) (w : Word (xlc_sw d) (xlc_tw d)) :
    (Word.fill A w).eval ≫ (𝟙 A ⊗ₘ srcIns (xlc_R7 d) d.evDual) ≅
      (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ srcIns (xlc_R3 d) d.evDual))))) ≫ xlc_lift d w :=
  whiskerLeftIso _ (xlc_srcConvT d).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (Word.transport (xL_srcIns d) w).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerRightIso (xlc_srcConvS d).symm _ ≪≫ α_ _ _ _

/-- The box `P` carried back through the lifted braid block: `(Word.transport (xla_boxIns d P) w)⁻¹` between the two box conversions.
From the lifted block followed by G4's `P` on strand 3 to G4's `P` on strand 7 followed by the lifted block. -/
def xlc_boxThrough (d : TwoDualizableData A) (P : A ⟶ A) (w : Word (xlc_sw d) (xlc_tw d)) :
    xlc_lift d w ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (xlc_R7 d)))) ≅
      (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (xlc_R3 d)))))))) ≫ xlc_lift d w :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _ (xlc_boxConvT d P).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (Word.transport (xla_boxIns d P) w).symm _ ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (xlc_boxConvS d P).symm _ ≪≫ α_ _ _ _

set_option maxHeartbeats 4000000 in
/-- **The carry in transport form**, generic in the slot hole word `w`: from the opened slot frame at `w` (E8, C7, P at the tail) to γ₁'s frame at the
lifted block `xlc_lift w` (E8 and P in front). G4's carry program with the braid block as ONE factor: E8 past `Ed, Ca, E6` (the `srcBottomPast`
bricks of `g1eACarry35Step1–3`), E8 through the block (`xlc_srcThrough`: the transport `(Word.transport (xL_srcIns d) w)⁻¹`), E8 past
`N, M, C5, Eb, C1` (the bricks of Steps 8–12), `P` past `C7, Ed, Ca, E6` (Steps 13–16), `P` through the block (`xlc_boxThrough`: the transport
`(Word.transport (xla_boxIns d P) w)⁻¹`). At `w = xL_A1W0 d` it is the transport form of `g1eACarry35 ≪≫ gamma1JStep38 … 41` (SEG-A), at
`w = xL_B1W0 d` that of the E8/P moves of `g1eBCarry39` (SEG-B). -/
def xlc_carryT (d : TwoDualizableData A) (M N P : A ⟶ A) (w : Word (xlc_sw d) (xlc_tw d)) :
    xlc_frameT d M N P (Word.fill A w).eval ≅ xra_frameOf d M N P (xlc_lift d w) :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (srcBottomPast d.evDual (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) _ ≪≫ α_ _ _ _))))))))) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))))) _ ≪≫ α_ _ _ _)))))))) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))))))) _ ≪≫ α_ _ _ _))))))) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (xlc_srcThrough d w) _ ≪≫ α_ _ _ _)))))) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N)))))))) _ ≪≫ α_ _ _ _))))) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual ((blockInterchange M (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ assoc d.dual A (d.dual ⊗ (d.dual ⊗ A)))))).symm))) _ ≪≫ α_ _ _ _)))) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso ((srcBottomPast d.coev (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ assoc d.dual A (d.dual ⊗ (d.dual ⊗ A))))))).symm) _ ≪≫ α_ _ _ _))) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.evDual (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)))))) _ ≪≫ α_ _ _ _)) ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso ((srcBottomPast d.coev (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))).symm) _ ≪≫ α_ _ _ _) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso ((sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).symm) _ ≪≫ α_ _ _ _))))))))))) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange P (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) _ ≪≫ α_ _ _ _)))))))))) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange P (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) _ ≪≫ α_ _ _ _))))))))) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange P (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) _ ≪≫ α_ _ _ _)))))))) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (xlc_boxThrough d P w) _ ≪≫ α_ _ _ _)))))))

end

end TwoDualizableData

end Cattrace
