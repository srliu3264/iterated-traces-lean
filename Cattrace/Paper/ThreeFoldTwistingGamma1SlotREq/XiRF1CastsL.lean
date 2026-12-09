import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.BridgeRA46
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.BridgeRA46p2
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.BridgeRA46p3
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Chains
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Core1
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Core2
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.EvalIsCast
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.TransportCast
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiSigma
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRChainDefsChain
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRReorderCastChain
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegABoxRows

/-! # `XiRF1CastsL`: F1's LEFT side — every cast factor is a cast (phase 0 of the direct route)

G3 worker LEFT_HOLDER for the F1 assembler, 2026-10-31 (module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRF1CastsL`;
SCOPE_F1_DIRECT.md §3 phase 0, §5 module 1; REFERENCE.md §5).  The LEFT side of `xrs_frame_transport` is
`A1 ≪≫ … ≪≫ A42 ≪≫ σ_A⁻¹ ≪≫ xrs_slotChainFrame` (`g1eRACarry46Step k`, `BridgeRA46*`); its 29 non-Σ factors (the 13 Σ-steps are
`r0/SIGMA_STEPS.md`'s) are, under the quasistrict fields (`coord/changes/quasistrict.md`), casts.  This module proves `IsCastIso` for
each of them and exports the 1-cell equality each gives (`xrs_eq_*`, the `choose` of `IsCast`'s existential).

Recipe (probes `xiL_holder/f1/ProbeL_*.lean`): `unfold` the step and its `g1eRACarry46U k` cells, then the kit's closure
(`NecklaceCasts.Tactic.kit_closure`, with the local strict and Gray-monoid instances).  The closure tries `assumption` first at every
node, so the three kinds of cells it has no rule for are given to it as local hypotheses:

* the bookkeeping cells `g1eRACarry46Aux k` / `g1eRACarry46U k Aux j`: `rebr w₁ w₂ h` → `rebr_isCast` (EvalIsCast);
  the one-hole `Word.transport f w` → `Word.transport_isCast` (TransportCast; the hole count by its `simp` autoparam);
* `srcBottomPast d.coev E` at a braid letter `E` (the CAST_SIGMACROSS step A29): the kit row `isCast_srcBottomPast_braid S w`
  (NecklaceCasts.Core2) at `w` the letter reified as a `Word` (`xrs_f1_wA29`; `w.eval ≡ E` by `rfl`).  This is the generic QS.3 row
  SCOPE §7 item 1 asked for: no new row is needed, the hypothesis form is `E = w.eval` for an explicit `Word`. -/

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.Quasistrict

universe w v u

namespace Cattrace
namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] Cattrace.MonoidalBicategory.strict Cattrace.MonoidalBicategory.isGrayMonoid

/-! ## The 29 cast steps, in order -/

set_option maxHeartbeats 2000000 in
/-- A4: Carry move 4 on the opened `g1rAWord46`: the slide `t3` of the sink `Ca` undone (the inverse of the slide's cell). Bookkeeping cells assumed: none. -/
theorem xrs_isCast_g1eRACarry46Step4 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (g1eRACarry46Step4 d M N P) := by
  unfold g1eRACarry46Step4 g1eRACarry46U4
  kit_closure

/-- The 1-cell equality A4 exports (REFERENCE.md §5): the cast's two ends. -/
theorem xrs_eq_g1eRACarry46Step4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eRACarry46Word3 d M N P = g1eRACarry46Word4 d M N P :=
  (xrs_isCast_g1eRACarry46Step4 d M N P).choose

set_option maxHeartbeats 2000000 in
/-- A7: Carry move 7 on the opened `g1rAWord46`: the slide `t2` of the sink `Ed` undone (the inverse of the slide's cell). Bookkeeping cells assumed: none. -/
theorem xrs_isCast_g1eRACarry46Step7 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (g1eRACarry46Step7 d M N P) := by
  unfold g1eRACarry46Step7 g1eRACarry46U7
  kit_closure

/-- The 1-cell equality A7 exports (REFERENCE.md §5): the cast's two ends. -/
theorem xrs_eq_g1eRACarry46Step7 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eRACarry46Word6 d M N P = g1eRACarry46Word7 d M N P :=
  (xrs_isCast_g1eRACarry46Step7 d M N P).choose

set_option maxHeartbeats 2000000 in
/-- A9: Carry move 9 on the opened `g1rAWord46`: the slide `t1` of the sink `Ca` undone (the inverse of the slide's cell). Bookkeeping cells assumed: none. -/
theorem xrs_isCast_g1eRACarry46Step9 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (g1eRACarry46Step9 d M N P) := by
  unfold g1eRACarry46Step9 g1eRACarry46U9
  kit_closure

/-- The 1-cell equality A9 exports (REFERENCE.md §5): the cast's two ends. -/
theorem xrs_eq_g1eRACarry46Step9 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eRACarry46Word8 d M N P = g1eRACarry46Word9 d M N P :=
  (xrs_isCast_g1eRACarry46Step9 d M N P).choose

set_option maxHeartbeats 2000000 in
/-- A10: Carry move 10 on the opened `g1rAWord46`: the source `C5` carried back across `s8a` inside its W-bundle (G3's transport cell along the source). Bookkeeping cells assumed: none. -/
theorem xrs_isCast_g1eRACarry46Step10 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (g1eRACarry46Step10 d M N P) := by
  unfold g1eRACarry46Step10
  kit_closure

/-- The 1-cell equality A10 exports (REFERENCE.md §5): the cast's two ends. -/
theorem xrs_eq_g1eRACarry46Step10 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eRACarry46Word9 d M N P = g1eRACarry46Word10 d M N P :=
  (xrs_isCast_g1eRACarry46Step10 d M N P).choose

set_option maxHeartbeats 2000000 in
/-- A11: Carry move 11 on the opened `g1rAWord46`: the sink `E6` back across `s8a` (the inverse of its carry across it). Bookkeeping cells assumed: none. -/
theorem xrs_isCast_g1eRACarry46Step11 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (g1eRACarry46Step11 d M N P) := by
  unfold g1eRACarry46Step11 g1eRACarry46U10
  kit_closure

/-- The 1-cell equality A11 exports (REFERENCE.md §5): the cast's two ends. -/
theorem xrs_eq_g1eRACarry46Step11 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eRACarry46Word10 d M N P = g1eRACarry46Word11 d M N P :=
  (xrs_isCast_g1eRACarry46Step11 d M N P).choose

set_option maxHeartbeats 2000000 in
/-- A12: Carry move 12 on the opened `g1rAWord46`: the syllepsis pair `s8a`, `s8b` cancelled (the inverse of its insertion: G3's core). Bookkeeping cells assumed: none. -/
theorem xrs_isCast_g1eRACarry46Step12 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (g1eRACarry46Step12 d M N P) := by
  unfold g1eRACarry46Step12 g1eRACarry46U11
  kit_closure

/-- The 1-cell equality A12 exports (REFERENCE.md §5): the cast's two ends. -/
theorem xrs_eq_g1eRACarry46Step12 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eRACarry46Word11 d M N P = g1eRACarry46Word12 d M N P :=
  (xrs_isCast_g1eRACarry46Step12 d M N P).choose

set_option maxHeartbeats 2000000 in
/-- A13: Carry move 13 on the opened `g1rAWord46`: the box `P` forward across `beta1` (the inverse of the box's carry back across it). Bookkeeping cells assumed: g1eRACarry46U12Aux1. -/
theorem xrs_isCast_g1eRACarry46Step13 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (g1eRACarry46Step13 d M N P) := by
  have h1 : IsCastIso (g1eRACarry46U12Aux1 d M N P) := by unfold g1eRACarry46U12Aux1; exact Word.transport_isCast _ _
  unfold g1eRACarry46Step13 g1eRACarry46U12
  kit_closure

/-- The 1-cell equality A13 exports (REFERENCE.md §5): the cast's two ends. -/
theorem xrs_eq_g1eRACarry46Step13 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eRACarry46Word12 d M N P = g1eRACarry46Word13 d M N P :=
  (xrs_isCast_g1eRACarry46Step13 d M N P).choose

set_option maxHeartbeats 2000000 in
/-- A15: Carry move 15 on the opened `g1rAWord46`: `beta1` past `N` (the slot step undone: the inverse of its cell). Bookkeeping cells assumed: g1eRACarry46U14Aux1. -/
theorem xrs_isCast_g1eRACarry46Step15 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (g1eRACarry46Step15 d M N P) := by
  have h1 : IsCastIso (g1eRACarry46U14Aux1 d M N P) := by unfold g1eRACarry46U14Aux1; exact Word.transport_isCast _ _
  unfold g1eRACarry46Step15 g1eRACarry46U14
  kit_closure

/-- The 1-cell equality A15 exports (REFERENCE.md §5): the cast's two ends. -/
theorem xrs_eq_g1eRACarry46Step15 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eRACarry46Word14 d M N P = g1eRACarry46Word15 d M N P :=
  (xrs_isCast_g1eRACarry46Step15 d M N P).choose

set_option maxHeartbeats 2000000 in
/-- A17: Carry move 17 on the opened `g1rAWord46`: the box `M` forward across `beta1` (the inverse of the box's carry back across it). Bookkeeping cells assumed: g1eRACarry46U16Aux1. -/
theorem xrs_isCast_g1eRACarry46Step17 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (g1eRACarry46Step17 d M N P) := by
  have h1 : IsCastIso (g1eRACarry46U16Aux1 d M N P) := by unfold g1eRACarry46U16Aux1; exact Word.transport_isCast _ _
  unfold g1eRACarry46Step17 g1eRACarry46U16
  kit_closure

/-- The 1-cell equality A17 exports (REFERENCE.md §5): the cast's two ends. -/
theorem xrs_eq_g1eRACarry46Step17 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eRACarry46Word16 d M N P = g1eRACarry46Word17 d M N P :=
  (xrs_isCast_g1eRACarry46Step17 d M N P).choose

set_option maxHeartbeats 2000000 in
/-- A18: Carry move 18 on the opened `g1rAWord46`: the crossing `beta1` back past the top insertion `Eb` (the inverse of the insertion's carry before it). Bookkeeping cells assumed: g1eRACarry46U17Aux1. -/
theorem xrs_isCast_g1eRACarry46Step18 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (g1eRACarry46Step18 d M N P) := by
  have h1 : IsCastIso (g1eRACarry46U17Aux1 d M N P) := by unfold g1eRACarry46U17Aux1; exact rebr_isCast _ _ _
  unfold g1eRACarry46Step18 g1eRACarry46U17
  kit_closure

/-- The 1-cell equality A18 exports (REFERENCE.md §5): the cast's two ends. -/
theorem xrs_eq_g1eRACarry46Step18 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eRACarry46Word17 d M N P = g1eRACarry46Word18 d M N P :=
  (xrs_isCast_g1eRACarry46Step18 d M N P).choose

set_option maxHeartbeats 2000000 in
/-- A22: Carry move 22 on the opened `g1rAWord46`: `C5` jumps under `ccA*`. Bookkeeping cells assumed: none. -/
theorem xrs_isCast_g1eRACarry46Step22 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (g1eRACarry46Step22 d M N P) := by
  unfold g1eRACarry46Step22
  kit_closure

/-- The 1-cell equality A22 exports (REFERENCE.md §5): the cast's two ends. -/
theorem xrs_eq_g1eRACarry46Step22 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eRACarry46Word21 d M N P = g1eRACarry46Word22 d M N P :=
  (xrs_isCast_g1eRACarry46Step22 d M N P).choose

set_option maxHeartbeats 2000000 in
/-- A23: Carry move 23 on the opened `g1rAWord46`: `C5` jumps under `pA`. Bookkeeping cells assumed: none. -/
theorem xrs_isCast_g1eRACarry46Step23 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (g1eRACarry46Step23 d M N P) := by
  unfold g1eRACarry46Step23
  kit_closure

/-- The 1-cell equality A23 exports (REFERENCE.md §5): the cast's two ends. -/
theorem xrs_eq_g1eRACarry46Step23 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eRACarry46Word22 d M N P = g1eRACarry46Word23 d M N P :=
  (xrs_isCast_g1eRACarry46Step23 d M N P).choose

set_option maxHeartbeats 2000000 in
/-- A24: Carry move 24 on the opened `g1rAWord46`: `C5` jumps under `e8A*`. Bookkeeping cells assumed: none. -/
theorem xrs_isCast_g1eRACarry46Step24 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (g1eRACarry46Step24 d M N P) := by
  unfold g1eRACarry46Step24
  kit_closure

/-- The 1-cell equality A24 exports (REFERENCE.md §5): the cast's two ends. -/
theorem xrs_eq_g1eRACarry46Step24 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eRACarry46Word23 d M N P = g1eRACarry46Word24 d M N P :=
  (xrs_isCast_g1eRACarry46Step24 d M N P).choose

set_option maxHeartbeats 2000000 in
/-- A25: Carry move 25 on the opened `g1rAWord46`: `C5` jumps under `ccA`. Bookkeeping cells assumed: none. -/
theorem xrs_isCast_g1eRACarry46Step25 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (g1eRACarry46Step25 d M N P) := by
  unfold g1eRACarry46Step25
  kit_closure

/-- The 1-cell equality A25 exports (REFERENCE.md §5): the cast's two ends. -/
theorem xrs_eq_g1eRACarry46Step25 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eRACarry46Word24 d M N P = g1eRACarry46Word25 d M N P :=
  (xrs_isCast_g1eRACarry46Step25 d M N P).choose

set_option maxHeartbeats 2000000 in
/-- A26: Carry move 26 on the opened `g1rAWord46`: hexagon merge of `cross_C5_u7`, `cross_C5_u8`. Bookkeeping cells assumed: g1eRACarry46Aux5. -/
theorem xrs_isCast_g1eRACarry46Step26 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (g1eRACarry46Step26 d M N P) := by
  have h1 : IsCastIso (g1eRACarry46Aux5 d M N P) := by unfold g1eRACarry46Aux5; exact rebr_isCast _ _ _
  unfold g1eRACarry46Step26
  kit_closure

/-- The 1-cell equality A26 exports (REFERENCE.md §5): the cast's two ends. -/
theorem xrs_eq_g1eRACarry46Step26 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eRACarry46Word25 d M N P = g1eRACarry46Word26 d M N P :=
  (xrs_isCast_g1eRACarry46Step26 d M N P).choose

set_option maxHeartbeats 2000000 in
/-- A27: Carry move 27 on the opened `g1rAWord46`: hexagon merge of `cross_C5_u6`, `cross_C5_u7+cross_C5_u8`. Bookkeeping cells assumed: g1eRACarry46Aux6. -/
theorem xrs_isCast_g1eRACarry46Step27 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (g1eRACarry46Step27 d M N P) := by
  have h1 : IsCastIso (g1eRACarry46Aux6 d M N P) := by unfold g1eRACarry46Aux6; exact rebr_isCast _ _ _
  unfold g1eRACarry46Step27
  kit_closure

/-- The 1-cell equality A27 exports (REFERENCE.md §5): the cast's two ends. -/
theorem xrs_eq_g1eRACarry46Step27 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eRACarry46Word26 d M N P = g1eRACarry46Word27 d M N P :=
  (xrs_isCast_g1eRACarry46Step27 d M N P).choose

set_option maxHeartbeats 2000000 in
/-- A28: Carry move 28 on the opened `g1rAWord46`: hexagon merge of `cross_C5_u5`, `cross_C5_u6+cross_C5_u7+cross_C5_u8`. Bookkeeping cells assumed: g1eRACarry46Aux7. -/
theorem xrs_isCast_g1eRACarry46Step28 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (g1eRACarry46Step28 d M N P) := by
  have h1 : IsCastIso (g1eRACarry46Aux7 d M N P) := by unfold g1eRACarry46Aux7; exact rebr_isCast _ _ _
  unfold g1eRACarry46Step28
  kit_closure

/-- The 1-cell equality A28 exports (REFERENCE.md §5): the cast's two ends. -/
theorem xrs_eq_g1eRACarry46Step28 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eRACarry46Word27 d M N P = g1eRACarry46Word28 d M N P :=
  (xrs_isCast_g1eRACarry46Step28 d M N P).choose

/-- The braid letter `srcBottomPast` passes at A29 (as the step spells it), reified as a `Word`: its `eval` is the letter by `rfl`. -/
abbrev xrs_f1_wA29 (d : TwoDualizableData A) := (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))))))
set_option maxHeartbeats 2000000 in
/-- A29: Carry move 29 on the opened `g1rAWord46`: `C5` past `beta1`. Bookkeeping cells assumed: none. -/
theorem xrs_isCast_g1eRACarry46Step29 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (g1eRACarry46Step29 d M N P) := by
  have hE : IsCastIso (srcBottomPast d.coev ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual))))))))) := isCast_srcBottomPast_braid d.coev (xrs_f1_wA29 d)
  unfold g1eRACarry46Step29
  kit_closure

/-- The 1-cell equality A29 exports (REFERENCE.md §5): the cast's two ends. -/
theorem xrs_eq_g1eRACarry46Step29 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eRACarry46Word28 d M N P = g1eRACarry46Word29 d M N P :=
  (xrs_isCast_g1eRACarry46Step29 d M N P).choose

set_option maxHeartbeats 2000000 in
/-- A30: Carry move 30 on the opened `g1rAWord46`: the sink `E6` carried forward across `jEb`, its pair joining the Z-bundle (G3's transport cell along the sink, `.symm`). Bookkeeping cells assumed: none. -/
theorem xrs_isCast_g1eRACarry46Step30 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (g1eRACarry46Step30 d M N P) := by
  unfold g1eRACarry46Step30
  kit_closure

/-- The 1-cell equality A30 exports (REFERENCE.md §5): the cast's two ends. -/
theorem xrs_eq_g1eRACarry46Step30 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eRACarry46Word29 d M N P = g1eRACarry46Word30 d M N P :=
  (xrs_isCast_g1eRACarry46Step30 d M N P).choose

set_option maxHeartbeats 2000000 in
/-- A31: Carry move 31 on the opened `g1rAWord46`: hexagon split of `jEb` at `c5A*`. Bookkeeping cells assumed: g1eRACarry46Aux9, g1eRACarry46Aux8. -/
theorem xrs_isCast_g1eRACarry46Step31 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (g1eRACarry46Step31 d M N P) := by
  have h1 : IsCastIso (g1eRACarry46Aux9 d M N P) := by unfold g1eRACarry46Aux9; exact rebr_isCast _ _ _
  have h2 : IsCastIso (g1eRACarry46Aux8 d M N P) := by unfold g1eRACarry46Aux8; exact rebr_isCast _ _ _
  unfold g1eRACarry46Step31
  kit_closure

/-- The 1-cell equality A31 exports (REFERENCE.md §5): the cast's two ends. -/
theorem xrs_eq_g1eRACarry46Step31 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eRACarry46Word30 d M N P = g1eRACarry46Word31 d M N P :=
  (xrs_isCast_g1eRACarry46Step31 d M N P).choose

set_option maxHeartbeats 2000000 in
/-- A33: Carry move 33 on the opened `g1rAWord46`: `Eb` past `beta4`. Bookkeeping cells assumed: g1eRACarry46Aux10. -/
theorem xrs_isCast_g1eRACarry46Step33 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (g1eRACarry46Step33 d M N P) := by
  have h1 : IsCastIso (g1eRACarry46Aux10 d M N P) := by unfold g1eRACarry46Aux10; exact Word.transport_isCast _ _
  unfold g1eRACarry46Step33
  kit_closure

/-- The 1-cell equality A33 exports (REFERENCE.md §5): the cast's two ends. -/
theorem xrs_eq_g1eRACarry46Step33 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eRACarry46Word32 d M N P = g1eRACarry46Word33 d M N P :=
  (xrs_isCast_g1eRACarry46Step33 d M N P).choose

set_option maxHeartbeats 2000000 in
/-- A34: Carry move 34 on the opened `g1rAWord46`: the top insertion `Eb` carried before `beta1`. Bookkeeping cells assumed: g1eRACarry46Aux11. -/
theorem xrs_isCast_g1eRACarry46Step34 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (g1eRACarry46Step34 d M N P) := by
  have h1 : IsCastIso (g1eRACarry46Aux11 d M N P) := by unfold g1eRACarry46Aux11; exact rebr_isCast _ _ _
  unfold g1eRACarry46Step34
  kit_closure

/-- The 1-cell equality A34 exports (REFERENCE.md §5): the cast's two ends. -/
theorem xrs_eq_g1eRACarry46Step34 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eRACarry46Word33 d M N P = g1eRACarry46Word34 d M N P :=
  (xrs_isCast_g1eRACarry46Step34 d M N P).choose

set_option maxHeartbeats 2000000 in
/-- A36: Carry move 36 on the opened `g1rAWord46`: `M` past `beta4`. Bookkeeping cells assumed: g1eRACarry46Aux12. -/
theorem xrs_isCast_g1eRACarry46Step36 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (g1eRACarry46Step36 d M N P) := by
  have h1 : IsCastIso (g1eRACarry46Aux12 d M N P) := by unfold g1eRACarry46Aux12; exact Word.transport_isCast _ _
  unfold g1eRACarry46Step36
  kit_closure

/-- The 1-cell equality A36 exports (REFERENCE.md §5): the cast's two ends. -/
theorem xrs_eq_g1eRACarry46Step36 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eRACarry46Word35 d M N P = g1eRACarry46Word36 d M N P :=
  (xrs_isCast_g1eRACarry46Step36 d M N P).choose

set_option maxHeartbeats 2000000 in
/-- A37: Carry move 37 on the opened `g1rAWord46`: `M` across `beta1` (its strand braided). Bookkeeping cells assumed: g1eRACarry46Aux13. -/
theorem xrs_isCast_g1eRACarry46Step37 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (g1eRACarry46Step37 d M N P) := by
  have h1 : IsCastIso (g1eRACarry46Aux13 d M N P) := by unfold g1eRACarry46Aux13; exact Word.transport_isCast _ _
  unfold g1eRACarry46Step37
  kit_closure

/-- The 1-cell equality A37 exports (REFERENCE.md §5): the cast's two ends. -/
theorem xrs_eq_g1eRACarry46Step37 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eRACarry46Word36 d M N P = g1eRACarry46Word37 d M N P :=
  (xrs_isCast_g1eRACarry46Step37 d M N P).choose

set_option maxHeartbeats 2000000 in
/-- A38: Carry move 38 on the opened `g1rAWord46`: `N` past `beta4`. Bookkeeping cells assumed: g1eRACarry46Aux14. -/
theorem xrs_isCast_g1eRACarry46Step38 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (g1eRACarry46Step38 d M N P) := by
  have h1 : IsCastIso (g1eRACarry46Aux14 d M N P) := by unfold g1eRACarry46Aux14; exact Word.transport_isCast _ _
  unfold g1eRACarry46Step38
  kit_closure

/-- The 1-cell equality A38 exports (REFERENCE.md §5): the cast's two ends. -/
theorem xrs_eq_g1eRACarry46Step38 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eRACarry46Word37 d M N P = g1eRACarry46Word38 d M N P :=
  (xrs_isCast_g1eRACarry46Step38 d M N P).choose

set_option maxHeartbeats 2000000 in
/-- A39: Carry move 39 on the opened `g1rAWord46`: `N` past `beta1`. Bookkeeping cells assumed: g1eRACarry46Aux15. -/
theorem xrs_isCast_g1eRACarry46Step39 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (g1eRACarry46Step39 d M N P) := by
  have h1 : IsCastIso (g1eRACarry46Aux15 d M N P) := by unfold g1eRACarry46Aux15; exact Word.transport_isCast _ _
  unfold g1eRACarry46Step39
  kit_closure

/-- The 1-cell equality A39 exports (REFERENCE.md §5): the cast's two ends. -/
theorem xrs_eq_g1eRACarry46Step39 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eRACarry46Word38 d M N P = g1eRACarry46Word39 d M N P :=
  (xrs_isCast_g1eRACarry46Step39 d M N P).choose

set_option maxHeartbeats 2000000 in
/-- A40: Carry move 40 on the opened `g1rAWord46`: `P` across `beta4` (its strand braided). Bookkeeping cells assumed: g1eRACarry46Aux16. -/
theorem xrs_isCast_g1eRACarry46Step40 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (g1eRACarry46Step40 d M N P) := by
  have h1 : IsCastIso (g1eRACarry46Aux16 d M N P) := by unfold g1eRACarry46Aux16; exact Word.transport_isCast _ _
  unfold g1eRACarry46Step40
  kit_closure

/-- The 1-cell equality A40 exports (REFERENCE.md §5): the cast's two ends. -/
theorem xrs_eq_g1eRACarry46Step40 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eRACarry46Word39 d M N P = g1eRACarry46Word40 d M N P :=
  (xrs_isCast_g1eRACarry46Step40 d M N P).choose

set_option maxHeartbeats 2000000 in
/-- A41: Carry move 41 on the opened `g1rAWord46`: `P` across `beta1` (its strand braided). Bookkeeping cells assumed: g1eRACarry46Aux17. -/
theorem xrs_isCast_g1eRACarry46Step41 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (g1eRACarry46Step41 d M N P) := by
  have h1 : IsCastIso (g1eRACarry46Aux17 d M N P) := by unfold g1eRACarry46Aux17; exact Word.transport_isCast _ _
  unfold g1eRACarry46Step41
  kit_closure

/-- The 1-cell equality A41 exports (REFERENCE.md §5): the cast's two ends. -/
theorem xrs_eq_g1eRACarry46Step41 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eRACarry46Word40 d M N P = g1eRACarry46Word41 d M N P :=
  (xrs_isCast_g1eRACarry46Step41 d M N P).choose

set_option maxHeartbeats 2000000 in
/-- A42: Carry move 42 on the opened `g1rAWord46`: `beta2` past `beta4`. Bookkeeping cells assumed: g1eRACarry46Aux18. -/
theorem xrs_isCast_g1eRACarry46Step42 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (g1eRACarry46Step42 d M N P) := by
  have h1 : IsCastIso (g1eRACarry46Aux18 d M N P) := by unfold g1eRACarry46Aux18; exact Word.transport_isCast _ _
  unfold g1eRACarry46Step42
  kit_closure

/-- The 1-cell equality A42 exports (REFERENCE.md §5): the cast's two ends. -/
theorem xrs_eq_g1eRACarry46Step42 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eRACarry46Word41 d M N P = gamma1JWord41 d M N P :=
  (xrs_isCast_g1eRACarry46Step42 d M N P).choose

/-! ## The two frame factors after A42: σ_A⁻¹ and the slot-order chain -/

/-! σ_A at `tenWordJ` is a landed row: K5B_T35's `xlcb_isCast_sigmaA` (`XiLAssemblyCoreSegABoxRows.lean:139`); the LEFT side's
factor after A42 is its `.symm`. -/

/-- σ_A⁻¹, the LEFT factor as `xra_bA` spells it. -/
theorem xrs_isCast_sigmaA_inv (d : TwoDualizableData A) (M N P : A ⟶ A) :
    IsCastIso (xiRSigmaA d M N P (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A) rfl).symm :=
  (xlcb_isCast_sigmaA d M N P).symm

/-- The 1-cell equality σ_A exports: γ₁'s word is the frame's word at `tenWordJ`. -/
theorem xrs_eq_sigmaA (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xiRWordA d M N P (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A) = gamma1JWord41 d M N P :=
  (xlcb_isCast_sigmaA d M N P).choose

/-- The slot-order chain in the frame is a cast: the landed `isCast_xrs_slotChainW` (`XiRReorderCastChain`) whiskered into the frame by
K5B_T35's `xlcb_isCast_frameIso` (`XiLAssemblyCoreSegABoxRows`). -/
theorem xrs_isCast_slotChainFrame (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (xrs_slotChainFrame d M N P) := by
  unfold xrs_slotChainFrame
  exact xlcb_isCast_frameIso d M N P (isCast_xrs_slotChainW d)

/-- The 1-cell equality the chain exports: the frame at `tenWordJ` is the frame at `tenWordC2`. -/
theorem xrs_eq_slotChainFrame (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xiRWordA d M N P (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A) = xiRWordA d M N P (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A) :=
  (xrs_isCast_slotChainFrame d M N P).choose

end TwoDualizableData
end Cattrace
