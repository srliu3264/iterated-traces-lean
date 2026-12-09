import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreCarry
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreDefs
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblySlotLadder
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyBoxLadder
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_Reorder
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegLCore

/-! # `XiLAssemblyCoreSegL`: SEG-L — the ladder square in the frames

STATEMENT MODULE (G3 left holder of `gamma1Slot_xi`, 2026-10-30; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegL`;
prefix `xlc_`; one `sorry`, `xlc_segL`). Part of `xla_core` v2 (XiLAssembly): the slot's cell at `A` followed by the B-side transport-form carry is
the A-side transport-form carry followed by the slot's lifted cell in γ₁'s frame.

## Statement
`xlc_carryT (xL_A1W0 d) ≪≫ xlc_segLift = xlc_whiskT xla_slotA ≪≫ xlc_carryT (xL_B1W0 d)`, as isos `xlc_frameT (xL_A1W0 at A) ≅ xiRWordA xlc_WB`
(= `xra_frameOf (xlc_lift (xL_B1W0 d))`). Left: the carry of `E8` and `P` through Π_J^Z (transport form), then the slot's lifted `Ξ^Z` in γ₁'s frame
(`xlc_segLift`, the inverse of `xL_reorder`'s right side = `xL_rIn ▷ xL_slotLift ◁ xL_rOut` whiskered, by `xL_reorder`). Right: the slot's cell at
`A` (`xla_slotA = xL_tmplA1 ≪≫ … ≪≫ (xL_tmplB1)⁻¹`, whiskered into the opened slot frame), then the carry through Π'^Z.

## Proof (complete, natural language)
`xlc_carryT w` is the composite of thirteen event passes (G4's bricks, independent of `w`, on factors disjoint from the braid block) and the two
passages through the block, `xlc_srcThrough w` and `xlc_boxThrough w` (the hole-word transports `(Word.transport (xL_srcIns d) w)⁻¹`,
`(Word.transport (xla_boxIns d P) w)⁻¹` between the insertion-form conversions, which do not depend on `w`). (1) Each event pass commutes with a
braid-level cell whiskered into the frame at its position (`xla_evSq`, `whisker_exchange`): so `xlc_whiskT xla_slotA` moves through the passes
1–3, and after the first passage the cell to be moved is the lifted one. (2) The source passage: by `xla_slotLadder`
(`IsModif (Word.transport (xL_srcIns d) (xL_A1W0 d)) (Word.transport (xL_srcIns d) (xL_B1W0 d)) (xL_slotLift d).hom (xla_slotA d).hom`, i.e.
`sw.hom srcIns ◁ xL_slotLift.hom ≫ (transport B1W0).hom = (transport A1W0).hom ≫ xla_slotA.hom ▷ tw.hom srcIns`), conjugated by the conversions
`xlc_srcConvT`/`xlc_srcConvS` and whiskered by `xL_rIn.eval`/`xL_rOut.eval`: `xla_slotA ▷ E8₃ ≫ xlc_srcThrough B1W0 = xlc_srcThrough A1W0 ≫ E8₇ ◁ (xL_rIn ▷
xL_slotLift ◁ xL_rOut)` (the fill/subst identification `(Word.fill Zb w).eval = (Word.fill A (w.subst σ₃)).eval` for the two closed words). (3) The
passes 5–13 move the lifted cell on; (4) the box passage likewise by `xla_boxLadder` (`IsModif (transport boxIns A1W0) (transport boxIns B1W0)
xL_slotLift.hom xL_slotLift.hom`) with `xlc_boxConvT`/`xlc_boxConvS`. (5) The lifted cell in γ₁'s frame, `xra_frameIso' (xL_rIn ▷ xL_slotLift ◁ xL_rOut)`,
is `xlc_segLift` by `xL_reorder` (Iso algebra: `(r₁ ≪≫ IC ≪≫ CS ≪≫ r₂)⁻¹ = (xL_rIn ▷ xL_slotLift⁻¹ ◁ xL_rOut)⁻¹`), the same fill/subst identification.
Axioms expected: standard + the bookkeeping node (`rebr_transport`, `rebr_subst`, `Cell.eval_unique`) through the ladders and `xL_reorder`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

set_option maxHeartbeats 4000000 in
/-- **SEG-L**: the ladder square in the frames — the slot's cell at `A` then the B carry is the A carry then the lifted cell in γ₁'s frame. -/
theorem xlc_segL (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xlc_carryT d M N P (xL_A1W0 d) ≪≫ xlc_segLift d M N P =
      xlc_whiskT d M N P (xla_slotA d) ≪≫ xlc_carryT d M N P (xL_B1W0 d) := by
  have h := xlc_segL_coreS d M N P
  rw [xlc_segL_S_eq] at h
  exact h

end

end TwoDualizableData

end Cattrace
