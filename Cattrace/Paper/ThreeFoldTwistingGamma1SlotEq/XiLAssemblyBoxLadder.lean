import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_SlotLift
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_LadderA1.Block1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_LadderA1.Block2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_LadderA1.Block3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_LadderA1.Block4
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_LadderA2Helpers
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_LadderA3Helpers
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_LadderB4.Block1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_LadderB4.Block2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_LadderB4.Block3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_LadderB4.Block4
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_LadderB3.Block1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_LadderB3.Block2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_LadderB3.Block3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_LadderB3.Block4
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_LadderB2.Block1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_LadderB2.Block2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_LadderB2.Block3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_LadderB2.Block4
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_LadderB1Helpers

/-! # `XiLAssemblyBoxLadder`: the box ladder of the slot's `Ξ^Z` — the box `P` through the slot's rules at `Zb`

FROZEN statement file (G3 left holder of `gamma1Slot_xi`, 2026-10-27 04:46Z; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyBoxLadder`); one `sorry` (`xla_boxLadder`); helper
`xla_boxIns`. Profile: (a)-layer + EV, the box version of the seven ladders: the 1-cell on the hole is `xla_boxIns d P = 𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)
: Zb ⟶ Zb` (the box `P` on the strand `e8A` of the bundle `Zb = ccA ⊗ (e8A* ⊗ e8A)`; A: `gamma1JStep38 … 41`, B: moves 26–37 of
`g1eBCarry39`), the rungs `xaBox_hexR`/`xaBox_hexS` (XiCarryBoxHexR/S) at the letters whose bundle carries the strand, `xaTr_*` in their generic
form, EV elsewhere — the seven ladders' generic-`f` forms (a65b's `xL_ladderB1_p1 … p4` are generic in the carried 1-cell) at `f := xla_boxIns`,
pasted as in `XiLAssemblySlotLadder`; the per-part statements, if the provers prefer them, are `XiLAssemblyBoxLadder<P>` (seven, the lead's
call). Part of the F7 skeleton `XiLAssembly` (CORES_L.md §3.4.F7). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- The box `P` on the strand `e8A` of the bundle `Zb = ccA ⊗ (e8A* ⊗ e8A)`: the 1-cell on the hole for the carries of `P` (A: `gamma1JStep38 … 41`;
B: moves 26–37). -/
abbrev xla_boxIns (d : TwoDualizableData A) (P : A ⟶ A) : A ⊗ (d.dual ⊗ A) ⟶ A ⊗ (d.dual ⊗ A) := 𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)

/-- **The box ladder of the slot's `Ξ^Z`**: the box `P` carried through `Π_J^Z` at `Zb` and the slot's rules at `Zb` commute (the generic-`f`
forms of the seven ladders at `f := xla_boxIns d P`; rungs: `xaBox_hexR/hexS` (the letters whose bundle carries the strand), EV elsewhere). -/
theorem xla_boxLadder (d : TwoDualizableData A) (P : A ⟶ A) :
    IsModif (Word.transport (xla_boxIns d P) (xL_A1W0 d)) (Word.transport (xla_boxIns d P) (xL_B1W0 d))
      (xL_slotLift d).hom (xL_slotLift d).hom := by
  unfold xL_slotLift xL_tmplA1 xL_tmplA2 xL_tmplA3 xL_tmplB4 xL_tmplB3 xL_tmplB2 xL_tmplB1
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Category.assoc]
  exact IsModif.trans' (xL_ladderA1_block1 d (xla_boxIns d P))
      (IsModif.trans' (xL_ladderA1_block2 d (xla_boxIns d P))
      (IsModif.trans' (xL_ladderA1_block3 d (xla_boxIns d P))
      (IsModif.trans' (xL_ladderA1_block4 d (xla_boxIns d P))
      (IsModif.trans' (xL_ladderA2_p1 d (xla_boxIns d P))
      (IsModif.trans' (xL_ladderA2_p2 d (xla_boxIns d P))
      (IsModif.trans' (xL_ladderA2_p3 d (xla_boxIns d P))
      (IsModif.trans' (xL_ladderA2_p4 d (xla_boxIns d P))
      (IsModif.trans' (xL_ladderA3_p1 d (xla_boxIns d P))
      (IsModif.trans' (IsModif.symm_iso (θ := xL_tmplB4_4 d (A ⊗ (d.dual ⊗ A))) (θ' := xL_tmplB4_4 d (A ⊗ (d.dual ⊗ A))) (xL_ladderB4_block4 d (xla_boxIns d P)))
      (IsModif.trans' (IsModif.symm_iso (θ := xL_tmplB4_3 d (A ⊗ (d.dual ⊗ A))) (θ' := xL_tmplB4_3 d (A ⊗ (d.dual ⊗ A))) (xL_ladderB4_block3 d (xla_boxIns d P)))
      (IsModif.trans' (IsModif.symm_iso (θ := xL_tmplB4_2 d (A ⊗ (d.dual ⊗ A))) (θ' := xL_tmplB4_2 d (A ⊗ (d.dual ⊗ A))) (xL_ladderB4_block2 d (xla_boxIns d P)))
      (IsModif.trans' (IsModif.symm_iso (θ := xL_tmplB4_1 d (A ⊗ (d.dual ⊗ A))) (θ' := xL_tmplB4_1 d (A ⊗ (d.dual ⊗ A))) (xL_ladderB4_block1 d (xla_boxIns d P)))
      (IsModif.trans' (IsModif.symm_iso (θ := xL_tmplB3_4 d (A ⊗ (d.dual ⊗ A))) (θ' := xL_tmplB3_4 d (A ⊗ (d.dual ⊗ A))) (xL_ladderB3_block4 d (xla_boxIns d P)))
      (IsModif.trans' (IsModif.symm_iso (θ := xL_tmplB3_3 d (A ⊗ (d.dual ⊗ A))) (θ' := xL_tmplB3_3 d (A ⊗ (d.dual ⊗ A))) (xL_ladderB3_block3 d (xla_boxIns d P)))
      (IsModif.trans' (IsModif.symm_iso (θ := xL_tmplB3_2 d (A ⊗ (d.dual ⊗ A))) (θ' := xL_tmplB3_2 d (A ⊗ (d.dual ⊗ A))) (xL_ladderB3_block2 d (xla_boxIns d P)))
      (IsModif.trans' (IsModif.symm_iso (θ := xL_tmplB3_1 d (A ⊗ (d.dual ⊗ A))) (θ' := xL_tmplB3_1 d (A ⊗ (d.dual ⊗ A))) (xL_ladderB3_block1 d (xla_boxIns d P)))
      (IsModif.trans' (IsModif.symm_iso (θ := xL_tmplB2_4 d (A ⊗ (d.dual ⊗ A))) (θ' := xL_tmplB2_4 d (A ⊗ (d.dual ⊗ A))) (xL_ladderB2_block4 d (xla_boxIns d P)))
      (IsModif.trans' (IsModif.symm_iso (θ := xL_tmplB2_3 d (A ⊗ (d.dual ⊗ A))) (θ' := xL_tmplB2_3 d (A ⊗ (d.dual ⊗ A))) (xL_ladderB2_block3 d (xla_boxIns d P)))
      (IsModif.trans' (IsModif.symm_iso (θ := xL_tmplB2_2 d (A ⊗ (d.dual ⊗ A))) (θ' := xL_tmplB2_2 d (A ⊗ (d.dual ⊗ A))) (xL_ladderB2_block2 d (xla_boxIns d P)))
      (IsModif.trans' (IsModif.symm_iso (θ := xL_tmplB2_1 d (A ⊗ (d.dual ⊗ A))) (θ' := xL_tmplB2_1 d (A ⊗ (d.dual ⊗ A))) (xL_ladderB2_block1 d (xla_boxIns d P)))
      (IsModif.trans' (IsModif.symm_iso (θ := xL_tmplB1_4 d (A ⊗ (d.dual ⊗ A))) (θ' := xL_tmplB1_4 d (A ⊗ (d.dual ⊗ A))) (xL_ladderB1_p4 d (xla_boxIns d P)))
      (IsModif.trans' (IsModif.symm_iso (θ := xL_tmplB1_3 d (A ⊗ (d.dual ⊗ A))) (θ' := xL_tmplB1_3 d (A ⊗ (d.dual ⊗ A))) (xL_ladderB1_p3 d (xla_boxIns d P)))
      (IsModif.trans' (IsModif.symm_iso (θ := xL_tmplB1_2 d (A ⊗ (d.dual ⊗ A))) (θ' := xL_tmplB1_2 d (A ⊗ (d.dual ⊗ A))) (xL_ladderB1_p2 d (xla_boxIns d P)))
      (IsModif.symm_iso (θ := xL_tmplB1_1 d (A ⊗ (d.dual ⊗ A))) (θ' := xL_tmplB1_1 d (A ⊗ (d.dual ⊗ A))) (xL_ladderB1_p1 d (xla_boxIns d P))))))))))))))))))))))))))

end

end TwoDualizableData

end Cattrace
