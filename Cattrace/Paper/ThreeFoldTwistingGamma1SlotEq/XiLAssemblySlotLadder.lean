import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblySlotXi
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_LadderB1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_LadderB2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_LadderB3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_LadderB4
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_LadderA1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_LadderA2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_LadderA3

/-! # `XiLAssemblySlotLadder`: the source ladder of the slot's `Ξ^Z` (glue of the seven landed ladders)

FROZEN statement file (G3 left holder of `gamma1Slot_xi`, 2026-10-27 04:46Z; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblySlotLadder`); one `sorry` (`xla_slotLadder`).
Profile: glue — `IsModif.vpaste` (BrickSlideHex) of `xL_ladderA1`, `xL_ladderA2`, `xL_ladderA3` and of `(xL_ladderB4 …)`, `(xL_ladderB3 …)`,
`(xL_ladderB2 …)`, `(xL_ladderB1 …)` inverted (`IsModif.symm`, Hex25Unit) along `xL_slotLift d` / `xla_slotA d` (the same compositions
`A1 ≪≫ A2 ≪≫ A3 ≪≫ B4⁻¹ ≪≫ B3⁻¹ ≪≫ B2⁻¹ ≪≫ B1⁻¹` at `Zb` and at `A`; the source 1-cells `xL_srcInsA1 … xL_srcInsB4` are all `xL_srcIns d`;
`Word.transport` of the composite word is the pasting of the pieces' transports, `squarePaste`). Part of the F7 skeleton `XiLAssembly`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- **The source ladder of the slot's `Ξ^Z`** (glue of the seven landed ladders `xL_ladderA1 … xL_ladderB4` by `IsModif.vpaste`, the B parts
inverted by `IsModif.symm`): carrying `E*_8`'s source `xL_srcIns d : A ⟶ Zb` through `Π_J^Z` and then applying the slot's rules at `Zb` is applying
them at `A` and carrying the source through `Π'^Z`. -/
theorem xla_slotLadder (d : TwoDualizableData A) :
    IsModif (Word.transport (xL_srcIns d) (xL_A1W0 d)) (Word.transport (xL_srcIns d) (xL_B1W0 d))
      (xL_slotLift d).hom (xla_slotA d).hom := by
  unfold xL_slotLift xla_slotA
  simp only [Iso.trans_hom, Iso.symm_hom]
  exact IsModif.trans' (xL_ladderA1 d) (IsModif.trans' (xL_ladderA2 d) (IsModif.trans' (xL_ladderA3 d)
    (IsModif.trans' (IsModif.symm_iso (θ := xL_tmplB4 d (A ⊗ (d.dual ⊗ A))) (θ' := xL_tmplB4 d A) (xL_ladderB4 d))
    (IsModif.trans' (IsModif.symm_iso (θ := xL_tmplB3 d (A ⊗ (d.dual ⊗ A))) (θ' := xL_tmplB3 d A) (xL_ladderB3 d))
    (IsModif.trans' (IsModif.symm_iso (θ := xL_tmplB2 d (A ⊗ (d.dual ⊗ A))) (θ' := xL_tmplB2 d A) (xL_ladderB2 d))
    (IsModif.symm_iso (θ := xL_tmplB1 d (A ⊗ (d.dual ⊗ A))) (θ' := xL_tmplB1 d A) (xL_ladderB1 d)))))))

end

end TwoDualizableData

end Cattrace
