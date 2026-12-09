import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenZ
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_AZ
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_B
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_C
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_D1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_D2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_E1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_E2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_E3

/-! # `XiLAssemblyCoresZ`: the ten chain is the cores' slot side and the frame conversion (glue of `XiCoreL_TenZ` and the eight cores)

PROOF-ONLY RE-LAND (G3 left holder, 2026-10-30): statement byte-identical; proof = the eight core theorems under `xL_coresSlot`/`xL_coresTen`, then `xL_tenZ` and `Iso` algebra.
FROZEN statement file (G3 left holder of `gamma1Slot_xi`, 2026-10-27 04:46Z; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoresZ`); one `sorry` (`xla_coresZ`).
Profile: glue — `xL_tenZ : xcLS1_cell ≪≫ xL_tenPi = xL_coresTen` (XiCoreL_TenZ) and `xL_coresTen = xL_coresSlot` (the eight core theorems
`xcLAZ_core`, `xcLB_core`, `xcLC_core`, `xcLD1_core`, `xcLD2_core`, `xcLE1_core`, `xcLE2_core`, `xcLE3_core` under `xL_coresSlot`/`xL_coresTen`'s
definitions, by congruence), then `Iso` algebra (`Iso.trans_symm`, `Iso.symm_self_id_assoc`). Imports only `XiCoreL_TenZ` (statement modules
of the cores that are not yet landed are added by the prover). Part of the F7 assembly skeleton `XiLAssembly` (CORES_L.md §3.4.F7). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- **The cores' slot side is their ten side** (the eight core theorems under the two composites, by congruence). -/
theorem xla_coresZ_slot_eq_ten (d : TwoDualizableData A) :
    xL_coresSlot (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A) = xL_coresTen (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A) := by
  unfold xL_coresSlot xL_coresTen
  rw [xcLAZ_core, xcLB_core, xcLC_core, xcLD1_core, xcLD2_core, xcLE1_core, xcLE2_core, xcLE3_core]

/-- **The ten chain is the cores' slot side and the frame conversion** (glue of `xL_tenZ` and the eight cores `xcLAZ_core … xcLE3_core`):
`(xL_tenPi atoms)⁻¹ = (xL_coresSlot atoms)⁻¹ ≪≫ xcLS1_cell atoms`. -/
theorem xla_coresZ (d : TwoDualizableData A) :
    (xL_tenPi (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).symm = (xL_coresSlot (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).symm ≪≫ xcLS1_cell (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A) := by
  rw [xla_coresZ_slot_eq_ten, ← xL_tenZ, Iso.trans_symm, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]

end

end TwoDualizableData

end Cattrace
