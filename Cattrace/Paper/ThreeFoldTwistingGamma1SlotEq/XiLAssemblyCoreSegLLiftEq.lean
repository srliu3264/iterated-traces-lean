import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreCarry
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreDefs
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblySlotLadder
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyBoxLadder
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_Reorder
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegLTools
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegLFactors
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegLLift

/-! # `XiLAssemblyCoreSegLLiftEq`: SEG-L (`xlc_segL`), part of the split proof — the lifted cell at the lifted block's type and `xL_reorder` read for it

G2 hand (hand-off from the G3 left holder), 2026-10-30; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegLLiftEq` (prefix `xlc_`; fully proved). A helper of the proof-only re-land
of `XiLAssemblyCoreSegL`, cut out of its proof so that the statement module at the top of the build graph stays cheap (the project's layout for
long assemblies, `dag/README.md`); the pieces: `XiLAssemblyCoreSegLFactors` (factors, carried cells) → `…Rungs1`/`…Rungs2` (the rung lemmas) →
`…Core` (`xlc_segL_coreS`); the re-land is `xlc_segL_coreS` with `xlc_segL_S` rewritten back to `xlc_segLift` by `xlc_segL_S_eq`. Items here: lamE_eq. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

set_option maxHeartbeats 4000000 in
/-- `xL_reorder`, read for the lifted cell: `xL_rIn ◁ xL_slotLift ▷ xL_rOut` is the inverse of its right side. -/
theorem xlc_segL_lamE_eq (d : TwoDualizableData A) : xlc_segL_lamE d = xlc_segL_retyped d :=
  (xlc_symm_whisk _ _ _).symm.trans (congrArg Iso.symm (xL_reorder d))

end

end TwoDualizableData

end Cattrace
