import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreCarry
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreDefs
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblySlotLadder
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyBoxLadder
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_Reorder
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegLTools
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegLFactors
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegLLift
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegLLiftEq
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegLEnd
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegLRungs
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegLTails

/-! # `XiLAssemblyCoreSegLCore`: SEG-L (`xlc_segL`), part of the split proof — the assembled ladder `xlc_segL_coreS` (the statement of `xlc_segL` with the segment in its retyped form `xlc_segL_S`), by `xlc_step` over the rungs

G2 hand (hand-off from the G3 left holder), 2026-10-30; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegLCore` (prefix `xlc_`; fully proved). A helper of the proof-only re-land
of `XiLAssemblyCoreSegL`, cut out of its proof so that the statement module at the top of the build graph stays cheap (the project's layout for
long assemblies, `dag/README.md`); the pieces: `XiLAssemblyCoreSegLFactors` (factors, carried cells) → `…Rungs1`/`…Rungs2` (the rung lemmas) →
`…Core` (`xlc_segL_coreS`); the re-land is `xlc_segL_coreS` with `xlc_segL_S` rewritten back to `xlc_segLift` by `xlc_segL_S_eq`. Items here: coreS. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

set_option maxHeartbeats 4000000 in
/-- **SEG-L, assembled**: the ladder of the fourteen rungs, with the segment in its retyped form `xlc_segL_S` (the re-land of `xlc_segL` rewrites it back by `xlc_segL_S_eq`). -/
theorem xlc_segL_coreS (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xlc_carryT d M N P (xL_A1W0 d) ≪≫ xlc_segL_S d M N P =
      xlc_whiskT d M N P (xla_slotA d) ≪≫ xlc_carryT d M N P (xL_B1W0 d) := by
  rw [xlc_carryT_eq_factors, xlc_carryT_eq_factors]
  exact xlc_step (xlc_segL_rung1 d M N P) (xlc_segL_tail1 d M N P)

end

end TwoDualizableData

end Cattrace
