import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreCarry
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreDefs
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblySlotLadder
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyBoxLadder
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_Reorder
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegLTools
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegLFactors

/-! # `XiLAssemblyCoreSegLLift`: SEG-L (`xlc_segL`), part of the split proof — the lifted cell at the lifted block's type and `xL_reorder` read for it

G2 hand (hand-off from the G3 left holder), 2026-10-30; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegLLift` (prefix `xlc_`; fully proved). A helper of the proof-only re-land
of `XiLAssemblyCoreSegL`, cut out of its proof so that the statement module at the top of the build graph stays cheap (the project's layout for
long assemblies, `dag/README.md`); the pieces: `XiLAssemblyCoreSegLFactors` (factors, carried cells) → `…Rungs1`/`…Rungs2` (the rung lemmas) →
`…Core` (`xlc_segL_coreS`); the re-land is `xlc_segL_coreS` with `xlc_segL_S` rewritten back to `xlc_segLift` by `xlc_segL_S_eq`. Items here: lamE, retyped. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

set_option maxHeartbeats 4000000 in
/-- The lifted cell `xL_rIn ◁ xL_slotLift ▷ xL_rOut` at the lifted block's type. -/
def xlc_segL_lamE (d : TwoDualizableData A) : xlc_lift d (xL_A1W0 d) ≅ xlc_lift d (xL_B1W0 d) :=
  whiskerLeftIso (xL_rIn (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).eval (whiskerRightIso (xL_slotLift d) (xL_rOut (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).eval)

set_option maxHeartbeats 4000000 in
/-- The inverse of `xL_reorder`'s right side, retyped to the lifted block's type (the one place where the two spellings of the lifted block, `xlc_lift d w` and `(xlc_WA d).eval`, meet; `rfl` after `Word.eval`). -/
def xlc_segL_retyped (d : TwoDualizableData A) : xlc_lift d (xL_A1W0 d) ≅ xlc_lift d (xL_B1W0 d) :=
  xra_retype d (w₁ := xlc_WA d) (w₂ := xlc_WB d) ((rebr (xlc_WB d) (xL_rW0 (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (xL_reorder_brB d) : _ ≅ _) ≪≫ xL_reorderIC (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A) ≪≫ xL_coresSlot (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A) ≪≫ (rebr (xcLE3_Wend (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (xlc_WA d) (xL_reorder_brA d) : _ ≅ _)).symm

end

end TwoDualizableData

end Cattrace
