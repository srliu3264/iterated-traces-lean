import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreCarry
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreDefs
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblySlotLadder
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyBoxLadder
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_Reorder
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegLTools
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegLFactors
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegLLift
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegLLiftEq

/-! # `XiLAssemblyCoreSegLEnd`: SEG-L (`xlc_segL`), part of the split proof — the frame around a cell on the lifted block, the carried cell of stage 14, `xlc_segLift` retyped, and the end identification

G2 hand (hand-off from the G3 left holder), 2026-10-30; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegLEnd` (prefix `xlc_`; fully proved). A helper of the proof-only re-land
of `XiLAssemblyCoreSegL`, cut out of its proof so that the statement module at the top of the build graph stays cheap (the project's layout for
long assemblies, `dag/README.md`); the pieces: `XiLAssemblyCoreSegLFactors` (factors, carried cells) → `…Rungs1`/`…Rungs2` (the rung lemmas) →
`…Core` (`xlc_segL_coreS`); the re-land is `xlc_segL_coreS` with `xlc_segL_S` rewritten back to `xlc_segLift` by `xlc_segL_S_eq`. Items here: frame8, X14f, S, Seq, f8ret, end5. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

set_option maxHeartbeats 4000000 in
/-- γ₁'s frame around a cell on the lifted block (`xra_frameIso'`), typed by the last factor's endpoints. -/
def xlc_segL_frame8 (d : TwoDualizableData A) (M N P : A ⟶ A) (η : xlc_lift d (xL_A1W0 d) ≅ xlc_lift d (xL_B1W0 d)) :
    xlc_isoTgt (xlc_segL_F14 d M N P (xL_A1W0 d)) ≅ xlc_isoTgt (xlc_segL_F14 d M N P (xL_B1W0 d)) :=
  xra_frameIso' d M N P η

/-- Stage 14: the lifted cell in γ₁'s frame. -/
def xlc_segL_X14 (d : TwoDualizableData A) (M N P : A ⟶ A) := xlc_segL_frame8 d M N P (xlc_segL_lamE d)

set_option maxHeartbeats 4000000 in
/-- `xlc_segLift` typed by the last factor's endpoints (so that the ladder's tails compose with the factors without re-checking the fill/subst identification). -/
def xlc_segL_S (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xlc_isoTgt (xlc_segL_F14 d M N P (xL_A1W0 d)) ≅ xlc_isoTgt (xlc_segL_F14 d M N P (xL_B1W0 d)) :=
  xlc_segLift d M N P

set_option maxHeartbeats 4000000 in
theorem xlc_segL_S_eq (d : TwoDualizableData A) (M N P : A ⟶ A) : xlc_segL_S d M N P = xlc_segLift d M N P := rfl

set_option maxHeartbeats 4000000 in
/-- `xlc_segLift` is the frame around the retyped inverse of `xL_reorder`'s right side (by definition). -/
theorem xlc_segL_frame8_retyped (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xlc_segL_frame8 d M N P (xlc_segL_retyped d) = xlc_segL_S d M N P := rfl

set_option maxHeartbeats 4000000 in
/-- The end: the carried cell in γ₁'s frame is `xlc_segLift` (`xL_reorder`). -/
theorem xlc_segL_end (d : TwoDualizableData A) (M N P : A ⟶ A) : xlc_segL_X14 d M N P = xlc_segL_S d M N P :=
  (congrArg (xlc_segL_frame8 d M N P) (xlc_segL_lamE_eq d)).trans (xlc_segL_frame8_retyped d M N P)

end

end TwoDualizableData

end Cattrace
