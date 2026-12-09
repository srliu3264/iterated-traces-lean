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

/-! # `XiLAssemblyCoreSegLTails`: SEG-L (`xlc_segL`), part of the split proof — rung lemmas `xlc_segL_rung_k : X_{k-1} ≪≫ F_k (xL_B1W0 d) = F_k (xL_A1W0 d) ≪≫ X_k` — the naturality squares (shapes Q/P of `XiLAssemblyCoreSegLTools`) and the passages (`xlc_through` with the through-squares from the landed ladders)

G2 hand (hand-off from the G3 left holder), 2026-10-30; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegLTails` (prefix `xlc_`; fully proved). A helper of the proof-only re-land
of `XiLAssemblyCoreSegL`, cut out of its proof so that the statement module at the top of the build graph stays cheap (the project's layout for
long assemblies, `dag/README.md`); the pieces: `XiLAssemblyCoreSegLFactors` (factors, carried cells) → `…Rungs1`/`…Rungs2` (the rung lemmas) →
`…Core` (`xlc_segL_coreS`); the re-land is `xlc_segL_coreS` with `xlc_segL_S` rewritten back to `xlc_segLift` by `xlc_segL_S_eq`. Items here: tail13, tail12, tail11, tail10, tail9, tail8, tail7, tail6, tail5, tail4, tail3, tail2, tail1. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

set_option maxHeartbeats 4000000 in
/-- The ladder from stage 13 to the end. -/
theorem xlc_segL_tail13 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (xlc_segL_F14 d M N P (xL_A1W0 d)) ≪≫ xlc_segL_S d M N P = xlc_segL_X13 d M N P ≪≫ (xlc_segL_F14 d M N P (xL_B1W0 d)) :=
  xlc_last (xlc_segL_rung14 d M N P) (xlc_segL_end d M N P)

set_option maxHeartbeats 4000000 in
/-- The ladder from stage 12 to the end. -/
theorem xlc_segL_tail12 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (xlc_segL_F13 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F14 d M N P (xL_A1W0 d)) ≪≫ xlc_segL_S d M N P = xlc_segL_X12 d M N P ≪≫ (xlc_segL_F13 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F14 d M N P (xL_B1W0 d)) :=
  xlc_step (xlc_segL_rung13 d M N P) (xlc_segL_tail13 d M N P)

set_option maxHeartbeats 4000000 in
/-- The ladder from stage 11 to the end. -/
theorem xlc_segL_tail11 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (xlc_segL_F12 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F13 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F14 d M N P (xL_A1W0 d)) ≪≫ xlc_segL_S d M N P = xlc_segL_X11 d M N P ≪≫ (xlc_segL_F12 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F13 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F14 d M N P (xL_B1W0 d)) :=
  xlc_step (xlc_segL_rung12 d M N P) (xlc_segL_tail12 d M N P)

set_option maxHeartbeats 4000000 in
/-- The ladder from stage 10 to the end. -/
theorem xlc_segL_tail10 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (xlc_segL_F11 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F12 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F13 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F14 d M N P (xL_A1W0 d)) ≪≫ xlc_segL_S d M N P = xlc_segL_X10 d M N P ≪≫ (xlc_segL_F11 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F12 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F13 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F14 d M N P (xL_B1W0 d)) :=
  xlc_step (xlc_segL_rung11 d M N P) (xlc_segL_tail11 d M N P)

set_option maxHeartbeats 4000000 in
/-- The ladder from stage 9 to the end. -/
theorem xlc_segL_tail9 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (xlc_segL_F10 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F11 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F12 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F13 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F14 d M N P (xL_A1W0 d)) ≪≫ xlc_segL_S d M N P = xlc_segL_X9 d M N P ≪≫ (xlc_segL_F10 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F11 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F12 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F13 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F14 d M N P (xL_B1W0 d)) :=
  xlc_step (xlc_segL_rung10 d M N P) (xlc_segL_tail10 d M N P)

set_option maxHeartbeats 4000000 in
/-- The ladder from stage 8 to the end. -/
theorem xlc_segL_tail8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (xlc_segL_F9 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F10 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F11 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F12 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F13 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F14 d M N P (xL_A1W0 d)) ≪≫ xlc_segL_S d M N P = xlc_segL_X8 d M N P ≪≫ (xlc_segL_F9 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F10 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F11 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F12 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F13 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F14 d M N P (xL_B1W0 d)) :=
  xlc_step (xlc_segL_rung9 d M N P) (xlc_segL_tail9 d M N P)

set_option maxHeartbeats 4000000 in
/-- The ladder from stage 7 to the end. -/
theorem xlc_segL_tail7 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (xlc_segL_F8 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F9 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F10 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F11 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F12 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F13 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F14 d M N P (xL_A1W0 d)) ≪≫ xlc_segL_S d M N P = xlc_segL_X7 d M N P ≪≫ (xlc_segL_F8 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F9 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F10 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F11 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F12 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F13 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F14 d M N P (xL_B1W0 d)) :=
  xlc_step (xlc_segL_rung8 d M N P) (xlc_segL_tail8 d M N P)

set_option maxHeartbeats 4000000 in
/-- The ladder from stage 6 to the end. -/
theorem xlc_segL_tail6 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (xlc_segL_F7 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F8 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F9 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F10 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F11 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F12 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F13 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F14 d M N P (xL_A1W0 d)) ≪≫ xlc_segL_S d M N P = xlc_segL_X6 d M N P ≪≫ (xlc_segL_F7 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F8 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F9 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F10 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F11 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F12 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F13 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F14 d M N P (xL_B1W0 d)) :=
  xlc_step (xlc_segL_rung7 d M N P) (xlc_segL_tail7 d M N P)

set_option maxHeartbeats 4000000 in
/-- The ladder from stage 5 to the end. -/
theorem xlc_segL_tail5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (xlc_segL_F6 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F7 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F8 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F9 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F10 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F11 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F12 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F13 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F14 d M N P (xL_A1W0 d)) ≪≫ xlc_segL_S d M N P = xlc_segL_X5 d M N P ≪≫ (xlc_segL_F6 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F7 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F8 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F9 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F10 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F11 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F12 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F13 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F14 d M N P (xL_B1W0 d)) :=
  xlc_step (xlc_segL_rung6 d M N P) (xlc_segL_tail6 d M N P)

set_option maxHeartbeats 4000000 in
/-- The ladder from stage 4 to the end. -/
theorem xlc_segL_tail4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (xlc_segL_F5 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F6 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F7 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F8 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F9 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F10 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F11 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F12 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F13 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F14 d M N P (xL_A1W0 d)) ≪≫ xlc_segL_S d M N P = xlc_segL_X4 d M N P ≪≫ (xlc_segL_F5 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F6 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F7 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F8 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F9 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F10 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F11 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F12 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F13 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F14 d M N P (xL_B1W0 d)) :=
  xlc_step (xlc_segL_rung5 d M N P) (xlc_segL_tail5 d M N P)

set_option maxHeartbeats 4000000 in
/-- The ladder from stage 3 to the end. -/
theorem xlc_segL_tail3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (xlc_segL_F4 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F5 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F6 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F7 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F8 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F9 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F10 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F11 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F12 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F13 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F14 d M N P (xL_A1W0 d)) ≪≫ xlc_segL_S d M N P = xlc_segL_X3 d M N P ≪≫ (xlc_segL_F4 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F5 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F6 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F7 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F8 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F9 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F10 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F11 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F12 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F13 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F14 d M N P (xL_B1W0 d)) :=
  xlc_step (xlc_segL_rung4 d M N P) (xlc_segL_tail4 d M N P)

set_option maxHeartbeats 4000000 in
/-- The ladder from stage 2 to the end. -/
theorem xlc_segL_tail2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (xlc_segL_F3 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F4 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F5 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F6 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F7 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F8 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F9 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F10 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F11 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F12 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F13 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F14 d M N P (xL_A1W0 d)) ≪≫ xlc_segL_S d M N P = xlc_segL_X2 d M N P ≪≫ (xlc_segL_F3 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F4 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F5 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F6 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F7 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F8 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F9 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F10 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F11 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F12 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F13 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F14 d M N P (xL_B1W0 d)) :=
  xlc_step (xlc_segL_rung3 d M N P) (xlc_segL_tail3 d M N P)

set_option maxHeartbeats 4000000 in
/-- The ladder from stage 1 to the end. -/
theorem xlc_segL_tail1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (xlc_segL_F2 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F3 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F4 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F5 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F6 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F7 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F8 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F9 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F10 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F11 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F12 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F13 d M N P (xL_A1W0 d) ≪≫ xlc_segL_F14 d M N P (xL_A1W0 d)) ≪≫ xlc_segL_S d M N P = xlc_segL_X1 d M N P ≪≫ (xlc_segL_F2 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F3 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F4 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F5 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F6 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F7 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F8 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F9 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F10 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F11 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F12 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F13 d M N P (xL_B1W0 d) ≪≫ xlc_segL_F14 d M N P (xL_B1W0 d)) :=
  xlc_step (xlc_segL_rung2 d M N P) (xlc_segL_tail2 d M N P)

end

end TwoDualizableData

end Cattrace
