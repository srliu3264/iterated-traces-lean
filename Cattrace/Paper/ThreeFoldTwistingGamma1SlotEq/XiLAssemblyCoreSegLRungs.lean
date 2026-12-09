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

/-! # `XiLAssemblyCoreSegLRungs`: SEG-L (`xlc_segL`), part of the split proof — rung lemmas `xlc_segL_rung_k : X_{k-1} ≪≫ F_k (xL_B1W0 d) = F_k (xL_A1W0 d) ≪≫ X_k` — the naturality squares (shapes Q/P of `XiLAssemblyCoreSegLTools`) and the passages (`xlc_through` with the through-squares from the landed ladders)

G2 hand (hand-off from the G3 left holder), 2026-10-30; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegLRungs` (prefix `xlc_`; fully proved). A helper of the proof-only re-land
of `XiLAssemblyCoreSegL`, cut out of its proof so that the statement module at the top of the build graph stays cheap (the project's layout for
long assemblies, `dag/README.md`); the pieces: `XiLAssemblyCoreSegLFactors` (factors, carried cells) → `…Rungs1`/`…Rungs2` (the rung lemmas) →
`…Core` (`xlc_segL_coreS`); the re-land is `xlc_segL_coreS` with `xlc_segL_S` rewritten back to `xlc_segLift` by `xlc_segL_S_eq`. Items here: rung1, rung2, rung3, rung4, rung5, rung6, rung7, rung8, rung9, rung10, rung11, rung12, rung13, rung14. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

set_option maxHeartbeats 4000000 in
/-- Rung 1: shape Q. -/
theorem xlc_segL_rung1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xlc_segL_X0 d M N P ≪≫ xlc_segL_F1 d M N P (xL_B1W0 d) = xlc_segL_F1 d M N P (xL_A1W0 d) ≪≫ xlc_segL_X1 d M N P :=
  xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xla_evSq _ _))))))

set_option maxHeartbeats 4000000 in
/-- Rung 2: shape Q. -/
theorem xlc_segL_rung2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xlc_segL_X1 d M N P ≪≫ xlc_segL_F2 d M N P (xL_B1W0 d) = xlc_segL_F2 d M N P (xL_A1W0 d) ≪≫ xlc_segL_X2 d M N P :=
  xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xla_evSq _ _))))))

set_option maxHeartbeats 4000000 in
/-- Rung 3: shape Q. -/
theorem xlc_segL_rung3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xlc_segL_X2 d M N P ≪≫ xlc_segL_F3 d M N P (xL_B1W0 d) = xlc_segL_F3 d M N P (xL_A1W0 d) ≪≫ xlc_segL_X3 d M N P :=
  xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xla_evSq _ _))))))

set_option maxHeartbeats 4000000 in
/-- Rung 4: shape T (the source passage, `xla_slotLadder`). -/
theorem xlc_segL_rung4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xlc_segL_X3 d M N P ≪≫ xlc_segL_F4 d M N P (xL_B1W0 d) = xlc_segL_F4 d M N P (xL_A1W0 d) ≪≫ xlc_segL_X4 d M N P :=
  xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_through (by unfold xlc_srcThrough; exact xlc_srcThroughSq _ _ (xla_slotLadder d))))))))

set_option maxHeartbeats 4000000 in
/-- Rung 5: shape P. -/
theorem xlc_segL_rung5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xlc_segL_X4 d M N P ≪≫ xlc_segL_F5 d M N P (xL_B1W0 d) = xlc_segL_F5 d M N P (xL_A1W0 d) ≪≫ xlc_segL_X5 d M N P :=
  xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ ((xlc_passBefore _ _).symm)))))

set_option maxHeartbeats 4000000 in
/-- Rung 6: shape P. -/
theorem xlc_segL_rung6 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xlc_segL_X5 d M N P ≪≫ xlc_segL_F6 d M N P (xL_B1W0 d) = xlc_segL_F6 d M N P (xL_A1W0 d) ≪≫ xlc_segL_X6 d M N P :=
  xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ ((xlc_passBefore _ _).symm))))

set_option maxHeartbeats 4000000 in
/-- Rung 7: shape P. -/
theorem xlc_segL_rung7 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xlc_segL_X6 d M N P ≪≫ xlc_segL_F7 d M N P (xL_B1W0 d) = xlc_segL_F7 d M N P (xL_A1W0 d) ≪≫ xlc_segL_X7 d M N P :=
  xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ ((xlc_passBefore _ _).symm)))

set_option maxHeartbeats 4000000 in
/-- Rung 8: shape P. -/
theorem xlc_segL_rung8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xlc_segL_X7 d M N P ≪≫ xlc_segL_F8 d M N P (xL_B1W0 d) = xlc_segL_F8 d M N P (xL_A1W0 d) ≪≫ xlc_segL_X8 d M N P :=
  xlc_wl_sq _ (xlc_wl_sq _ ((xlc_passBefore _ _).symm))

set_option maxHeartbeats 4000000 in
/-- Rung 9: shape P. -/
theorem xlc_segL_rung9 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xlc_segL_X8 d M N P ≪≫ xlc_segL_F9 d M N P (xL_B1W0 d) = xlc_segL_F9 d M N P (xL_A1W0 d) ≪≫ xlc_segL_X9 d M N P :=
  xlc_wl_sq _ ((xlc_passBefore _ _).symm)

set_option maxHeartbeats 4000000 in
/-- Rung 10: shape Q. -/
theorem xlc_segL_rung10 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xlc_segL_X9 d M N P ≪≫ xlc_segL_F10 d M N P (xL_B1W0 d) = xlc_segL_F10 d M N P (xL_A1W0 d) ≪≫ xlc_segL_X10 d M N P :=
  xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xla_evSq _ _)))))))

set_option maxHeartbeats 4000000 in
/-- Rung 11: shape Q. -/
theorem xlc_segL_rung11 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xlc_segL_X10 d M N P ≪≫ xlc_segL_F11 d M N P (xL_B1W0 d) = xlc_segL_F11 d M N P (xL_A1W0 d) ≪≫ xlc_segL_X11 d M N P :=
  xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xla_evSq _ _)))))))

set_option maxHeartbeats 4000000 in
/-- Rung 12: shape Q. -/
theorem xlc_segL_rung12 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xlc_segL_X11 d M N P ≪≫ xlc_segL_F12 d M N P (xL_B1W0 d) = xlc_segL_F12 d M N P (xL_A1W0 d) ≪≫ xlc_segL_X12 d M N P :=
  xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xla_evSq _ _)))))))

set_option maxHeartbeats 4000000 in
/-- Rung 13: shape Q. -/
theorem xlc_segL_rung13 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xlc_segL_X12 d M N P ≪≫ xlc_segL_F13 d M N P (xL_B1W0 d) = xlc_segL_F13 d M N P (xL_A1W0 d) ≪≫ xlc_segL_X13 d M N P :=
  xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xla_evSq _ _)))))))

set_option maxHeartbeats 4000000 in
/-- Rung 14: shape T (the box passage, `xla_boxLadder`). -/
theorem xlc_segL_rung14 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xlc_segL_X13 d M N P ≪≫ xlc_segL_F14 d M N P (xL_B1W0 d) = xlc_segL_F14 d M N P (xL_A1W0 d) ≪≫ xlc_segL_X14 d M N P :=
  xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_through (by unfold xlc_boxThrough; exact xlc_boxOuterSq _ (xlc_boxInnerSq _ (xla_boxLadder d P))))))))))

end

end TwoDualizableData

end Cattrace
