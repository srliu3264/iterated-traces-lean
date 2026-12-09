import Cattrace.Bicategory.Monoidal.NecklaceCasts.Core1
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Core2
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.EvalIsCast
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.TransportCast
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BetaA
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BetaB
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeAPentSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeASlotSteps1
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeASlotSteps2
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeASlotSteps3
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeASlotSteps4
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeASlotSteps5
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeBPentSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeBSlotSteps1
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeBSlotSteps2
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeBSlotSteps3
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeBSlotSteps4
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeBSlotSteps5
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeBSlotSteps6
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeBSlotSteps7
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts1
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts10
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts11
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts2
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts3
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts4
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts5
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts6
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts7
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts8
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts9
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts1
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts10
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts11
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts12
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts13
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts14
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts15
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts16
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts17
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts18
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts19
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts2
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts20
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts21
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts22
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts23
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts24
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts3
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts4
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts5
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts6
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts7
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts8
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts9
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainTop
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafNest
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafRungCasts1
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafRungCasts2
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafRungCasts3
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafRungCasts4
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafRungCasts5
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafRungCasts6

/-!
# The left xi ladder: the rung identities

Between two Σ passes separated by cast steps, the A and B cast segments (as one iso each) and the rung casts before and
after them form a square of casts between the same 1-cells: `IsCastIso.ext`, the certificates of the steps (XiLeafCasts), of the rung casts (through the
nest rows and the chain certificates: XiLeafChainTop) closing both sides. Also the junction square of β_A, β_B. SCOPE_XI_L_DIRECT.md §7.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory Cattrace.EndMonoidal CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

set_option linter.unusedVariables false

noncomputable section

/-- The A-side cast segment before Σ S2: steps 2–2 of `rcLbrAslot`. -/
def rcL_xiSegAS_2 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcLbrAslotWord1 d M N P ≅ rcLbrAslotWord2 d M N P :=
  rcLbrAslotStep2 d M N P

/-- The B-side cast segment before Σ S2: steps 2–2 of `rcLbrBslot`. -/
def rcL_xiSegBS_2 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcLbrBslotWord1 d M N P ≅ rcLbrBslotWord2 d M N P :=
  rcLbrBslotStep2 d M N P

/-- Rung identity S2: the two cast segments and the rung casts around them agree (`IsCastIso.ext`). -/
theorem rcL_xiIdS_2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    rcL_xiSegAS_2 d M N P ≪≫ rcL_xiRungSb_2 d M N P = rcL_xiRungS_1 d M N P ≪≫ rcL_xiSegBS_2 d M N P := by
  apply IsCastIso.ext
  · unfold rcL_xiSegAS_2; kit_closure
  · unfold rcL_xiSegBS_2; kit_closure

/-- The A-side cast segment before Σ S5: steps 6–9 of `rcLbrAslot`. -/
def rcL_xiSegAS_5 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcLbrAslotWord5 d M N P ≅ rcLbrAslotWord9 d M N P :=
  rcLbrAslotStep6 d M N P ≪≫ rcLbrAslotStep7 d M N P ≪≫ rcLbrAslotStep8 d M N P ≪≫ rcLbrAslotStep9 d M N P

/-- The B-side cast segment before Σ S5: steps 6–15 of `rcLbrBslot`. -/
def rcL_xiSegBS_5 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcLbrBslotWord5 d M N P ≅ rcLbrBslotWord15 d M N P :=
  rcLbrBslotStep6 d M N P ≪≫ rcLbrBslotStep7 d M N P ≪≫ rcLbrBslotStep8 d M N P ≪≫ rcLbrBslotStep9 d M N P ≪≫ rcLbrBslotStep10 d M N P ≪≫ rcLbrBslotStep11 d M N P ≪≫ rcLbrBslotStep12 d M N P ≪≫ rcLbrBslotStep13 d M N P ≪≫ rcLbrBslotStep14 d M N P ≪≫ rcLbrBslotStep15 d M N P

/-- Rung identity S5: the two cast segments and the rung casts around them agree (`IsCastIso.ext`). -/
theorem rcL_xiIdS_5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    rcL_xiSegAS_5 d M N P ≪≫ rcL_xiRungSb_5 d M N P = rcL_xiRungS_4 d M N P ≪≫ rcL_xiSegBS_5 d M N P := by
  apply IsCastIso.ext
  · unfold rcL_xiSegAS_5; kit_closure
  · unfold rcL_xiSegBS_5; kit_closure

/-- The A-side cast segment before Σ S9: steps 14–25 of `rcLbrAslot`. -/
def rcL_xiSegAS_9 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcLbrAslotWord13 d M N P ≅ rcLbrAslotWord25 d M N P :=
  rcLbrAslotStep14 d M N P ≪≫ rcLbrAslotStep15 d M N P ≪≫ rcLbrAslotStep16 d M N P ≪≫ rcLbrAslotStep17 d M N P ≪≫ rcLbrAslotStep18 d M N P ≪≫ rcLbrAslotStep19 d M N P ≪≫ rcLbrAslotStep20 d M N P ≪≫ rcLbrAslotStep21 d M N P ≪≫ rcLbrAslotStep22 d M N P ≪≫ rcLbrAslotStep23 d M N P ≪≫ rcLbrAslotStep24 d M N P ≪≫ rcLbrAslotStep25 d M N P

/-- The B-side cast segment before Σ S9: steps 20–31 of `rcLbrBslot`. -/
def rcL_xiSegBS_9 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcLbrBslotWord19 d M N P ≅ rcLbrBslotWord31 d M N P :=
  rcLbrBslotStep20 d M N P ≪≫ rcLbrBslotStep21 d M N P ≪≫ rcLbrBslotStep22 d M N P ≪≫ rcLbrBslotStep23 d M N P ≪≫ rcLbrBslotStep24 d M N P ≪≫ rcLbrBslotStep25 d M N P ≪≫ rcLbrBslotStep26 d M N P ≪≫ rcLbrBslotStep27 d M N P ≪≫ rcLbrBslotStep28 d M N P ≪≫ rcLbrBslotStep29 d M N P ≪≫ rcLbrBslotStep30 d M N P ≪≫ rcLbrBslotStep31 d M N P

/-- Rung identity S9: the two cast segments and the rung casts around them agree (`IsCastIso.ext`). -/
theorem rcL_xiIdS_9 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    rcL_xiSegAS_9 d M N P ≪≫ rcL_xiRungSb_9 d M N P = rcL_xiRungS_8 d M N P ≪≫ rcL_xiSegBS_9 d M N P := by
  apply IsCastIso.ext
  · unfold rcL_xiSegAS_9; kit_closure
  · unfold rcL_xiSegBS_9; kit_closure

/-- The A-side cast segment before Σ S10: steps 27–27 of `rcLbrAslot`. -/
def rcL_xiSegAS_10 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcLbrAslotWord26 d M N P ≅ rcLbrAslotWord27 d M N P :=
  rcLbrAslotStep27 d M N P

/-- The B-side cast segment before Σ S10: steps 33–33 of `rcLbrBslot`. -/
def rcL_xiSegBS_10 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcLbrBslotWord32 d M N P ≅ rcLbrBslotWord33 d M N P :=
  rcLbrBslotStep33 d M N P

/-- Rung identity S10: the two cast segments and the rung casts around them agree (`IsCastIso.ext`). -/
theorem rcL_xiIdS_10 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    rcL_xiSegAS_10 d M N P ≪≫ rcL_xiRungSb_10 d M N P = rcL_xiRungS_9 d M N P ≪≫ rcL_xiSegBS_10 d M N P := by
  apply IsCastIso.ext
  · unfold rcL_xiSegAS_10; kit_closure
  · unfold rcL_xiSegBS_10; kit_closure

/-- The A-side cast segment before Σ S13: steps 31–50 of `rcLbrAslot`. -/
def rcL_xiSegAS_13 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcLbrAslotWord30 d M N P ≅ rcLbrAslotWord50 d M N P :=
  rcLbrAslotStep31 d M N P ≪≫ rcLbrAslotStep32 d M N P ≪≫ rcLbrAslotStep33 d M N P ≪≫ rcLbrAslotStep34 d M N P ≪≫ rcLbrAslotStep35 d M N P ≪≫ rcLbrAslotStep36 d M N P ≪≫ rcLbrAslotStep37 d M N P ≪≫ rcLbrAslotStep38 d M N P ≪≫ rcLbrAslotStep39 d M N P ≪≫ rcLbrAslotStep40 d M N P ≪≫ rcLbrAslotStep41 d M N P ≪≫ rcLbrAslotStep42 d M N P ≪≫ rcLbrAslotStep43 d M N P ≪≫ rcLbrAslotStep44 d M N P ≪≫ rcLbrAslotStep45 d M N P ≪≫ rcLbrAslotStep46 d M N P ≪≫ rcLbrAslotStep47 d M N P ≪≫ rcLbrAslotStep48 d M N P ≪≫ rcLbrAslotStep49 d M N P ≪≫ rcLbrAslotStep50 d M N P

/-- The B-side cast segment before Σ S13: steps 37–62 of `rcLbrBslot`. -/
def rcL_xiSegBS_13 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcLbrBslotWord36 d M N P ≅ rcLbrBslotWord62 d M N P :=
  rcLbrBslotStep37 d M N P ≪≫ rcLbrBslotStep38 d M N P ≪≫ rcLbrBslotStep39 d M N P ≪≫ rcLbrBslotStep40 d M N P ≪≫ rcLbrBslotStep41 d M N P ≪≫ rcLbrBslotStep42 d M N P ≪≫ rcLbrBslotStep43 d M N P ≪≫ rcLbrBslotStep44 d M N P ≪≫ rcLbrBslotStep45 d M N P ≪≫ rcLbrBslotStep46 d M N P ≪≫ rcLbrBslotStep47 d M N P ≪≫ rcLbrBslotStep48 d M N P ≪≫ rcLbrBslotStep49 d M N P ≪≫ rcLbrBslotStep50 d M N P ≪≫ rcLbrBslotStep51 d M N P ≪≫ rcLbrBslotStep52 d M N P ≪≫ rcLbrBslotStep53 d M N P ≪≫ rcLbrBslotStep54 d M N P ≪≫ rcLbrBslotStep55 d M N P ≪≫ rcLbrBslotStep56 d M N P ≪≫ rcLbrBslotStep57 d M N P ≪≫ rcLbrBslotStep58 d M N P ≪≫ rcLbrBslotStep59 d M N P ≪≫ rcLbrBslotStep60 d M N P ≪≫ rcLbrBslotStep61 d M N P ≪≫ rcLbrBslotStep62 d M N P

/-- Rung identity S13: the two cast segments and the rung casts around them agree (`IsCastIso.ext`). -/
theorem rcL_xiIdS_13 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    rcL_xiSegAS_13 d M N P ≪≫ rcL_xiRungSb_13 d M N P = rcL_xiRungS_12 d M N P ≪≫ rcL_xiSegBS_13 d M N P := by
  apply IsCastIso.ext
  · unfold rcL_xiSegAS_13; kit_closure
  · unfold rcL_xiSegBS_13; kit_closure

/-- The A-side cast segment before Σ S14: steps 52–52 of `rcLbrAslot`. -/
def rcL_xiSegAS_14 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcLbrAslotWord51 d M N P ≅ rcLbrAslotWord52 d M N P :=
  rcLbrAslotStep52 d M N P

/-- The B-side cast segment before Σ S14: steps 64–64 of `rcLbrBslot`. -/
def rcL_xiSegBS_14 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcLbrBslotWord63 d M N P ≅ rcLbrBslotWord64 d M N P :=
  rcLbrBslotStep64 d M N P

/-- Rung identity S14: the two cast segments and the rung casts around them agree (`IsCastIso.ext`). -/
theorem rcL_xiIdS_14 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    rcL_xiSegAS_14 d M N P ≪≫ rcL_xiRungSb_14 d M N P = rcL_xiRungS_13 d M N P ≪≫ rcL_xiSegBS_14 d M N P := by
  apply IsCastIso.ext
  · unfold rcL_xiSegAS_14; kit_closure
  · unfold rcL_xiSegBS_14; kit_closure

/-- The A-side cast segment before Σ S15: steps 54–56 of `rcLbrAslot`. -/
def rcL_xiSegAS_15 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcLbrAslotWord53 d M N P ≅ rcLbrAslotWord56 d M N P :=
  rcLbrAslotStep54 d M N P ≪≫ rcLbrAslotStep55 d M N P ≪≫ rcLbrAslotStep56 d M N P

/-- The B-side cast segment before Σ S15: steps 66–68 of `rcLbrBslot`. -/
def rcL_xiSegBS_15 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcLbrBslotWord65 d M N P ≅ rcLbrBslotWord68 d M N P :=
  rcLbrBslotStep66 d M N P ≪≫ rcLbrBslotStep67 d M N P ≪≫ rcLbrBslotStep68 d M N P

/-- Rung identity S15: the two cast segments and the rung casts around them agree (`IsCastIso.ext`). -/
theorem rcL_xiIdS_15 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    rcL_xiSegAS_15 d M N P ≪≫ rcL_xiRungSb_15 d M N P = rcL_xiRungS_14 d M N P ≪≫ rcL_xiSegBS_15 d M N P := by
  apply IsCastIso.ext
  · unfold rcL_xiSegAS_15; kit_closure
  · unfold rcL_xiSegBS_15; kit_closure

/-- The A-side cast segment before Σ S19: steps 61–62 of `rcLbrAslot`. -/
def rcL_xiSegAS_19 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcLbrAslotWord60 d M N P ≅ rcLbrAslotWord62 d M N P :=
  rcLbrAslotStep61 d M N P ≪≫ rcLbrAslotStep62 d M N P

/-- The B-side cast segment before Σ S19: steps 73–74 of `rcLbrBslot`. -/
def rcL_xiSegBS_19 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcLbrBslotWord72 d M N P ≅ rcLbrBslotWord74 d M N P :=
  rcLbrBslotStep73 d M N P ≪≫ rcLbrBslotStep74 d M N P

/-- Rung identity S19: the two cast segments and the rung casts around them agree (`IsCastIso.ext`). -/
theorem rcL_xiIdS_19 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    rcL_xiSegAS_19 d M N P ≪≫ rcL_xiRungSb_19 d M N P = rcL_xiRungS_18 d M N P ≪≫ rcL_xiSegBS_19 d M N P := by
  apply IsCastIso.ext
  · unfold rcL_xiSegAS_19; kit_closure
  · unfold rcL_xiSegBS_19; kit_closure

/-- The A-side cast segment before Σ S23: steps 67–69 of `rcLbrAslot`. -/
def rcL_xiSegAS_23 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcLbrAslotWord66 d M N P ≅ rcLbrAslotWord69 d M N P :=
  rcLbrAslotStep67 d M N P ≪≫ rcLbrAslotStep68 d M N P ≪≫ rcLbrAslotStep69 d M N P

/-- The B-side cast segment before Σ S23: steps 79–81 of `rcLbrBslot`. -/
def rcL_xiSegBS_23 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcLbrBslotWord78 d M N P ≅ rcLbrBslotWord81 d M N P :=
  rcLbrBslotStep79 d M N P ≪≫ rcLbrBslotStep80 d M N P ≪≫ rcLbrBslotStep81 d M N P

/-- Rung identity S23: the two cast segments and the rung casts around them agree (`IsCastIso.ext`). -/
theorem rcL_xiIdS_23 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    rcL_xiSegAS_23 d M N P ≪≫ rcL_xiRungSb_23 d M N P = rcL_xiRungS_22 d M N P ≪≫ rcL_xiSegBS_23 d M N P := by
  apply IsCastIso.ext
  · unfold rcL_xiSegAS_23; kit_closure
  · unfold rcL_xiSegBS_23; kit_closure

/-- The A-side cast segment before Σ P4: steps 4–15 of `rcLbrApent`. -/
def rcL_xiSegAP_4 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcLbrApentWord3 d M N P ≅ rcLbrApentWord15 d M N P :=
  rcLbrApentStep4 d M N P ≪≫ rcLbrApentStep5 d M N P ≪≫ rcLbrApentStep6 d M N P ≪≫ rcLbrApentStep7 d M N P ≪≫ rcLbrApentStep8 d M N P ≪≫ rcLbrApentStep9 d M N P ≪≫ rcLbrApentStep10 d M N P ≪≫ rcLbrApentStep11 d M N P ≪≫ rcLbrApentStep12 d M N P ≪≫ rcLbrApentStep13 d M N P ≪≫ rcLbrApentStep14 d M N P ≪≫ rcLbrApentStep15 d M N P

/-- The B-side cast segment before Σ P4: steps 4–6 of `rcLbrBpent`. -/
def rcL_xiSegBP_4 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcLbrBpentWord3 d M N P ≅ rcLbrBpentWord6 d M N P :=
  rcLbrBpentStep4 d M N P ≪≫ rcLbrBpentStep5 d M N P ≪≫ rcLbrBpentStep6 d M N P

/-- Rung identity P4: the two cast segments and the rung casts around them agree (`IsCastIso.ext`). -/
theorem rcL_xiIdP_4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    rcL_xiSegAP_4 d M N P ≪≫ rcL_xiRungPb_4 d M N P = rcL_xiRungP_3 d M N P ≪≫ rcL_xiSegBP_4 d M N P := by
  apply IsCastIso.ext
  · unfold rcL_xiSegAP_4; kit_closure
  · unfold rcL_xiSegBP_4; kit_closure

/-- The junction: β_A then the pent rung cast at `N_full` equals the slot rung cast at `N_full` then β_B (four casts between the same 1-cells). -/
theorem rcL_xiIdJ (d : TwoDualizableData A) (M N P : A ⟶ A) :
    rcL_betaA d M N P ≪≫ rcL_xiRungP_6 d M N P = rcL_xiRungS_25 d M N P ≪≫ rcL_betaB d M N P := by
  apply IsCastIso.ext
  · kit_closure
  · kit_closure

end

end TwoDualizableData

end Cattrace
