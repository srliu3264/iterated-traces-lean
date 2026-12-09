import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningCells
import Cattrace.Bicategory.Monoidal.NecklaceSlotMoves
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Words
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Inserts
import Cattrace.Bicategory.Monoidal.SlotUnitForms.HandStage
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkWalk
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Unit
import Cattrace.Bicategory.Monoidal.SlotUnitForms.FuseLift
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkCrossNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Jump
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitMates
import Cattrace.Bicategory.Monoidal.SyllepsisUnitLeft
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpNaturality
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkSlideCore
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkAcrossCore
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiYangBaxter
import Cattrace.Bicategory.Monoidal.BraidingNatRunit
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkSlideHelpers
import Cattrace.Bicategory.Monoidal.SlotUnitForms.ZsOpen
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.GenericLemmas.Defs
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.GenericLemmas.SwapBoxSink
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.GenericLemmas.SinkAcrossCross
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.GenericLemmas.JumpTopSource
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.GenericLemmas.BraidNatBoxes
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.GenericLemmas.SinksAbsorbCross
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.GenericLemmas.TriangleClose

/-!
# Part H: the generic lemmas of the hand-stage rungs (group 3)

One statement per move kind of the hand program's event rows, generic in the 0-cells and 1-cells (`GENERIC_LEMMAS.lean`, texts frozen):
the definitions are in `GenericLemmas.Defs`, the seven cube lemmas in `GenericLemmas.{SwapBoxSink, SinkAcrossCross, JumpTopSource, BraidNatBoxes, SinksAbsorbCross, TriangleClose}`,
all in the namespace `Cattrace.TwoDualizableData`; this module imports them all (and, as before the split, the modules the definitions
and proofs use), so that importing it gives every name as before the split (bodies (1)(2)(3)(6) by group 2, (4)(5)(7) by group 3; no
statement is open).
-/
