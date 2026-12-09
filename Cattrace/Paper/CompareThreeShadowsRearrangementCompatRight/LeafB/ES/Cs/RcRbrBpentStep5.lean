import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.RhoBOpen
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rBSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeB.SlotStage
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeB.Bridge
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeB.PentStage
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjPentRnBSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.OpenF
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.FrameOpen
import Cattrace.Paper.CompareThreeShadowsPentagonRightWords
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafChainCasts6
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafB.ES.KC.P33
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafCasts2

/-!
# rcR_sideB_leaf: the κ-square of the cast step `rcRbrBpentStep5` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL22` (κ of the word before) and `kL23` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcRSideBLeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/- The step's IsCastIso is the landed fact `Cattrace.isCast_rcRbrBpentStep5` (Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafCasts2): cited, not restated. -/

/-- The end bridge failed: replayed=False; transpose: ('not disjoint', 'C7', 'G2a'); minbridge: genuine blocks differ after un-jumping: [((3,), (4,)), ((3,), (7,)), ((4,), (7,)), ((8,), ; two-leg: two-leg bridge impossible either way: no engine jump creates the crossings [('G2a', ((3,),; braid legs: block: braid legs (block): -/
theorem castEnd_rcRbrBpentStep5 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideBLeaf.kL22Word0 d M N P = RcRSideBLeaf.kL23Word0 d M N P := by
  -- κ(u_22) = u_22 and κ(u_23) = u_23 letter for letter (both runs are empty); the step `rcRbrBpentStep5` is a cast, so its two
  -- words are equal as 1-cells (designer's verdict 14:0xZ: TRACE-EQ)
  exact (Cattrace.isCast_rcRbrBpentStep5 d M N P).choose

/-- **κ-square of the cast step `rcRbrBpentStep5`** (engine kind `sink_across`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcRbrBpentStep5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRbrBpentStep5 d M N P).hom ≫ (RcRSideBLeaf.kL23C d M N P).hom = (RcRSideBLeaf.kL22C d M N P).hom ≫ eqToHom (castEnd_rcRbrBpentStep5 d M N P) := by
  simp only [kL22C, kL23C, Iso.trans_hom]
  exact IsCast.ext (IsCast.comp (Cattrace.isCast_rcRbrBpentStep5 d M N P) ((IsCast.id _))) (IsCast.comp ((IsCast.id _)) (IsCast.eqToHom _))


end

end RcRSideBLeaf

end TwoDualizableData

end Cattrace
