import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BetaSwap
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BlockSwapSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rASteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeA.SlotStage
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BetaA
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeA.Bridge
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeA.PentStage
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjPentRnASteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.OpenF
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.FrameOpen
import Cattrace.Paper.CompareThreeShadowsPentagonRightWords
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafChainCasts3
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.K.P84

/-!
# rcR_sideA_leaf: the bridge of the cast step `rcR_betaA` (K5B_T35, G3, for G4; BRIDGE_SPECS_rcR_sideA_leaf.md 84567d4d,
G3_rcR_sideA_hex_bridges.md b493565b)

The step `rcR_betaA : rcRbrAslotWord23 ≅ rcRbrApentWord13` (BetaA) is the right A-side braid-block comparison, a cast as a whole
(`isCast_rcR_betaA`, XiLeafChainCasts3): its source and target are equal 1-cells with the generating events in the same order. κ(w′) = `kL87`
is empty (κ fixes `rcRbrApentWord13 = kL87Word0`), while κ(w) = `kL86` sorts the source word (the braid letters `beta1 s8aa+s8ab b bp s8b jEb
t1 t2 t3` still in it) by two Σ-letters, `C7` past `E6s` (`kL86Step1`) and `Ed` past `E6s` (`kL86Step2`), so the two κ-ends hold the sinks
`E6s`/`E6`, `C7`, `Ed` in different orders (castEnd FALSE). The bridge undoes κ(w)'s two letters and then takes the step's own cell at the
common word `kL86Word0 = rcRbrAslotWord23`: a run of kit cells (κ-run step cells by name, the step's own cast). The hex square
`hex_rcR_betaA : (rcR_betaA d M N P).hom ≫ (kL87C d M N P).hom = (kL86C d M N P).hom ≫ (Bridge_rcR_betaA d M N P).hom`
is proved below (the lead's word of 2026-10-31: idle hands add the trivial hexes; `@[reassoc]` as the Fold cites it): the cancellation of `kL86C` against the bridge's first two factors.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcRSideALeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-- **The bridge of `rcR_betaA`**: the two Σ-letters of κ(w) backwards — `Ed` past `E6s` (`kL86Step2`, the sink `Ed` carried under the sink
`E6s`), then `C7` past `E6s` (`kL86Step1`), both `sinkBottomPast` interchangers of two sinks — from `kL86Word2` back to the start word
`kL86Word0 = rcRbrAslotWord23` (the two abbrevs have the same body), then the step's own cell `rcR_betaA` to `rcRbrApentWord13 = kL87Word0`.
A concrete run of kit cells; no 1-cell equation is needed (the common words are the landed abbrevs). -/
noncomputable def Bridge_rcR_betaA (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcRSideALeaf.kL86Word2 d M N P ≅ RcRSideALeaf.kL87Word0 d M N P :=
  (RcRSideALeaf.kL86Step2 d M N P).symm ≪≫ (RcRSideALeaf.kL86Step1 d M N P).symm ≪≫ rcR_betaA d M N P

/-- **The bridged κ-square of `rcR_betaA`**: the step followed by κ(w′) (empty) is κ(w) followed by the bridge: κ(w)'s two steps cancel against the bridge's first two factors (`Iso.hom_inv_id_assoc`) and `kL87C = Iso.refl`. -/
@[reassoc]
theorem hex_rcR_betaA (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcR_betaA d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kL87C d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kL86C d M N P).hom ≫ (Bridge_rcR_betaA d M N P).hom := by
  simp only [RcRSideALeaf.kL86C, RcRSideALeaf.kL87C, Bridge_rcR_betaA, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Category.comp_id, Category.assoc, Iso.hom_inv_id_assoc]

end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
