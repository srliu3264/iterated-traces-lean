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
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.K.P202

/-!
# rcR_sideA_leaf: the bridge of the cast step `rcRbrApentStep9` (K5B_T35, G3, for G4; BRIDGE_SPECS_rcR_sideA_leaf.md 84567d4d,
G3_rcR_sideA_hex_bridges.md b493565b)

The step `rcRbrApentStep9 : rcRbrApentWord8 ≅ rcRbrApentWord9` (BridgeA/PentStage) carries the sink `C7` across the crossing letter `t1`
(`sinkAcrossWg`), a cast. κ(w) = `kR120` is empty (κ fixes `rcRbrApentWord8 = kR120Word0`: `C7` before `t1` is already sorted), while
κ(w′) = `kR121` carries `C7` on past `t2`, `t3`, `t4` and the sink `E6` (four Σ-letters, `kR121Step1`–`kR121Step4`), so the two κ-ends
differ (castEnd FALSE): κ(w) ends at the step's source, κ(w′) at `kR121Word4 = rcRbrApentWord13`. The bridge is the step's own cell at the
common word `kR120Word0 = rcRbrApentWord8` followed by κ(w′)'s four letters: a run of kit cells. The hex square
`hex_rcRbrApentStep9 : (rcRbrApentStep9 d M N P).hom ≫ (kR121C d M N P).hom = (kR120C d M N P).hom ≫ (Bridge_rcRbrApentStep9 d M N P).hom`
is proved below (the lead's word of 2026-10-31: idle hands add the trivial hexes; `@[reassoc]` as the Fold cites it): `kR120C = Iso.refl` against the bridge's own spelling.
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

/-- **The bridge of `rcRbrApentStep9`**: the step's own cell `rcRbrApentStep9` (the sink `C7` across `t1`) at the common word
`kR120Word0 = rcRbrApentWord8` (the two abbrevs have the same body), landing on `rcRbrApentWord9 = kR121Word0`, then κ(w′)'s four
letters by name — `t2`, `t3`, `t4` past `C7` (`kR121Step1`–`kR121Step3`, the sink `C7` across the crossing letters) and `E6` past `C7`
(`kR121Step4`, two sinks) — to `kR121Word4`. A concrete run of kit cells; no 1-cell equation is needed. -/
noncomputable def Bridge_rcRbrApentStep9 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcRSideALeaf.kR120Word0 d M N P ≅ RcRSideALeaf.kR121Word4 d M N P :=
  rcRbrApentStep9 d M N P ≪≫ RcRSideALeaf.kR121Step1 d M N P ≪≫ RcRSideALeaf.kR121Step2 d M N P ≪≫
    RcRSideALeaf.kR121Step3 d M N P ≪≫ RcRSideALeaf.kR121Step4 d M N P

/-- **The bridged κ-square of `rcRbrApentStep9`**: the step followed by κ(w′) is κ(w) (empty, `kR120C = Iso.refl`) followed by the bridge, which is that very composite. -/
@[reassoc]
theorem hex_rcRbrApentStep9 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRbrApentStep9 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kR121C d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kR120C d M N P).hom ≫ (Bridge_rcRbrApentStep9 d M N P).hom := by
  simp only [RcRSideALeaf.kR120C, RcRSideALeaf.kR121C, Bridge_rcRbrApentStep9, Iso.trans_hom, Iso.refl_hom, Category.id_comp]

end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
