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
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafB.ES.K.P63

/-!
# rcR_sideB_leaf: the bridged κ-square of the cast step `rcR_RBbraid` (G3's LEFT_HOLDER for G4; BRIDGE_SPECS_rcR_sideB_leaf.md,
G3_rcR_sideB_hex_bridges.md)

The step is the braid-block comparison: the two crossing pairs `c1 b`, `bp c2` cancel by the syllepsis (`isCast_rcR_RBbraid`, landed) and the
word `rcRbrBslotWord14` becomes `rcRbrBpentWord8` with its generating events in the same order. κ(w′) = `kL26` is empty (κ fixes
`rcRbrBpentWord8`), while κ(w) = `kR45` sorts the word with the crossings still in it by two Σ-letters, `C7` past `E6s` and `Ed` past `E6s`,
so the κ-ends hold the sinks `E6s`/`E6`, `C7`, `Ed` in different orders (castEnd FALSE). The bridge undoes the two letters and reads the step's
cast equality of 1-cells as the opening cast; the hex is then the step's cast fact itself.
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

/-- **The opening cast of the bridge**: κ(w)'s start word `kR45Word0` (the step's source `rcRbrBslotWord14`, the crossing pairs in it) is
κ(w′)'s word `kL26Word0 = rcRbrBpentWord8` as a 1-cell — the step `rcR_RBbraid` is a cast (`isCast_rcR_RBbraid`, XiLeafChainCasts6). -/
theorem rbb_hW (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideBLeaf.kR45Word0 d M N P = RcRSideBLeaf.kL26Word0 d M N P :=
  (isCast_rcR_RBbraid d M N P).choose

/-- **The bridge of `rcR_RBbraid`**: the two Σ-letters of κ(w) backwards — `Ed` past `E6s` (`kR45Step2`), then `C7` past `E6s` (`kR45Step1`),
both `sinkBottomPast` interchangers of two sinks — then the opening cast (`rbb_hW`: the crossing pairs cancel). -/
noncomputable def Bridge_rcR_RBbraid (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcRSideBLeaf.kR45Word2 d M N P ≅ RcRSideBLeaf.kL26Word0 d M N P :=
  (RcRSideBLeaf.kR45Step2 d M N P).symm ≪≫ (RcRSideBLeaf.kR45Step1 d M N P).symm ≪≫ eqToIso (rbb_hW d M N P)

/-- **The bridged κ-square of `rcR_RBbraid`**: the step followed by κ(w′) (empty) is κ(w) followed by the bridge. The bridge's first two
factors cancel κ(w)'s two steps; what remains is the step against the cast `eqToHom rbb_hW` of its own 1-cell equation (`IsCast.eq_of`). -/
@[reassoc]
theorem hex_rcR_RBbraid (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcR_RBbraid d M N P).hom ≫ (RcRSideBLeaf.kL26C d M N P).hom =
      (RcRSideBLeaf.kR45C d M N P).hom ≫ (Bridge_rcR_RBbraid d M N P).hom := by
  simp only [kR45C, kL26C, Bridge_rcR_RBbraid, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, eqToIso.hom, Category.comp_id, Category.assoc,
    Iso.hom_inv_id_assoc]
  exact IsCast.eq_of (isCast_rcR_RBbraid d M N P) (rbb_hW d M N P)

end

end RcRSideBLeaf

end TwoDualizableData

end Cattrace
