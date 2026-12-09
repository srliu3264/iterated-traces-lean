import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenStart
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenF
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.RhoBOpen
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.FrameOpen
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sBSteps5
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeBSlotSteps7
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeBPentSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjPentLnBSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BetaB
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeB
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainTop
import Cattrace.Paper.CompareThreeShadowsPentagonCells
import Cattrace.Paper.CompareThreeShadowsPentagonWords
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafB.ES.K.P62

/-!
# rcL_sideB_leaf: the bridge of the cast step `rcLg1sBOpStep72` (K5B_T35, G3, for G4; BRIDGE_SPECS_rcL_sideB_leaf.md d1c3f24b,
G3_rcL_sideB_hex_bridges.md f18cd7a6)

The step `rcLg1sBOpStep72 : rcLg1sBOpWord71 ≅ rcLg1sBOpWord72` (ConjG1sBSteps5) is the OPENING of the fused sink `ZPC2` (bare, the last
event) into `b, Ex, E8, bp, P, C2` — the association of the six factors (coherence), a cast as a whole (CAST_OPEN). κ(w) = `kR71` is empty
(κ fixes `rcLg1sBOpWord71 = kR71Word0`: the fused word is sorted), while κ(w′) = `kR72` sorts the opened word in 36 steps: the source `E8`
to the front (past `Ex`, `b`, `Ed`, `Ca`, `E6`, the crossings `s8 … s2 G2b G2a G1`, then `N`, `M`, `C5`, `Eb`), the box `P` across `bp` and
past `Ex`, `b`, `Ed`, `Ca`, `E6`, the crossings and `G1`, and `Ex` carried after `bp`. So the two κ-ends differ (castEnd FALSE): κ(w) ends at
the step's source, κ(w′) at `kR72Word36 = rcLWBslotText`. The bridge is the step's own cell at the common word `kR71Word0 = rcLg1sBOpWord71`
(the two abbrevs have the same body; `kR72Word0 = rcLg1sBOpWord72` likewise) followed by κ(w′)'s 36 cells by name: a run of kit cells, no
1-cell equation. The hex square
`hex_rcLg1sBOpStep72 : (rcLg1sBOpStep72 d M N P).hom ≫ (kR72C d M N P).hom = (kR71C d M N P).hom ≫ (Bridge_rcLg1sBOpStep72 d M N P).hom`
is proved below (the lead's word of 2026-10-31: idle hands add the trivial hexes; `@[reassoc]` as the Fold cites it): `kR71C = Iso.refl` against the bridge's own spelling.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcLSideBLeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-- **The bridge of `rcLg1sBOpStep72`**: the step's own cell (the fused sink `ZPC2` re-opened into `b, Ex, E8, bp, P, C2`, the association
of the six factors) at the common word `kR71Word0 = rcLg1sBOpWord71`, landing on `rcLg1sBOpWord72 = kR72Word0`, then κ(w′) = `kR72`'s 36
cells by name (`E8` to the front, `P` to its place, `Ex` after `bp`) to `kR72Word36`. A concrete run of kit cells; no 1-cell equation is needed. -/
noncomputable def Bridge_rcLg1sBOpStep72 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    Cattrace.TwoDualizableData.RcLSideBLeaf.kR71Word0 d M N P ≅ Cattrace.TwoDualizableData.RcLSideBLeaf.kR72Word36 d M N P :=
  rcLg1sBOpStep72 d M N P ≪≫
    RcLSideBLeaf.kR72Step1 d M N P ≪≫
    RcLSideBLeaf.kR72Step2 d M N P ≪≫
    RcLSideBLeaf.kR72Step3 d M N P ≪≫
    RcLSideBLeaf.kR72Step4 d M N P ≪≫
    RcLSideBLeaf.kR72Step5 d M N P ≪≫
    RcLSideBLeaf.kR72Step6 d M N P ≪≫
    RcLSideBLeaf.kR72Step7 d M N P ≪≫
    RcLSideBLeaf.kR72Step8 d M N P ≪≫
    RcLSideBLeaf.kR72Step9 d M N P ≪≫
    RcLSideBLeaf.kR72Step10 d M N P ≪≫
    RcLSideBLeaf.kR72Step11 d M N P ≪≫
    RcLSideBLeaf.kR72Step12 d M N P ≪≫
    RcLSideBLeaf.kR72Step13 d M N P ≪≫
    RcLSideBLeaf.kR72Step14 d M N P ≪≫
    RcLSideBLeaf.kR72Step15 d M N P ≪≫
    RcLSideBLeaf.kR72Step16 d M N P ≪≫
    RcLSideBLeaf.kR72Step17 d M N P ≪≫
    RcLSideBLeaf.kR72Step18 d M N P ≪≫
    RcLSideBLeaf.kR72Step19 d M N P ≪≫
    RcLSideBLeaf.kR72Step20 d M N P ≪≫
    RcLSideBLeaf.kR72Step21 d M N P ≪≫
    RcLSideBLeaf.kR72Step22 d M N P ≪≫
    RcLSideBLeaf.kR72Step23 d M N P ≪≫
    RcLSideBLeaf.kR72Step24 d M N P ≪≫
    RcLSideBLeaf.kR72Step25 d M N P ≪≫
    RcLSideBLeaf.kR72Step26 d M N P ≪≫
    RcLSideBLeaf.kR72Step27 d M N P ≪≫
    RcLSideBLeaf.kR72Step28 d M N P ≪≫
    RcLSideBLeaf.kR72Step29 d M N P ≪≫
    RcLSideBLeaf.kR72Step30 d M N P ≪≫
    RcLSideBLeaf.kR72Step31 d M N P ≪≫
    RcLSideBLeaf.kR72Step32 d M N P ≪≫
    RcLSideBLeaf.kR72Step33 d M N P ≪≫
    RcLSideBLeaf.kR72Step34 d M N P ≪≫
    RcLSideBLeaf.kR72Step35 d M N P ≪≫
    RcLSideBLeaf.kR72Step36 d M N P

/-- **The bridged κ-square of `rcLg1sBOpStep72`**: the step followed by κ(w′) is κ(w) (empty, `kR71C = Iso.refl`) followed by the bridge, which is that very composite. -/
@[reassoc]
theorem hex_rcLg1sBOpStep72 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLg1sBOpStep72 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideBLeaf.kR72C d M N P).hom = (Cattrace.TwoDualizableData.RcLSideBLeaf.kR71C d M N P).hom ≫ (Bridge_rcLg1sBOpStep72 d M N P).hom := by
  simp only [RcLSideBLeaf.kR71C, RcLSideBLeaf.kR72C, Bridge_rcLg1sBOpStep72, Iso.trans_hom, Iso.refl_hom, Category.id_comp]

end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
