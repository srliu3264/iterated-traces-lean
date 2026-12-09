import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CurlHub
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CurlBoxAbstract
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.ThetaNatBox
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.AssocCounitBox
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.SyllepsisRightBox
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Parts
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesLiftCubes
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeCompFirst
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# (CURL-BOX) proved: the event-free statement of the corner (CURL) of the saddle exchange

One theorem, proved, no `sorry` (proved by SHEAF G4 hand SXC, 2026-12-02): `sxCurlBox d P M : SXCurlBox d P M`. (CURL-BOX) is the
proposition `SXCurlBox d P M` of `Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CurlHub`, unchanged: `Ω = a ◁ (θ⁻¹ ▷ a•)` for
the cells `Ω = sxOmega d P M` and `θ = sxTheta d P M`, with `A` a 0-cell with 2-dualizable data `d`, `A* = d.dual`, `a = a_{A,A*,A}` the
associator and `a•` its adjoint inverse, and two 1-cells `P`, `M : A ⟶ A` (the boxes); no event occurs in it. It belongs to the proof
of the corner (CURL) of the saddle exchange (SX), the proposition `SaddleExchange d M P` of the statement module
(`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeStatements`).

## Proof

ONE application of the abstract theorem `Cattrace.SXCurlBoxAbstract.curlbox_main`
(`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CurlBoxAbstract`: any bicategory) at nineteen cells — the unit and the counit
of the associator `assocUnit A A* A`, `assocCounit A A* A`; two tensorators; the passenger cells `Cattrace.ZigzagBraided.zpAssocIdLeft A A* P`,
`Cattrace.ZigzagBraided.zpAssocIdRight M A* A`, `Cattrace.ZigzagBraided.zpAssocIdRight P A* A`, `Cattrace.ZigzagBraided.zpAssocInvIdRight M A* A`, `Cattrace.ZigzagBraided.zpAssocInvIdRight P A* A`
(`Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger`); five interchange squares `blockInterchange`; pseudonaturality squares
of the braiding at the box `P`; `Cattrace.ZigzagBraided.zbSyllepsisRight A A* A` and `Cattrace.ZigzagBraided.zbTheta A* A A`
(`Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic`) — and eight hypotheses, each a landed or proved fact:

* `k16Gen_isModif_first M A* P` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesLiftCubes`): the associator
  against the interchange of `M` on the first strand with `P` on the last;
* `blockInterchange_comp_hom (M ⊗ₘ 𝟙 A*) (braid A A*) P` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeCompFirst`):
  the interchange at a composite block;
* (ν-RIGHT-BOX) `sxSyllepsisRightBox A A* P` (`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.SyllepsisRightBox`): `ν_{A,A*} ⊗ U`
  is a modification in the box `P`;
* (Θ-NAT-BOX) `sxThetaNatBox A* A P` (`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.ThetaNatBox`): the box `P` across
  `Θ_{A*,A,A}`;
* (ASSOC-COUNIT-BOX) `sxAssocCounitBox M A* A`, `sxAssocCounitBox P A* A`
  (`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.AssocCounitBox`): the counit of `a` in a box;
* `assocUnit_assocCounit_left A A* A`, `assocUnit_assocCounit_right A A* A`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles`): the two triangle identities of `a ⊣ a•`.

**The class.** The theorem binds `SymmetricMonoidalBicategoryWeak`, with `d : TwoDualizableData A`. Landed cells: `blockInterchange`
(`Cattrace.Bicategory.Monoidal.ShadowRearrangement`); `assocUnit`, `assocCounit`, `whiskerNatLeft`, `tensorLeftComp`,
`tensorRightComp` (`Cattrace.Bicategory.Monoidal.Struct`). The cell `sxK'` of the interchange `blockInterchange (sxK' d M) P` and
`sxTheta` are of `Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Parts`.

**Source.** No document states it; (CURL-BOX) is a proposition of the proof of (SX), and this module is its proof.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A) (P M : A ⟶ A)

/-- **(CURL-BOX)**: `Ω = a ◁ θ⁻¹ ▷ a•`. -/
theorem sxCurlBox : SXCurlBox d P M :=
  SXCurlBoxAbstract.curlbox_main
    (assocUnit A d.dual A) (assocCounit A d.dual A) (tensorLeftComp A (braid d.dual A) (P ⊗ₘ 𝟙 d.dual))
    (whiskerNatLeft (𝟙 A) (braidNat (𝟙 d.dual) P)) (blockInterchange M (𝟙 d.dual ⊗ₘ P))
    (Cattrace.ZigzagBraided.zpAssocIdLeft A d.dual P) (Cattrace.ZigzagBraided.zpAssocIdRight M d.dual A) (Cattrace.ZigzagBraided.zbSyllepsisRight A d.dual A)
    (Cattrace.ZigzagBraided.zbTheta d.dual A A) (tensorRightComp (M ⊗ₘ 𝟙 d.dual) (braid A d.dual) A) (blockInterchange (sxK' d M) P)
    (braidNat (𝟙 (d.dual ⊗ A)) P) (braidNat (𝟙 A) (P ⊗ₘ 𝟙 d.dual)) (Cattrace.ZigzagBraided.zpAssocIdRight P d.dual A)
    (Cattrace.ZigzagBraided.zpAssocInvIdRight M d.dual A) (blockInterchange (M ⊗ₘ 𝟙 d.dual) P) (blockInterchange (braid A d.dual) P)
    (blockInterchange (braid d.dual A) P) (Cattrace.ZigzagBraided.zpAssocInvIdRight P d.dual A)
    (MonoidalBicategory.k16Gen_isModif_first M d.dual P)
    (MonoidalBicategory.blockInterchange_comp_hom (M ⊗ₘ 𝟙 d.dual) (braid A d.dual) P)
    (sxSyllepsisRightBox A d.dual P)
    (sxThetaNatBox d.dual A P)
    (sxAssocCounitBox M d.dual A)
    (sxAssocCounitBox P d.dual A)
    (MonoidalBicategory.assocUnit_assocCounit_left A d.dual A)
    (MonoidalBicategory.assocUnit_assocCounit_right A d.dual A)

end TwoDualizableData

end Cattrace
