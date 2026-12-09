import Cattrace.Paper.UmbraSquareBWeak.UBridge.OfRunitTensor
import Cattrace.Paper.UmbraSquareBWeak.UBridge.OfProductAndRunitTensor
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Frame
import Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.TransportSquare
import Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.SourceCellsMirrorSquare
import Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.ZigzagSquare
import Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.SourceCellsLowerSquare
import Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorNatural
import Cattrace.Bicategory.Monoidal.Weak.SourcePass.LowerNatural
import Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorCore
import Cattrace.Bicategory.Monoidal.Weak.SourcePass.LowerCore
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.JunctionClosed
import Cattrace.Bicategory.Monoidal.Weak.UnitZetaTensorDefectNaturalProof
import Cattrace.Bicategory.Monoidal.Weak.SourcePassUnitCoreDefect
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorTensor
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor.Runit
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor.UTensor
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The bridge (U), proved: the upper rearrangement is the lower rearrangement at the braided events

Two theorems, both without a hypothesis and both applications of theorems proved in other modules (assembled by SHEAF G4
hand IN8, 2026-12-02), over a symmetric weak monoidal bicategory. The letter (U) is the name of the proposition `USquare` of the
statement module `Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement`: for raw upper shadow events `dR : ShadowEventsUpper R`,
`dS : ShadowEventsUpper S` and 1-cells `M : R ⟶ S`, `N : S ⟶ R`, the raw upper rearrangement `gammaUpper dR dS M N` equals the
raw lower rearrangement at the braided events, between the zigzag comparisons and the two openings by the syllepsis.

* `ShadowEventsUpper.kappaPieces dR dS M N : KappaPieces dR dS M N` — the eleven propositions from which one head square of
  the bridge is assembled (the structure `KappaPieces` of `Cattrace.Paper.UmbraSquareBWeak.UBridge.OfProductAndRunitTensor`), each field
  by its theorem:
  - `junction`, the junction of the two tails: `tailJunctionPrime_of_runitTensor dR dS`
    (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.JunctionClosed`) at the combined unit statement of the dual pair
    `(R, dR.dual)`, which `BraidedMonoidalBicategory.braidNatRunitTensor_of_pair`
    (`Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorTensor`) makes from the two unit theorems named below;
  - `headTransport`, `headSourceCellsMirror`, `headZigzag`, `headSourceCellsLower`, the four block squares of the head
    square: `headTransportSquare`, `headSourceCellsMirrorSquare`, `headZigzagSquare`, `headSourceCellsLowerSquare` at
    `dR dS M N` (in this order, the modules `Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.TransportSquare`,
    `Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.SourceCellsMirrorSquare`,
    `Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.ZigzagSquare`,
    `Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.SourceCellsLowerSquare`);
  - `defectNatural`, the defect of the unit comparison at a tensor is natural in its second variable:
    `BraidedMonoidalBicategory.unitZetaTensorDefect_natural dR.dual M`
    (`Cattrace.Bicategory.Monoidal.Weak.UnitZetaTensorDefectNaturalProof`);
  - `coreDefect`, the unit core of the source pass up to that defect:
    `BraidedMonoidalBicategory.sourcePassCoreDefect_holds dR.dual S`
    (`Cattrace.Bicategory.Monoidal.Weak.SourcePassUnitCoreDefect`);
  - `mirrorNatural`, `lowerNatural`, `mirrorCore`, `lowerCore`, the four statements of the source pass:
    `BraidedMonoidalBicategory.sourcePassMirrorNatural`, `sourcePassLowerNatural` at the two head sources
    `headSrc dR M`, `headSrc dS N` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Frame`) and `sourcePassMirrorCore`,
    `sourcePassLowerCore` at `headSrc dR M` (in the order of the four fields, the modules
    `Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorNatural`, `Cattrace.Bicategory.Monoidal.Weak.SourcePass.LowerNatural`,
    `Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorCore`, `Cattrace.Bicategory.Monoidal.Weak.SourcePass.LowerCore`).
* `ShadowEventsUpper.uSquare dR dS M N : USquare dR dS M N` — **the bridge (U)**: `uSquare_of_runit_pairs`
  (`Cattrace.Paper.UmbraSquareBWeak.UBridge.OfRunitTensor`: (U) from the product form of the syllepsis at the unit, the two unit
  statements at each dual pair and the pieces) at the pieces of `(dR, dS, M, N)` and of the exchanged order `(dS, dR, N, M)`
  and at the two unit theorems at the dual pairs `(R, dR.dual)` and `(S, dS.dual)`.

**The unit theorems cited.** `BraidedMonoidalBicategory.braidNat_runit_weak` — the pseudonaturality 2-cell of the braiding at
the right unitor of its first variable is its splitting through the hexagon
(`Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor.Runit`) — and `BraidedMonoidalBicategory.braidUnitU_tensor_weak` — the unit
cell of the braiding at a tensor is its splitting through the hexagon at the unit
(`Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor.UTensor`); their statements are the propositions `BraidNatRunitWeak`,
`BraidUnitUTensorWeak` of `Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor`.

**The class.** Everything is typed over and binds `SymmetricMonoidalBicategoryWeak B`.

**Source.** No document states (U). It is a step of the proof of `Cattrace.UmbraOfSymmetricMonoidal.big_square_weak` — the
umbra axiom `eq:big_square` of Definition 5.3 in J. A. Campbell, K. Ponto, *Iterated traces in 2-categories and Lefschetz
theorems* (arXiv:1908.07497), verified in the proof of Theorem 6.18 — the step that carries the upper shadow word of a dual
pair to the lower shadow word of the braided pair.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S) (M : R ⟶ S) (N : S ⟶ R)

/-- **The eleven pieces of one head square of the bridge (U)**, each field a theorem: the junction of the two tails at the
combined unit statement of the dual pair `(R, dR.dual)`, the four block squares of the head square, the naturality of the
defect of the unit comparison, the unit core of the source pass, and the four statements of the source pass at the head
sources. -/
theorem kappaPieces : KappaPieces dR dS M N :=
  ⟨tailJunctionPrime_of_runitTensor dR dS
      (braidNatRunitTensor_of_pair R dR.dual (braidNat_runit_weak R dR.dual) (braidUnitU_tensor_weak R dR.dual)),
    headTransportSquare dR dS M N, headSourceCellsMirrorSquare dR dS M N, headZigzagSquare dR dS M N,
    headSourceCellsLowerSquare dR dS M N, unitZetaTensorDefect_natural dR.dual M, sourcePassCoreDefect_holds dR.dual S,
    sourcePassMirrorNatural (headSrc dR M) (headSrc dS N), sourcePassLowerNatural (headSrc dR M) (headSrc dS N),
    sourcePassMirrorCore (headSrc dR M), sourcePassLowerCore (headSrc dR M)⟩

/-- **The bridge (U)**: the raw upper rearrangement of `(dR, dS, M, N)` is the raw lower rearrangement at the braided events,
between the zigzag comparisons and the two openings by the syllepsis — from the pieces of `(dR, dS, M, N)` and of
`(dS, dR, N, M)` and the two unit theorems of the braiding at the dual pairs `(R, dR.dual)` and `(S, dS.dual)`. -/
theorem uSquare : USquare dR dS M N :=
  uSquare_of_runit_pairs dR dS M N (braidNat_runit_weak R dR.dual) (braidUnitU_tensor_weak R dR.dual)
    (braidNat_runit_weak S dS.dual) (braidUnitU_tensor_weak S dS.dual) (kappaPieces dR dS M N) (kappaPieces dS dR N M)

end ShadowEventsUpper

end Cattrace
