import Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Closing
import Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Cut
import Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Frame
import Cattrace.Bicategory.Monoidal.Weak.SourcePass.Cells
import Cattrace.Bicategory.Monoidal.Weak.SourcePass.Reduction
import Cattrace.Bicategory.Monoidal.Weak.SourcePass.OfRunitTensor
import Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Reduction
import Cattrace.Paper.UmbraSquareBWeak.UBridge.URoute
import Cattrace.Paper.UmbraSquareBWeak.UBridge.USigmaSquare
import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaAssembly
import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Necklace
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement
import Cattrace.Bicategory.Monoidal.Weak.UnitCrossingDefects
import Cattrace.Bicategory.Monoidal.Weak.UnitZetaTensorDefectNatural
import Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisProduct
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorTensor
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The bridge (U) from the unit-syllepsis product and one combined unit leaf per dual pair

One structure of propositions and five theorems, proved, no `sorry` (typed and proved by SHEAF G4 hand UQ, 2026-12-02), for RAW upper
events `dR`, `dS` (`ShadowEventsUpper`: a dual, a source and a sink, with no relation between them) and arbitrary boxes `M : R ⟶ S`,
`N : S ⟶ R`. Every piece is a HYPOTHESIS: a named proposition, stated and proved in other modules.

The letters of the declaration docstrings: (U) is the bridge `USquare dR dS M N`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement`): the raw upper rearrangement is the raw lower rearrangement at the braided
events, between the zigzag comparisons and the two openings by the syllepsis. (A-κ) is `KappaSquare dR dS M N`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.Necklace`). (HEAD′) is the head square `KappaHeadSquarePrime dR dS M N`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Reduction`), and (H5) its source pass `SourcePassSquare`
(`Cattrace.Bicategory.Monoidal.Weak.SourcePass.Cells`) at the sources with the boxes read in, `headSrc dR M` and
`headSrc dS N`.

## The unit hypotheses

* the product `UnitSyllepsisProduct R dR.dual`, `UnitSyllepsisProduct S dS.dual`
  (`Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisProduct`);
* the combined leaf (Ξ₁₂) `BraidNatRunitTensorWeak R dR.dual`, `BraidNatRunitTensorWeak S dS.dual`
  (`Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorTensor`); by `braidNatRunitTensor_of_pair` there it follows from the two unit
  statements (Ξ₁) `BraidNatRunitWeak` and (Ξ₂) `BraidUnitUTensorWeak` (`Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor`) at the same
  pair.

No unit leaf at the pair `(dR.dual, S)` is a hypothesis: the source pass of the head square follows from the product and (Ξ₁₂) at
`(R, dR.dual)` by `sourcePassSquare_of_prod_of_runitTensor` (`Cattrace.Bicategory.Monoidal.Weak.SourcePass.OfRunitTensor`).

## The pieces of one instance of (A-κ): `KappaPieces dR dS M N`

| field | proposition |
|---|---|
| `junction` | `TailJunctionPrime dR dS`, marked (J′): the junction of the two tails |
| `headTransport` | `HeadTransportSquare dR dS M N`, marked (LA) |
| `headSourceCellsMirror` | `HeadSourceCellsMirrorSquare dR dS M N`, marked (LB) |
| `headZigzag` | `HeadZigzagSquare dR dS M N`, marked (RA) |
| `headSourceCellsLower` | `HeadSourceCellsLowerSquare dR dS M N`, marked (RB) |
| `defectNatural` | `UnitZetaTensorDefectNatural dR.dual M` |
| `coreDefect` | `SourcePassCoreDefect dR.dual S`, marked (T1) |
| `mirrorNatural`, `lowerNatural` | `SourcePassMirrorNatural`, `SourcePassLowerNatural` at `(headSrc dR M, headSrc dS N)`, marked (M-c′), (L-c′) |
| `mirrorCore`, `lowerCore` | `SourcePassMirrorCore`, `SourcePassLowerCore` at `headSrc dR M`, marked (M-c), (L-c) |

The four block squares (LA), (LB), (RA), (RB) are those of `Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Cut`; its other three
block squares are discharged inside `kappaHeadSquarePrime_of_four`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Closing`).

## The theorems

* `sourcePassSquare_headSrc_of_prod_of_runitTensor` — the product and (Ξ₁₂) at `(R, dR.dual)` and the pieces give (H5);
* `kappaHeadSquarePrime_of_prod_of_runitTensor` — the same give (HEAD′), by `kappaHeadSquarePrime_of_four`;
* `kappaSquare_of_prod_of_runitTensor` — the same give (A-κ), by `kappaHeadSquare_of_prime`
  (`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Reduction`) and `kappaSquare_of_headSquare_junctionPrime`
  (`Cattrace.Paper.UmbraSquareBWeak.UBridge.URoute`);
* `uSquare_of_prod_of_runitTensor` — the product and (Ξ₁₂) at the two pairs `(R, dR.dual)`, `(S, dS.dual)` and the pieces of the two
  instances `KappaPieces dR dS M N`, `KappaPieces dS dR N M` give (U), by `uSquare_of_kappa`
  (`Cattrace.Paper.UmbraSquareBWeak.UBridge.USigmaSquare`);
* `uSquare_of_prod_of_runit_pairs` — the same with (Ξ₁), (Ξ₂) at the two pairs in the place of (Ξ₁₂).

**The class.** Typed over `SymmetricMonoidalBicategoryWeak`, and the theorems bind it.

**Source.** No document states them; the bridge (U) and its cut are made in this formalization.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S) (M : R ⟶ S) (N : S ⟶ R)

/-- **The pieces of one instance of (A-κ)** (the product + one combined leaf per dual pair): the junction in
leaf form, four block squares of the head square, the modification fact of the `ζ`-defect and the five statements of the source
pass — each a named proposition, proved in its own module. -/
structure KappaPieces : Prop where
  /-- (J′), leaf form: the junction of the two tails. -/
  junction : TailJunctionPrime dR dS
  /-- (LA): the transport block of the left side of (HEAD′). -/
  headTransport : HeadTransportSquare dR dS M N
  /-- (LB): the source cells of the mirror opening. -/
  headSourceCellsMirror : HeadSourceCellsMirrorSquare dR dS M N
  /-- (RA): the zigzag block of the right side of (HEAD′). -/
  headZigzag : HeadZigzagSquare dR dS M N
  /-- (RB): the source cells of the lower opening. -/
  headSourceCellsLower : HeadSourceCellsLowerSquare dR dS M N
  /-- The `ζ`-defect at a tensor is a modification in its second variable, at the box `M`. -/
  defectNatural : UnitZetaTensorDefectNatural dR.dual M
  /-- (T1): the unit core of the source pass up to the `ζ`-defect on its crossing. -/
  coreDefect : SourcePassCoreDefect dR.dual S
  /-- (M-c′): the mirror route of the source pass is natural in the second source. -/
  mirrorNatural : SourcePassMirrorNatural (headSrc dR M) (headSrc dS N)
  /-- (L-c′): the lower route of the source pass is natural in the second source. -/
  lowerNatural : SourcePassLowerNatural (headSrc dR M) (headSrc dS N)
  /-- (M-c): the mirror route at `c' = 𝟙 I` is the core's mirror route behind the source. -/
  mirrorCore : SourcePassMirrorCore (headSrc dR M)
  /-- (L-c): the lower route at `c' = 𝟙 I` is the core's lower route behind the source. -/
  lowerCore : SourcePassLowerCore (headSrc dR M)

/-- **(H5) of the head square from the product and the junction's leaf.** -/
theorem sourcePassSquare_headSrc_of_prod_of_runitTensor (hP : UnitSyllepsisProduct R dR.dual)
    (hΞ : BraidNatRunitTensorWeak R dR.dual) (h : KappaPieces dR dS M N) :
    SourcePassSquare (headSrc dR M) (headSrc dS N) :=
  sourcePassSquare_of_prod_of_runitTensor dR.coev M (headSrc dS N) hP hΞ h.defectNatural h.coreDefect h.mirrorNatural
    h.lowerNatural h.mirrorCore h.lowerCore

/-- **(HEAD′) from the product and the junction's leaf.** -/
theorem kappaHeadSquarePrime_of_prod_of_runitTensor (hP : UnitSyllepsisProduct R dR.dual)
    (hΞ : BraidNatRunitTensorWeak R dR.dual) (h : KappaPieces dR dS M N) : KappaHeadSquarePrime dR dS M N :=
  kappaHeadSquarePrime_of_four dR dS M N h.headTransport h.headSourceCellsMirror h.headZigzag h.headSourceCellsLower
    (sourcePassSquare_headSrc_of_prod_of_runitTensor dR dS M N hP hΞ h)

/-- **(A-κ) from the product and the junction's leaf.** -/
theorem kappaSquare_of_prod_of_runitTensor (hP : UnitSyllepsisProduct R dR.dual) (hΞ : BraidNatRunitTensorWeak R dR.dual)
    (h : KappaPieces dR dS M N) : KappaSquare dR dS M N :=
  kappaSquare_of_headSquare_junctionPrime dR dS M N h.junction
    (kappaHeadSquare_of_prime dR dS M N (kappaHeadSquarePrime_of_prod_of_runitTensor dR dS M N hP hΞ h))

/-- **(U) from the product and one combined unit leaf per dual pair**, and the pieces of the two instances of (A-κ). -/
theorem uSquare_of_prod_of_runitTensor (hP : UnitSyllepsisProduct R dR.dual) (hP' : UnitSyllepsisProduct S dS.dual)
    (hΞ : BraidNatRunitTensorWeak R dR.dual) (hΞ' : BraidNatRunitTensorWeak S dS.dual)
    (h : KappaPieces dR dS M N) (h' : KappaPieces dS dR N M) : USquare dR dS M N :=
  uSquare_of_kappa dR dS M N (kappaSquare_of_prod_of_runitTensor dR dS M N hP hΞ h)
    (kappaSquare_of_prod_of_runitTensor dS dR N M hP' hΞ' h')

/-- **(U) from the product and the two unit statements (Ξ₁), (Ξ₂) at the two pairs** (the combination is
`braidNatRunitTensor_of_pair`). -/
theorem uSquare_of_prod_of_runit_pairs (hP : UnitSyllepsisProduct R dR.dual) (hP' : UnitSyllepsisProduct S dS.dual)
    (h₁ : BraidNatRunitWeak R dR.dual) (h₂ : BraidUnitUTensorWeak R dR.dual)
    (h₁' : BraidNatRunitWeak S dS.dual) (h₂' : BraidUnitUTensorWeak S dS.dual)
    (h : KappaPieces dR dS M N) (h' : KappaPieces dS dR N M) : USquare dR dS M N :=
  uSquare_of_prod_of_runitTensor dR dS M N hP hP' (braidNatRunitTensor_of_pair R dR.dual h₁ h₂)
    (braidNatRunitTensor_of_pair S dS.dual h₁' h₂') h h'

end ShadowEventsUpper

end Cattrace
