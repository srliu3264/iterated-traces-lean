import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.CrossBraidBridge
import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.SwapStrand
import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.SwapRegions
import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.LeftBoxComp
import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.CrossBraid
import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.UnitSquare
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink
import Cattrace.Paper.UmbraSquareBWeak.LeftSecondMergerOfSquares
import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Siblings

/-!
# The closing lines of the scalar-head unit square, with three regions as hypotheses

Three theorems, each an application of theorems of other modules; no `sorry` (typed and proved by SHEAF G4 hand S1W, 2026-12-02).

## In words

The labels of the declaration docstrings, each with the proposition it names:

* **(S1)** — the scalar-head unit square `TwoDualizableData.ScalarHeadUnitSquare d s X (bigSqOp d s)`
  (`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Siblings`, `Cattrace.Paper.UmbraSquareBWeak.LeftSecondMergerOfSquares`), for a 2-dualizable
  datum `d` of a 0-cell `A`, a scalar `s : I ⟶ I` and a box `X : A ⟶ A`;
* **(SWAP)** — `ShadowEvents.ScalarSwapHeadEnd (lowerEvents d) s X`, the swap of the two exits of a scalar box, and **(U-a)** —
  `UnitAxiomSnd d X`, the unit axiom of the raw rotation (both `Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.UnitSquare`);
* **(Ξ)** — `ScalarBoxCrossBraid A A' s`, the scalar box across the seam `b_{A,A'}`
  (`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.CrossBraid`);
* **(c1)**–**(c5)** — the five region statements `ScalarBoxLNatSymmetry`, `ScalarBoxLNatComp`, `ScalarBoxLNatTensorRight`,
  `BigSqBoxSwapStrand`, `BigSqBoxSwapUnit` of `Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.SwapRegions`;
* **the unit leaf (Ξ₁)** — `BraidNatRunitWeak X Z` (`Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor`): the pseudonaturality
  square of the braiding at `(R_X, U_Z)` is its split chain `braidNatRunitSplitW X Z`. It is a HYPOTHESIS of every theorem here;
  nothing else about the braiding at a unitor is assumed.

The theorems:

* `scalarBoxCrossBraid_of_braidNatRunit A A' s : BraidNatRunitWeak A A' → ScalarBoxCrossBraid A A' s` — (Ξ) from the unit leaf.
* `scalarSwapHeadEnd_of_runit_of_regions d s X` — (SWAP) from the unit leaf at `(A, A*)` (`A*` the dual of the datum) and the three
  regions (c1) at the word `sh X`, (c3) at `X`, (c5), in the instances `ScalarBoxLNatSymmetry s ((lowerEvents d).sh X)`,
  `ScalarBoxLNatTensorRight X d.dual s`, `BigSqBoxSwapUnit s`.
* `scalarHeadUnitSquare_of_runit_of_regions d s X` — (S1) from (U-a), the unit leaf and the same three regions.

## The class

The three theorems bind `SymmetricMonoidalBicategoryWeak`.

## Proofs

* `scalarBoxCrossBraid_of_braidNatRunit`: `scalarBoxCrossBraid_of_runit A A' s`
  (`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.CrossBraidBridge`), whose second hypothesis is the region (c4) at the braiding,
  `bigSqBoxSwap_strand (braid A A') s` (`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.SwapStrand`).
* `scalarSwapHeadEnd_of_runit_of_regions`: `ShadowEvents.scalarSwapHeadEnd_of_regions (lowerEvents d) s X`
  (`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.SwapRegions`) with (c2) three times by `scalarBoxLNat_comp`
  (`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.LeftBoxComp`), (c4) at the sink by `bigSqBoxSwap_strand`, (Ξ) by
  `scalarBoxCrossBraid_of_braidNatRunit A d.dual s`, and the three hypotheses.
* `scalarHeadUnitSquare_of_runit_of_regions`: `scalarHeadUnitSquare_of_parts d s X`
  (`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.UnitSquare`) at (U-a) and the previous theorem.

**Source.** No document states it; these are assembly lines of G4's direct route for the weak big square. The three regions are
discharged in the assembly of the route (a later module), and (U-a) is the theorem `unitAxiomSnd` of
`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.UnitAxiom`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section Bridge

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(Ξ) from the one unit leaf**: the bridge `scalarBoxCrossBraid_of_runit` with its region (c4) at `b_{A,A'}` discharged. -/
theorem scalarBoxCrossBraid_of_braidNatRunit (A A' : B) (s : unitObj B ⟶ unitObj B) (h₁ : BraidNatRunitWeak A A') :
    ScalarBoxCrossBraid A A' s :=
  scalarBoxCrossBraid_of_runit A A' s h₁ (bigSqBoxSwap_strand (braid A A') s)

end Bridge

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B} (d : TwoDualizableData A)

/-- **(SWAP) from the one unit leaf and the regions (c1), (c3), (c5)** (the three proved in other modules; (c2), (c4), (Ξ) discharged). -/
theorem scalarSwapHeadEnd_of_runit_of_regions (s : unitObj B ⟶ unitObj B) (X : A ⟶ A)
    (h₁ : BraidNatRunitWeak A d.dual)
    (hc1 : ScalarBoxLNatSymmetry s ((lowerEvents d).sh X))
    (hc3 : ScalarBoxLNatTensorRight X d.dual s)
    (hc5 : BigSqBoxSwapUnit s) :
    ShadowEvents.ScalarSwapHeadEnd (lowerEvents d) s X :=
  ShadowEvents.scalarSwapHeadEnd_of_regions (lowerEvents d) s X hc1 (scalarBoxLNat_comp _ _ s) (scalarBoxLNat_comp _ _ s)
    (scalarBoxLNat_comp _ _ s) hc3 (bigSqBoxSwap_strand _ s) hc5 (scalarBoxCrossBraid_of_braidNatRunit A d.dual s h₁)

/-- **(S1) from the unit triangle, the one unit leaf and the regions (c1), (c3), (c5)**. -/
theorem scalarHeadUnitSquare_of_runit_of_regions (s : unitObj B ⟶ unitObj B) (X : A ⟶ A)
    (hUa : UnitAxiomSnd d X) (h₁ : BraidNatRunitWeak A d.dual)
    (hc1 : ScalarBoxLNatSymmetry s ((lowerEvents d).sh X))
    (hc3 : ScalarBoxLNatTensorRight X d.dual s)
    (hc5 : BigSqBoxSwapUnit s) :
    ScalarHeadUnitSquare d s X (bigSqOp d s) :=
  scalarHeadUnitSquare_of_parts d s X hUa (scalarSwapHeadEnd_of_runit_of_regions d s X h₁ hc1 hc3 hc5)

end TwoDualizableData

end Cattrace
