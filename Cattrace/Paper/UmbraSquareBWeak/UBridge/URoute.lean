import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaAssembly
import Cattrace.Paper.UmbraSquareBWeak.UBridge.USigmaSquare
import Cattrace.Paper.UmbraSquareBWeak.UBridge.SinksPastBlockProof
import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Necklace

/-!
# The bridge (U) from two head squares and two junctions

Two theorems, proved, no `sorry` (proved by SHEAF G4 hand UE, 2026-12-02), in the namespace `Cattrace.ShadowEventsUpper`, over a symmetric weak
monoidal bicategory. Throughout, `dR : ShadowEventsUpper R` and `dS : ShadowEventsUpper S` are RAW upper shadow events
(`Cattrace.Bicategory.Monoidal.ShadowEvents.Upper`; no triangle 2-cell is assumed): `R' = dR.dual`, `c_R = dR.coev : I ⟶ R' ⊗ R` the source,
`e_R = dR.ev : R ⊗ R' ⟶ I` the sink, and the same for `S`; `M : R ⟶ S` and `N : S ⟶ R` are boxes (arbitrary 1-cells); `b` is the braiding,
`b_{(f,g)} = braidNat f g` its pseudonaturality cell, `ν` the syllepsis, `I` the unit 0-cell, `U_X` the identity 1-cell, `⊙` composition in
diagrammatic order.

**The letters.** (U) is the proposition `USquare dR dS M N` of `Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement`: the raw upper rearrangement
`gammaUpper dR dS M N` is the raw lower rearrangement `ShadowEvents.gammaLower` at the braided events `dR.braided`, `dS.braided`, between the zigzag
comparisons and the two openings by the syllepsis. (A-κ) is the proposition `KappaSquare dR dS M N` of
`Cattrace.Paper.UmbraSquareBWeak.UBridge.Necklace`, the opening square: the mirror opening `kappaMirror dR dS M N`, carried to the lower necklace by
the necklace bridge `neckBridge dR dS M N`, is the lower opening at the braided events followed by a whole lower swap. (HEAD) is
`KappaHeadSquare dR dS M N τ` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaAssembly`), the head square of (A-κ) for a tail cell `τ`; here `τ` is
the slide chain `tailBridgeSlidesB dR dS`. (J′) is `TailJunctionPrime dR dS`, the equation `tailSlidePrime dR dS = tailFramesPrime dR dS` (the three
of `Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction`). The declaration docstrings use these names.

* `kappaSquare_of_headSquare_junctionPrime hJ h : KappaSquare dR dS M N`, for `hJ : TailJunctionPrime dR dS` and
  `h : KappaHeadSquare dR dS M N (tailBridgeSlidesB dR dS)` — (A-κ) from (HEAD) at the slide chain and (J′): `kappaSquare_of_headSquare_junction`
  (`Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaAssembly`) at `tailJunction_of_junctionPrime dR dS hJ`
  (`Cattrace.Paper.UmbraSquareBWeak.UBridge.SinksPastBlockProof`).
* `uSquare_of_headSquares_junctionPrimes hJ hJ' h h' : USquare dR dS M N`, for `hJ : TailJunctionPrime dR dS`, `hJ' : TailJunctionPrime dS dR`,
  `h : KappaHeadSquare dR dS M N (tailBridgeSlidesB dR dS)`, `h' : KappaHeadSquare dS dR N M (tailBridgeSlidesB dS dR)` — (U) from the two head
  squares and the two junctions: `uSquare_of_kappa` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.USigmaSquare`) at the two instances of (A-κ) that the
  first theorem gives, at `(dR, dS, M, N)` and at `(dS, dR, N, M)`.

**The class.** Both theorems bind `SymmetricMonoidalBicategoryWeak B`; the proofs are applications of the three theorems named above.

**Source.** No document states them.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S) (M : R ⟶ S) (N : S ⟶ R)

/-- **(A-κ) from the head square at the slide chain and (J′).** -/
theorem kappaSquare_of_headSquare_junctionPrime (hJ : TailJunctionPrime dR dS)
    (h : KappaHeadSquare dR dS M N (tailBridgeSlidesB dR dS)) : KappaSquare dR dS M N :=
  kappaSquare_of_headSquare_junction dR dS M N (tailJunction_of_junctionPrime dR dS hJ) h

/-- **(U) from the two head squares and the two junctions (J′)**. -/
theorem uSquare_of_headSquares_junctionPrimes (hJ : TailJunctionPrime dR dS) (hJ' : TailJunctionPrime dS dR)
    (h : KappaHeadSquare dR dS M N (tailBridgeSlidesB dR dS))
    (h' : KappaHeadSquare dS dR N M (tailBridgeSlidesB dS dR)) : USquare dR dS M N :=
  uSquare_of_kappa dR dS M N (kappaSquare_of_headSquare_junctionPrime dR dS M N hJ h)
    (kappaSquare_of_headSquare_junctionPrime dS dR N M hJ' h')

end ShadowEventsUpper

end Cattrace
