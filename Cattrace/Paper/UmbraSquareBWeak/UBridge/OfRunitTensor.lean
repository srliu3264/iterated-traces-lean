import Cattrace.Paper.UmbraSquareBWeak.UBridge.OfProductAndRunitTensor
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement
import Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisProductTheorem
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorTensor
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The bridge (U) from one combined unit leaf per dual pair: the product discharged

Two theorems, proved, no `sorry` (proved by SHEAF G4 hand UQ, 2026-12-02), for raw upper events `dR`, `dS` and arbitrary boxes
`M : R ⟶ S`, `N : S ⟶ R`. (U) is the bridge `USquare dR dS M N` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement`); (A-κ) is
`KappaSquare`, whose pieces are the structure `KappaPieces` of `Cattrace.Paper.UmbraSquareBWeak.UBridge.OfProductAndRunitTensor`.

* `uSquare_of_runitTensor` — the combined unit leaf, marked (Ξ₁₂), `BraidNatRunitTensorWeak`
  (`Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorTensor`) at the two dual pairs `(R, dR.dual)`, `(S, dS.dual)` and the pieces
  `KappaPieces dR dS M N`, `KappaPieces dS dR N M` of the two instances of (A-κ) give `USquare dR dS M N`.
* `uSquare_of_runit_pairs` — the same from the two unit statements marked (Ξ₁), (Ξ₂), `BraidNatRunitWeak` and `BraidUnitUTensorWeak`
  (`Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor`), at the two dual pairs.

**The class.** Typed over `SymmetricMonoidalBicategoryWeak`, and the theorems bind it.

**Proof.** `uSquare_of_prod_of_runitTensor` and `uSquare_of_prod_of_runit_pairs` of
`Cattrace.Paper.UmbraSquareBWeak.UBridge.OfProductAndRunitTensor`, with their two product hypotheses discharged by `unitSyllepsisProduct`
(`Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisProductTheorem`).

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

/-- **(U) from the combined leaf (Ξ₁₂) at the two dual pairs** and the pieces of the two instances of (A-κ). -/
theorem uSquare_of_runitTensor (hΞ : BraidNatRunitTensorWeak R dR.dual) (hΞ' : BraidNatRunitTensorWeak S dS.dual)
    (h : KappaPieces dR dS M N) (h' : KappaPieces dS dR N M) : USquare dR dS M N :=
  uSquare_of_prod_of_runitTensor dR dS M N (unitSyllepsisProduct R dR.dual) (unitSyllepsisProduct S dS.dual) hΞ hΞ' h h'

/-- **(U) from the unit statements (Ξ₁), (Ξ₂) at the two dual pairs** and the pieces of the two instances of (A-κ). -/
theorem uSquare_of_runit_pairs (h₁ : BraidNatRunitWeak R dR.dual) (h₂ : BraidUnitUTensorWeak R dR.dual)
    (h₁' : BraidNatRunitWeak S dS.dual) (h₂' : BraidUnitUTensorWeak S dS.dual)
    (h : KappaPieces dR dS M N) (h' : KappaPieces dS dR N M) : USquare dR dS M N :=
  uSquare_of_prod_of_runit_pairs dR dS M N (unitSyllepsisProduct R dR.dual) (unitSyllepsisProduct S dS.dual) h₁ h₂ h₁' h₂' h h'

end ShadowEventsUpper

end Cattrace
