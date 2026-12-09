import Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisProductBridge
import Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisHexProductProof
import Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisHexProduct
import Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisProduct
import Cattrace.Bicategory.Monoidal.Weak.UnitDefectsOfRunitTensor
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorZeta
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorTensor
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.UnitCrossingDefects

/-!
# The unit-syllepsis product for all 0-cells, and the mirror combined leaf from the combined leaf

Three theorems, proved, no `sorry` (proved by SHEAF G4 hand UQ, 2026-12-02); each is one application of facts of other modules.

* `unitSyllepsisProduct X Z : UnitSyllepsisProduct X Z` — the unit-syllepsis product, marked (PROD) in the declaration docstring
  (the proposition is stated in `Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisProduct`), for all 0-cells `X`, `Z`.
* `braidNatLunitTensor_of_runitTensor X Z : BraidNatRunitTensorWeak X Z → BraidNatLunitTensorWeak Z X` — the mirror combined unit
  leaf, marked (Ξ₃₅) (`Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorZeta`), at `(Z, X)` from the combined unit leaf, marked (Ξ₁₂)
  (`Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorTensor`), at `(X, Z)` alone.
* `unitZetaCrossingDefect_eq_refl_of_runitTensor X Z : BraidNatRunitTensorWeak X Z → unitZetaCrossingDefect Z X = Iso.refl _` — with
  the leaf (Ξ₁₂) at `(X, Z)`, the `ζ`-defect on the crossing `b_{Z,X}` (`Cattrace.Bicategory.Monoidal.Weak.UnitCrossingDefects`) is the
  identity.

**The class.** Typed over `SymmetricMonoidalBicategoryWeak`, and the theorems bind it.

**Proof.** The product: the landed bridge `unitSyllepsisProduct_of_hexProduct`
(`Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisProductBridge`), from the hexagon form `UnitSyllepsisHexProduct X Z` of the product to
`UnitSyllepsisProduct X Z`, applied to the landed `unitSyllepsisHexProduct X Z`
(`Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisHexProductProof`). The other two: `braidNatLunitTensor_of_prod_of_runitTensor` and
`unitZetaCrossingDefect_eq_refl_of_prod_of_runitTensor` of `Cattrace.Bicategory.Monoidal.Weak.UnitDefectsOfRunitTensor`, with their product
hypothesis discharged by the first theorem.

**Source.** No document states them; the product belongs to the treatment of the unit cells of the braiding in this formalization.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(PROD), the unit-syllepsis product, for all 0-cells.** -/
theorem unitSyllepsisProduct (X Z : B) : UnitSyllepsisProduct X Z :=
  unitSyllepsisProduct_of_hexProduct X Z (unitSyllepsisHexProduct X Z)

/-- The mirror combined leaf (Ξ₃₅) at `(Z, X)` from the combined leaf (Ξ₁₂) at `(X, Z)`. -/
theorem braidNatLunitTensor_of_runitTensor (X Z : B) (hL : BraidNatRunitTensorWeak X Z) : BraidNatLunitTensorWeak Z X :=
  braidNatLunitTensor_of_prod_of_runitTensor X Z (unitSyllepsisProduct X Z) hL

/-- With the combined leaf (Ξ₁₂) at `(X, Z)` the `ζ`-defect on the crossing `b_{Z,X}` is the identity. -/
theorem unitZetaCrossingDefect_eq_refl_of_runitTensor (X Z : B) (hL : BraidNatRunitTensorWeak X Z) :
    unitZetaCrossingDefect Z X = Iso.refl _ :=
  unitZetaCrossingDefect_eq_refl_of_prod_of_runitTensor X Z (unitSyllepsisProduct X Z) hL

end BraidedMonoidalBicategory

end Cattrace
