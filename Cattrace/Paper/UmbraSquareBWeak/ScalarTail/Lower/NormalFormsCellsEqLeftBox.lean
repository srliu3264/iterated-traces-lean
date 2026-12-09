import Cattrace.Bicategory.Monoidal.ScalarBoxLeft
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The left-box cells of the normal-forms chase are the cells of the left scalar box

Three theorems, each proved by `rfl`, no `sorry` (typed and proved by SHEAF G4 hand IN4, 2026-12-02). The module is typed over
`[SymmetricMonoidalBicategoryWeak B]`; no datum, no new cell.

`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells` defines, for the chase that proves the two normal forms of the two sides of
`big_square_weak` equal, the left scalar box `bigSqBoxLeft s = L•_X ⊙ (s ⊗ U_X) ⊙ L_X` of a scalar `s : I ⟶ I`, the unit
`bigSqLUnit X : 1 ≅ L_X ⊙ L•_X` of the left unitor, and the cell `bigSqZigHeadScalar c e s : Z(s ⊙ c, e) ≅ bigSqBoxLeft s ⊙ Z(c, e)` of the
lower zigzag at a scalar-headed source. `Cattrace.Bicategory.Monoidal.ScalarBoxLeft` defines the same three cells as
`MonoidalBicategory.scalarBoxL`, `MonoidalBicategory.lUnit` and `MonoidalBicategory.zigScalarHead`. The two sets of names are identified
here, so that a statement written with one set can be used with the other (by `rw` or `▸`):

* `bigSqBoxLeft_eq_scalarBoxL : bigSqBoxLeft s = scalarBoxL s`;
* `bigSqLUnit_eq_lUnit : bigSqLUnit X = lUnit X`;
* `bigSqZigHeadScalar_eq_zigScalarHead : bigSqZigHeadScalar c e s = zigScalarHead c e s`.

Each is a definitional equality: the two texts agree letter for letter. A later module of the route, on the scalar-head unit square,
rewrites with the third.

**Source.** No document states it; the statements have no content beyond the identification of two names for one cell.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The skeleton's left scalar box IS the kit's left scalar box `L•_X ⊙ (s ⊗ U_X) ⊙ L_X` (definitional). -/
theorem bigSqBoxLeft_eq_scalarBoxL {X : B} (s : unitObj B ⟶ unitObj B) :
    bigSqBoxLeft (X := X) s = scalarBoxL (X := X) s := rfl

/-- The skeleton's unit of `L` at `X` IS the kit's `lUnit X : 1 ≅ L_X ⊙ L•_X` (definitional). -/
theorem bigSqLUnit_eq_lUnit (X : B) : bigSqLUnit X = lUnit X := rfl

/-- The skeleton's cell `Z(s ≫ c, e) ≅ [s]_L ≫ Z(c, e)` (the lower zigzag at a scalar-headed source) IS the kit's `zigScalarHead c e s`
(definitional: the two texts agree letter for letter). -/
theorem bigSqZigHeadScalar_eq_zigScalarHead {A A' : B} (c : unitObj B ⟶ A ⊗ A') (e : A' ⊗ A ⟶ unitObj B)
    (s : unitObj B ⟶ unitObj B) : bigSqZigHeadScalar c e s = zigScalarHead c e s := rfl

end TwoDualizableData

end Cattrace
