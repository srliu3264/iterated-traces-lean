import Cattrace.Paper.UmbraSquareBWeak.RightPullbackOfSquares
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScBoxSinkTarget
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ZigScalarBoxSink
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ZigScalarBoxSinkOfSquares
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSquares
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSqLunitInv
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSqBlock
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSqAssoc
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSqTensorLeft
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSqRunit
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.UmbraSquareBWeak.ScalarBoxSquareTrade

/-!
# `ZigScalarBoxSink c e s` and `ScBoxSinkTarget dR dS s M N` — the two theorems

Two theorems, proved, no `sorry` (proved by SHEAF G4 hand RF3, 2026-12-02):

* `TwoDualizableData.zigScalarBoxSink (c : I ⟶ A ⊗ A') (e : A' ⊗ A ⟶ I) (s : I ⟶ I) : ZigScalarBoxSink c e s` — for arbitrary 1-cells
  `c`, `e`: the right scalar box carried out of the sink of the lower zigzag `Z(c, e)` and through the zigzag is the sink 2-cell
  `bigSqSinkScalar e s` followed by `Cattrace.ScalarBox.zigScalar c e s` (the proposition of
  `Cattrace.Paper.UmbraSquareBWeak.Leaves.ZigScalarBoxSink`; "(F2)" in the declaration docstring);
* `TwoDualizableData.scBoxSinkTarget (dR : ShadowEvents R) (dS : ShadowEvents S) (s : I ⟶ I) (M : R ⟶ S) (N : S ⟶ R) :
  ScBoxSinkTarget dR dS s M N` — the same comparison inside the lower word of `dS` (the proposition of
  `Cattrace.Paper.UmbraSquareBWeak.ScalarBoxSquareTrade`).

## The proofs

`zigScalarBoxSink` is `zigScalarBoxSink_of_squares` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ZigScalarBoxSinkOfSquares`)
applied to the five squares of the scalar box at the factors `L•`, `c ⊗ U`, `a`, `U ⊗ e`, `R` of the lower zigzag (propositions of
`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSquares`, numbered (Q1)–(Q5) there), each a theorem:
`scalarBoxSqLunitInv` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSqLunitInv`), `scalarBoxSqBlock`
(`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSqBlock`), `scalarBoxSqAssoc`
(`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSqAssoc`), `scalarBoxSqTensorLeft`
(`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSqTensorLeft`), `scalarBoxSqRunit`
(`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSqRunit`).

`scBoxSinkTarget` is `scBoxSinkTarget_of_zigScalarBoxSink` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScBoxSinkTarget`)
applied to `zigScalarBoxSink dR.coev dR.ev s`.

## The class

Both theorems bind `SymmetricMonoidalBicategoryWeak`, the class over which the propositions are typed. No syllepsis occurs, and
no 2-cell of a duality datum.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(F2)** `ZigScalarBoxSink c e s` for raw events: the scalar box enters the sink of the lower zigzag = it passes the zigzag. -/
theorem zigScalarBoxSink {A A' : B} (c : unitObj B ⟶ A ⊗ A') (e : A' ⊗ A ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) :
    ZigScalarBoxSink c e s :=
  zigScalarBoxSink_of_squares c e s (scalarBoxSqLunitInv A s) (scalarBoxSqBlock c A s) (scalarBoxSqAssoc A A' A s)
    (scalarBoxSqTensorLeft A e s) (scalarBoxSqRunit A s)

/-- **The theorem** `ScBoxSinkTarget dR dS s M N`. -/
theorem scBoxSinkTarget {R S : B} (dR : ShadowEvents R) (dS : ShadowEvents S) (s : unitObj B ⟶ unitObj B) (M : R ⟶ S)
    (N : S ⟶ R) : ScBoxSinkTarget dR dS s M N :=
  scBoxSinkTarget_of_zigScalarBoxSink dR dS s M N (zigScalarBoxSink dR.coev dR.ev s)

end TwoDualizableData

end Cattrace
