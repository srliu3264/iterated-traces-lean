import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger
import Cattrace.Paper.UmbraSquareBWeak.ScalarBoxSquareTrade
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The right scalar box enters the sink of the lower zigzag = it passes the zigzag — STATEMENT ONLY

One named PROPOSITION, `ZigScalarBoxSink c e s`; this module holds no theorem and no `sorry` (typed by SHEAF G4 hand RF2,
2026-12-02).

## In words

`I` is the unit 0-cell, `U_X` the identity 1-cell, `a` the associator, `L•` the adjoint inverse of the left unitor, `R` the right
unitor. For two 1-cells `c : I ⟶ A ⊗ A'` (a source) and `e : A' ⊗ A ⟶ I` (a sink) — arbitrary 1-cells, no duality datum — the lower
zigzag is `Z(c, e) = L•_A ⊙ (c ⊗ U_A) ⊙ a_{A,A',A} ⊙ (U_A ⊗ e) ⊙ R_A : A ⟶ A` (`MonoidalBicategory.triangleOneCell c e`). For a scalar
`s : I ⟶ I`, `[s]_A` is the right scalar box (`Cattrace.ScalarBox.scalarBox`, `Cattrace.Bicategory.Monoidal.ScalarBox`).

`ZigScalarBoxSink c e s` is an equation of 2-cells `Z(c, (U_{A'} ⊗ [s]_A) ⊙ e) ⟶ Z(c, e) ⊙ [s]_A`:

* left: the box is carried out of the sink of the zigzag to its front — the inverse of
  `Cattrace.ZigzagBraided.passLoSnk [s]_A c e : [s]_A ⊙ Z(c, e) ≅ Z(c, (U_{A'} ⊗ [s]_A) ⊙ e)`
  (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger`) —, then passes the whole zigzag by its centrality
  `Cattrace.ScalarBox.scalarBoxNat Z(c, e) s`;
* right: the 2-cell `κ = bigSqSinkScalar e s : (U_{A'} ⊗ [s]_A) ⊙ e ≅ e ⊙ s` (`Cattrace.Paper.UmbraSquareBWeak.ScalarBoxSquareTrade`:
  the box under `U ⊗ −`, its centrality at `e`, the box at `I` read as the scalar) in the sink slot of the zigzag
  (`Cattrace.ZigzagBraided.zbLoMapSnk c κ`, `Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic`), then
  `Cattrace.ScalarBox.zigScalar c e s : Z(c, e ⊙ s) ≅ Z(c, e) ⊙ [s]_A` (the scalar tail of the sink read as the box behind the zigzag).

The declaration docstring calls the proposition (F2).

## The class

The proposition is typed over `SymmetricMonoidalBicategoryWeak`, the class of this module's variables. No braiding cell and no
syllepsis occur in it.

## Its proof and its consumer

`TwoDualizableData.zigScalarBoxSink_of_squares`
(`Cattrace.Paper.UmbraSquareBWeak.Leaves.ZigScalarBoxSinkOfSquares`) derives it from the five squares of
`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSquares`; `TwoDualizableData.zigScalarBoxSink`
(`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScBoxSinkTargetClosed`) is the theorem. It is used by
`TwoDualizableData.scBoxSinkTarget_of_zigScalarBoxSink` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScBoxSinkTarget`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(F2): the scalar box into the sink of the lower zigzag** (a proposition; raw events; no rotation):
`passLoSnk([s], c, e)⁻¹ ; scalarBoxNat(Z(c, e), s) = Z(c, κ) ; zigScalar(c, e, s)`, 2-cells `Z(c, (U ⊗ [s]) ⊙ e) ⟹ Z(c, e) ⊙ [s]`.
-/
def ZigScalarBoxSink {A A' : B} (c : unitObj B ⟶ A ⊗ A') (e : A' ⊗ A ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) : Prop :=
  (Cattrace.ZigzagBraided.passLoSnk (Cattrace.ScalarBox.scalarBox (X := A) s) c e).inv ≫
      (Cattrace.ScalarBox.scalarBoxNat (MonoidalBicategory.triangleOneCell c e) s).hom =
    Cattrace.ZigzagBraided.zbLoMapSnk c (bigSqSinkScalar e s).hom ≫ (Cattrace.ScalarBox.zigScalar c e s).hom

end TwoDualizableData

end Cattrace
