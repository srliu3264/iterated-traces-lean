import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxUnit
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# Five squares: the centrality of the right scalar box at the five structural 1-cells of the lower zigzag — STATEMENTS ONLY

Five named PROPOSITIONS; this module holds no theorem and no `sorry` (typed by SHEAF G4 hand RF2, 2026-12-02). Each is proved in a
module of its own: `Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSqLunitInv`,
`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSqBlock`, `Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSqAssoc`,
`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSqTensorLeft`,
`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSqRunit`.

## In words

`I` is the unit 0-cell, `U_X` the identity 1-cell, `a` the associator, `L•` the adjoint inverse of the left unitor, `R` the right
unitor and `R•` its adjoint inverse. Notation of the declaration docstrings (cells of
`Cattrace.Bicategory.Monoidal.ScalarBox`):

* `[s]_X = Cattrace.ScalarBox.scalarBox (X := X) s = R•_X ⊙ (U_X ⊗ s) ⊙ R_X`, the right scalar box of a scalar `s : I ⟶ I` at `X`;
* `sbn = Cattrace.ScalarBox.scalarBoxNat`, the centrality of the box: `sbn(g) : [s]_X ⊙ g ≅ g ⊙ [s]_Y` for `g : X ⟶ Y`;
* `STL X Y s = Cattrace.ScalarBox.scalarBoxTensorLeft X Y s : U_X ⊗ [s]_Y ≅ [s]_{X ⊗ Y}`, the box under `U_X ⊗ −` read as the box of the tensor.

The lower zigzag of a source `c` and a sink `e` is `Z(c, e) = L• ⊙ (c ⊗ U) ⊙ a ⊙ (U ⊗ e) ⊙ R`. Each proposition says: the centrality of
the box at one of these five 1-cells `w` is the structural naturality cell of `w` at the 1-cell `[s]`, between two `STL` readings.
The declaration docstrings number them (Q1)–(Q5):

* (Q1) `ScalarBoxSqLunitInv A s` — at `L•_A`: `sbn(L•_A)` is the pseudonaturality cell of `L•` at `[s]_A`
  (`lunitInvNaturality`), then `L•_A ◁ STL(I, A)`.
* (Q2) `ScalarBoxSqBlock c W s` — at `c ⊗ U_W`: `STL(X, W) ▷ (c ⊗ U_W)`, then `sbn(c ⊗ U_W)`, is the interchange of the blocks `c`
  and `[s]_W` (`blockInterchange c [s]_W`), then `(c ⊗ U_W) ◁ STL(Y, W)`.
* (Q3) `ScalarBoxSqAssoc X Y Z s` — at `a_{X,Y,Z}`: `STL(X ⊗ Y, Z) ▷ a`, then `sbn(a)`, is the pseudonaturality cell of `a` at
  `(U_X, U_Y, [s]_Z)` with a unit constraint of `⊗` (`Cattrace.ZigzagBraided.zpAssocIdLeft X Y [s]_Z`,
  `Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger`), then `a ◁ ((U_X ⊗ STL(Y, Z)) ; STL(X, Y ⊗ Z))`.
* (Q4) `ScalarBoxSqTensorLeft X e s` — at `U_X ⊗ e`: `STL(X, V) ▷ (U_X ⊗ e)`, then `sbn(U_X ⊗ e)`, is `U_X ⊗ sbn(e)` between the
  two tensorators `tensorLeftComp`, then `(U_X ⊗ e) ◁ STL(X, V')`.
* (Q5) `ScalarBoxSqRunit A s` — at `R_A`: `STL(A, I) ▷ R_A`, then `sbn(R_A)`, is `(U_A ⊗ Cattrace.ScalarBox.scalarBoxUnit s) ▷ R_A` (the box at
  `I` read as the scalar), then `boxOfRunit A s` (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxUnit`: the bare block
  `(U_A ⊗ s) ⊙ R_A` read as the box behind `R_A`, by the unit of `R ⊣ R•`).

## The class

The five propositions are typed over `SymmetricMonoidalBicategoryWeak`, the class of this module's variables. Their cells are
those of the monoidal structure: no braiding, no syllepsis and no cell of a duality datum occur in them.

## The consumer

`TwoDualizableData.zigScalarBoxSink_of_squares` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ZigScalarBoxSinkOfSquares`)
derives from the five squares that the centrality of the box at the whole zigzag is the zigzag at a scalar-tailed sink.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(Q1)** the centrality of the scalar box at `L•_A` (a proposition): `sbn(L•_A) = L•_{[s]_A} ; L•_A ◁ STL(I, A)`, 2-cells
`[s]_A ⊙ L•_A ⟹ L•_A ⊙ [s]_{I ⊗ A}`. -/
def ScalarBoxSqLunitInv (A : B) (s : unitObj B ⟶ unitObj B) : Prop :=
  (Cattrace.ScalarBox.scalarBoxNat (lunitInv A) s).hom =
    (lunitInvNaturality (Cattrace.ScalarBox.scalarBox (X := A) s)).hom ≫
      lunitInv A ◁ (Cattrace.ScalarBox.scalarBoxTensorLeft (unitObj B) A s).hom

/-- **(Q2)** the centrality of the scalar box at `c ⊗ U_W` (a proposition), 2-cells `(U_X ⊗ [s]_W) ⊙ (c ⊗ U_W) ⟹ (c ⊗ U_W) ⊙ [s]_{Y ⊗ W}`.
-/
def ScalarBoxSqBlock {X Y : B} (c : X ⟶ Y) (W : B) (s : unitObj B ⟶ unitObj B) : Prop :=
  (Cattrace.ScalarBox.scalarBoxTensorLeft X W s).hom ▷ (c ⊗ₘ 𝟙 W) ≫ (Cattrace.ScalarBox.scalarBoxNat (c ⊗ₘ 𝟙 W) s).hom =
    (blockInterchange c (Cattrace.ScalarBox.scalarBox (X := W) s)).hom ≫ (c ⊗ₘ 𝟙 W) ◁ (Cattrace.ScalarBox.scalarBoxTensorLeft Y W s).hom

/-- **(Q3)** the centrality of the scalar box at the associator `a_{X,Y,Z}` (a proposition), 2-cells
`(U_{X ⊗ Y} ⊗ [s]_Z) ⊙ a ⟹ a ⊙ [s]_{X ⊗ (Y ⊗ Z)}`. -/
def ScalarBoxSqAssoc (X Y Z : B) (s : unitObj B ⟶ unitObj B) : Prop :=
  (Cattrace.ScalarBox.scalarBoxTensorLeft (X ⊗ Y) Z s).hom ▷ assoc X Y Z ≫ (Cattrace.ScalarBox.scalarBoxNat (assoc X Y Z) s).hom =
    (Cattrace.ZigzagBraided.zpAssocIdLeft X Y (Cattrace.ScalarBox.scalarBox (X := Z) s)).hom ≫
      assoc X Y Z ◁ ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (Cattrace.ScalarBox.scalarBoxTensorLeft Y Z s).hom) ≫
        (Cattrace.ScalarBox.scalarBoxTensorLeft X (Y ⊗ Z) s).hom)

/-- **(Q4)** the centrality of the scalar box at `U_X ⊗ e` (a proposition), 2-cells
`(U_X ⊗ [s]_V) ⊙ (U_X ⊗ e) ⟹ (U_X ⊗ e) ⊙ [s]_{X ⊗ V'}`. -/
def ScalarBoxSqTensorLeft (X : B) {V V' : B} (e : V ⟶ V') (s : unitObj B ⟶ unitObj B) : Prop :=
  (Cattrace.ScalarBox.scalarBoxTensorLeft X V s).hom ▷ (𝟙 X ⊗ₘ e) ≫ (Cattrace.ScalarBox.scalarBoxNat (𝟙 X ⊗ₘ e) s).hom =
    (tensorLeftComp X (Cattrace.ScalarBox.scalarBox (X := V) s) e).hom ≫
      (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (Cattrace.ScalarBox.scalarBoxNat e s).hom) ≫
      (tensorLeftComp X e (Cattrace.ScalarBox.scalarBox (X := V') s)).inv ≫
      (𝟙 X ⊗ₘ e) ◁ (Cattrace.ScalarBox.scalarBoxTensorLeft X V' s).hom

/-- **(Q5)** the centrality of the scalar box at `R_A` (a proposition), 2-cells `(U_A ⊗ [s]_I) ⊙ R_A ⟹ R_A ⊙ [s]_A`.
-/
def ScalarBoxSqRunit (A : B) (s : unitObj B ⟶ unitObj B) : Prop :=
  (Cattrace.ScalarBox.scalarBoxTensorLeft A (unitObj B) s).hom ▷ runit A ≫ (Cattrace.ScalarBox.scalarBoxNat (runit A) s).hom =
    (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (Cattrace.ScalarBox.scalarBoxUnit s).hom) ▷ runit A ≫ (boxOfRunit A s).hom

end TwoDualizableData

end Cattrace
