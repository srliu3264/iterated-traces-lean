import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.UnitEndomorphismCategoryWeak
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic

/-!
# The symmetry of `B(I, I)` is the centrality of the right scalar box at the unit object — STATEMENT ONLY

One named PROPOSITION, `MonoidalBicategory.ScalarBoxNatSymmetry s W`; this module holds no theorem and no `sorry`
(typed by SHEAF G4 hand RF3, 2026-12-02).

## In words

`I` is the unit 0-cell, `U_X` the identity 1-cell, `R` the right unitor and `R•` its adjoint inverse. For a scalar `s : I ⟶ I` the
right scalar box at `X` is `[s]_X = R•_X ⊙ (U_X ⊗ s) ⊙ R_X` (`Cattrace.ScalarBox.scalarBox`, `Cattrace.Bicategory.Monoidal.ScalarBox`); it is
central (`Cattrace.ScalarBox.scalarBoxNat g s : [s] ⊙ g ≅ g ⊙ [s]`: `R_g⁻¹`, the interchange of the blocks `g` and `s`, `R•_g⁻¹`), and at the unit
object it is the scalar (`Cattrace.ScalarBox.scalarBoxUnit s : [s]_I ≅ s`).

`ScalarBoxNatSymmetry s W`, for `s W : I ⟶ I`:

`(β_ s W).hom = (scalarBoxUnit s).inv ▷ W ≫ (scalarBoxNat W s).hom ≫ W ◁ (scalarBoxUnit s).hom`

— the braiding `β_ s W : s ⊙ W ≅ W ⊙ s` of the category `B(I, I)` (the scoped braided structure `unitEndBraidedCategoryWeak` of
`Cattrace.Bicategory.Monoidal.UnitEndomorphismCategoryWeak`: by definition the Eckmann–Hilton cell `unitEndSymmetryIso s W`) is
"read `s` as its box at `I`, pass `W` through the box by its centrality, read the box as `s` again". The declaration docstring
calls the proposition (G).

## The class

The proposition is typed over `MonoidalBicategoryWeak`: it names the braiding of the category `B(I, I)`, which that class gives,
and two cells of the scalar box. No braiding cell of `B` and no syllepsis occur in it. Its proof binds
`SymmetricMonoidalBicategoryWeak` (see below).

## Its proof and its consumer

`MonoidalBicategory.scalarBoxNatSymmetry` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxNatSymmetryProof`) proves it
over the symmetric class, from the landed description of the Eckmann–Hilton cell as stack and unstack
(`Cattrace.Bicategory.Monoidal.UnitEndomorphismSymmetryViaBraiding`). It is the first hypothesis of
`ShadowEventsUpper.scBoxUpSwapNu_of_core` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScBoxUpSwapNuOfCore`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **(G)** (a proposition; NOT proved here): the symmetry of `B(I, I)` at `(s, W)` is the centrality of the right scalar box at
`W : I ⟶ I`, between `scalarBoxUnit s` inverted and `scalarBoxUnit s`. -/
def ScalarBoxNatSymmetry (s W : unitObj B ⟶ unitObj B) : Prop :=
  (β_ s W).hom =
    (Cattrace.ScalarBox.scalarBoxUnit s).inv ▷ W ≫ (Cattrace.ScalarBox.scalarBoxNat W s).hom ≫ W ◁ (Cattrace.ScalarBox.scalarBoxUnit s).hom

end MonoidalBicategory

end Cattrace
