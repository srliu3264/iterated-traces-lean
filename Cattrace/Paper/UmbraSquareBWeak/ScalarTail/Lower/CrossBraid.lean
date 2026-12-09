import Cattrace.Bicategory.Monoidal.ScalarBoxLeft
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The right scalar box across the braiding — STATEMENT ONLY

One named PROPOSITION, `TwoDualizableData.ScalarBoxCrossBraid A A' s`; this module holds no theorem and no `sorry` (typed by SHEAF G4
hand S1U, 2026-12-02). Generic at two 0-cells `A`, `A'` and a scalar `s : I ⟶ I`: no datum, no syllepsis cell, no triangle 2-cell of a
duality. The declaration docstring calls it (Ξ).

`I` is the unit 0-cell, `U_W` the identity 1-cell, `b` the braiding, `L_W`, `R_W` the unitors and `L•_W`, `R•_W` their adjoint inverses.
The RIGHT scalar box of `s` at `W` is `[s]_R^W = R•_W ⊙ (U_W ⊗ s) ⊙ R_W` (`Cattrace.ScalarBox.scalarBox s`), read to the right of two strands by
`Cattrace.ScalarBox.scalarBoxTensorLeft X Y s : U_X ⊗ [s]_R^Y ≅ [s]_R^{X⊗Y}` (both in `Cattrace.Bicategory.Monoidal.ScalarBox`). The LEFT scalar box
is `[s]_L^W = L•_W ⊙ (s ⊗ U_W) ⊙ L_W` (`scalarBoxL s`), read to the left of two strands by
`scalarBoxLTensorRight X Y s : [s]_L^X ⊗ U_Y ≅ [s]_L^{X⊗Y}` and central by `scalarBoxLNat g s : [s]_L ⊙ g ≅ g ⊙ [s]_L` (all three in
`Cattrace.Bicategory.Monoidal.ScalarBoxLeft`). The SWAP `bigSqBoxSwap W s : [s]_R^W ≅ [s]_L^W` reads the box on the other side of
the strand through the unit cell `u_W : b_{I,W} ⊙ R_W ≅ L_W` (`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells`).

* `ScalarBoxCrossBraid A A' s` — an equation of 2-cells `([s]_R^A ⊗ U_{A'}) ⊙ b_{A,A'} ⟹ b_{A,A'} ⊙ [s]_L^{A'⊗A}`.
  LEFT, three cells: the right box riding on `A` crosses by the pseudonaturality square of the braiding at the box
  (`braidNat [s]_R^A (𝟙 A')`); it is read to the right of both strands (`Cattrace.ScalarBox.scalarBoxTensorLeft A' A s`, behind `b_{A,A'}`); it is
  swapped to the left of both (`bigSqBoxSwap (A' ⊗ A) s`, behind `b_{A,A'}`).
  RIGHT, three cells: the box is swapped to the left of `A` first (`⊗` applied to `(bigSqBoxSwap A s, 𝟙)`) and read to the left of
  both strands (`scalarBoxLTensorRight A A' s`), both whiskered by `b_{A,A'}`; then it is carried through the braiding by the
  centrality of the left box (`scalarBoxLNat (braid A A') s`).

**The class.** Typed over `SymmetricMonoidalBicategoryWeak`.

**Source, and its proof (another module).** No document states it. `scalarBoxCrossBraid_of_runit`
(`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.CrossBraidBridge`) derives it from the proposition `BraidNatRunitWeak A A'` of
`Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor` (the braiding at the right unitor of its first variable) and from
`BigSqBoxSwapStrand (braid A A') s` (`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.SwapRegions`: the swap is natural in the strand).

**The consumer.** The assembly `scalarSwapHeadEnd_of_regions` of `Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.SwapRegions` takes
the proposition as a hypothesis at a 0-cell and the dual 0-cell of its datum.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(Ξ), the right scalar box across the braiding** (a proposition; NOT proved). 2-cells
`([s]_R^A ⊗ U_{A'}) ⊙ b_{A,A'} ⟹ b_{A,A'} ⊙ [s]_L^{A'⊗A}`.

Left: the right box riding on `A` crosses the seam by the pseudonaturality of the braiding (`braidNat [s]_R (𝟙 A')`), is read to the
right of both strands (`Cattrace.ScalarBox.scalarBoxTensorLeft A' A s`, Stay's `ρ`), and is swapped to the left of both (`bigSqBoxSwap (A' ⊗ A) s`,
through `u_{A'⊗A}`).
Right: the box is swapped to the left of `A` first (`bigSqBoxSwap A s ⊗ U_{A'}`, through `u_A`), read to the left of both strands
(`scalarBoxLTensorRight A A' s`, Stay's `λ`), and carried through the braiding by the centrality of the left box
(`scalarBoxLNat (braid A A') s`: pseudonaturality of `L`, `L•` and one interchange — no pseudonaturality of the braiding).

Triangle weights (`triangle`, `triangleDual`): `(0, 0) = (0, 0)` (no datum). Syllepsis cells: none (a statement of the braided
structure and the unit cell `u`). In the computable models the unit cells are invisible; the proof is the only check. -/
def ScalarBoxCrossBraid (A A' : B) (s : unitObj B ⟶ unitObj B) : Prop :=
  (braidNat (Cattrace.ScalarBox.scalarBox (X := A) s) (𝟙 A')).hom ≫
      braid A A' ◁ (Cattrace.ScalarBox.scalarBoxTensorLeft A' A s).hom ≫
      braid A A' ◁ (bigSqBoxSwap (A' ⊗ A) s).hom =
    ((tensorFun B).map₂ ((bigSqBoxSwap A s).hom ×ₘ 𝟙 (𝟙 A')) ≫ (scalarBoxLTensorRight A A' s).hom) ▷ braid A A' ≫
      (scalarBoxLNat (braid A A') s).hom

end TwoDualizableData

end Cattrace
