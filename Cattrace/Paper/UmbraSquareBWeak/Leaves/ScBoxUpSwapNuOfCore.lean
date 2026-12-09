import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement
import Cattrace.Bicategory.Monoidal.UnitEndomorphismCategoryWeak
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScBoxUpSwapNu
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxNatSymmetry
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScBoxSeamCore
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# `ScBoxUpSwapNu d s f g` from `ScalarBoxNatSymmetry` and `ScBoxSeamCore`

One theorem, proved, no `sorry` (proved by SHEAF G4 hand RF3, 2026-12-02):

`ShadowEventsUpper.scBoxUpSwapNu_of_core d s f g :
   ScalarBoxNatSymmetry s (d.sh (f ≫ g)) → ScBoxSeamCore d s f g → ScBoxUpSwapNu d s f g`

for `d : ShadowEventsUpper A` (a 0-cell `d.dual` and two arbitrary 1-cells `d.coev`, `d.ev`), a scalar `s : I ⟶ I` and boxes
`f : A ⟶ X`, `g : X ⟶ A`. The three propositions are those of their statement modules, unchanged:

* `ScBoxUpSwapNu d s f g` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScBoxUpSwapNu`; "(S2)" in the declaration docstring):
  the right scalar box leaves the upper word of `d` at its head (`Cattrace.ScalarBox.scBoxUp`), the braiding `β_ s W` of `B(I, I)` carries the
  scalar behind the word `W = d.sh (f ⊙ g)`, and this is the exit of the box at the end of the braided lower word (`Cattrace.ScalarBox.scBox`),
  between the two `d.nuOpen⁻¹`;
* `ScBoxSeamCore d s f g` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScBoxSeamCore`; "(C)"): the same equation with, in the
  place of `β_ s W`, the centrality `Cattrace.ScalarBox.scalarBoxNat W s` of the box at `W` between `Cattrace.ScalarBox.scalarBoxUnit s` inverted and
  `Cattrace.ScalarBox.scalarBoxUnit s`;
* `ScalarBoxNatSymmetry s W` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxNatSymmetry`; "(G)"): `β_ s W` IS that
  centrality between the two unit cells of the box.

## The proof

One rewriting: the second hypothesis with `β_ s W` put back by the first.

## The class

The theorem binds `SymmetricMonoidalBicategoryWeak`, the class over which `ScBoxUpSwapNu` and `ScBoxSeamCore` are typed;
`ScalarBoxNatSymmetry` is typed over `MonoidalBicategoryWeak` and is read here at the instance the symmetric class gives.

## The consumer

The assembly of the route (a later module) applies it at the two theorems
`MonoidalBicategory.scalarBoxNatSymmetry` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxNatSymmetryProof`) and
`ShadowEventsUpper.scBoxSeamCore` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScBoxSeamCoreProof`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}

/-- **`ScBoxUpSwapNu` from `ScalarBoxNatSymmetry` and `ScBoxSeamCore`**: one rewriting. -/
theorem scBoxUpSwapNu_of_core (d : ShadowEventsUpper A) (s : unitObj B ⟶ unitObj B) {X : B} (f : A ⟶ X) (g : X ⟶ A)
    (hG : ScalarBoxNatSymmetry s (d.sh (f ≫ g))) (hC : ScBoxSeamCore d s f g) : ScBoxUpSwapNu d s f g := by
  unfold ScalarBoxNatSymmetry at hG
  unfold ScBoxSeamCore at hC
  unfold ScBoxUpSwapNu
  rw [hG]
  exact hC

end ShadowEventsUpper

end Cattrace
