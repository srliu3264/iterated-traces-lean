import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The seam square of the scalar box: the box leaves the upper word at its head = it leaves the braided lower word at its end (statement)

One proposition; nothing is proved here (typed by SHEAF G4 hand RF3, 2026-12-02):

`ShadowEventsUpper.ScBoxSeamCore d s f g : Prop`, for upper events `d = (A', c', e')` (`d : ShadowEventsUpper A`, no dualizable
datum), a scalar `s : I ⟶ I` and boxes `f : A ⟶ X`, `g : X ⟶ A`.

Write `[s] = Cattrace.ScalarBox.scalarBox s` for the right scalar box, `b' = b_{A',A}`, `b = b_{A,A'}` for the braidings, `ν` for the syllepsis
and `W = d.sh (f ≫ g)` for the upper shadow word of the box `f ⊙ g`. The proposition is an equation of 2-cells from the lower shadow
word of the braided events `d.braided` at the box `f ⊙ [s] ⊙ g` to `W ⊙ s`:

`(d.nuOpen (f ≫ ([s] ≫ g))).inv ≫ (Cattrace.ScalarBox.scBoxUp d.coev d.ev s f g).hom ≫ (Cattrace.ScalarBox.scalarBoxUnit s).inv ▷ W ≫ (Cattrace.ScalarBox.scalarBoxNat W s).hom ≫
   W ◁ (Cattrace.ScalarBox.scalarBoxUnit s).hom = (Cattrace.ScalarBox.scBox d.braided.coev d.braided.ev s f g).hom ≫ (d.nuOpen (f ≫ g)).inv ▷ s`.

Left: the two braidings before the sink are closed (`nuOpen` inverted, `Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement`), the scalar
box leaves the upper word at its HEAD (`Cattrace.ScalarBox.scBoxUp`), is read as the box at `I` again (`Cattrace.ScalarBox.scalarBoxUnit` inverted) and passes the
whole word `W` by its centrality `Cattrace.ScalarBox.scalarBoxNat W s`. Right: the scalar box leaves the braided lower word at its END (`Cattrace.ScalarBox.scBox`),
then the two braidings are closed. The cells of the scalar box are those of `Cattrace.Bicategory.Monoidal.ScalarBox`.

The proposition is `ScBoxUpSwapNu d s f g` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScBoxUpSwapNu`) with the symmetry of the
scalars at `(s, W)` replaced by the centrality of the scalar box at `W`.

**The class.** Typed over `SymmetricMonoidalBicategoryWeak`.

**Source.** No document states it. It is proved in `Cattrace.Paper.UmbraSquareBWeak.Leaves.ScBoxSeamCoreProof`; with the
proposition `ScalarBoxNatSymmetry` it gives `ScBoxUpSwapNu d s f g` by `scBoxUpSwapNu_of_core`
(`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScBoxUpSwapNuOfCore`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}

/-- **The seam square of the scalar box** (a proposition; raw upper events; NOT proved here):
`nuOpen(f ⊙ ([s] ⊙ g))⁻¹ ; scBoxUp(c′, e′, s, f, g) ; (scalarBoxUnit⁻¹ ▷ W ; scalarBoxNat W s ; W ◁ scalarBoxUnit) =
scBox(c′ b′, b′ e′, s, f, g) ; nuOpen(f ⊙ g)⁻¹ ▷ s`, `W = Sh°(f ⊙ g)`. -/
def ScBoxSeamCore (d : ShadowEventsUpper A) (s : unitObj B ⟶ unitObj B) {X : B} (f : A ⟶ X) (g : X ⟶ A) : Prop :=
  (d.nuOpen (f ≫ (Cattrace.ScalarBox.scalarBox s ≫ g))).inv ≫ (Cattrace.ScalarBox.scBoxUp d.coev d.ev s f g).hom ≫
      (Cattrace.ScalarBox.scalarBoxUnit s).inv ▷ d.sh (f ≫ g) ≫ (Cattrace.ScalarBox.scalarBoxNat (d.sh (f ≫ g)) s).hom ≫
      d.sh (f ≫ g) ◁ (Cattrace.ScalarBox.scalarBoxUnit s).hom =
    (Cattrace.ScalarBox.scBox d.braided.coev d.braided.ev s f g).hom ≫ (d.nuOpen (f ≫ g)).inv ▷ s

end ShadowEventsUpper

end Cattrace
