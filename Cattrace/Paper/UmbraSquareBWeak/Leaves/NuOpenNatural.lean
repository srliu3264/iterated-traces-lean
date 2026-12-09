import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement
import Cattrace.Bicategory.Monoidal.ShadowEvents.UpperNatural
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerNatural
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The opening `nuOpen` is natural in the 2-cell of its box (statement)

One proposition; nothing is proved here (typed by SHEAF G4 hand RF, 2026-12-02):

`ShadowEventsUpper.NuOpenNaturalBox d (φ : f ⟶ f') : Prop := d.shMap φ ≫ (d.nuOpen f').hom = (d.nuOpen f).hom ≫ d.braided.shMap φ`.

`d : ShadowEventsUpper A` are upper events `(A', C', E')` — no dualizable datum is involved — and `φ` a 2-cell between boxes
`f f' : A ⟶ A`, not necessarily invertible. `d.nuOpen f` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement`) opens the upper shadow word
of `d` at the box `f` into the lower shadow word of the braided events `d.braided`: a left unitor inverted, the syllepsis
`ν_{A,A'}⁻¹` before the sink, associators. `d.shMap φ` is the upper word on a 2-cell of the box
(`Cattrace.Bicategory.Monoidal.ShadowEvents.UpperNatural`), `d.braided.shMap φ` the lower word at the braided events
(`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerNatural`). The proposition: the opening commutes with the
2-cells of the box.

**The class.** Typed over `SymmetricMonoidalBicategoryWeak`.

**Source.** No document states it. It is proved in `Cattrace.Paper.UmbraSquareBWeak.Leaves.NuOpenNaturalProof`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}

/-- **`nuOpen` is natural in the 2-cell of its box** (a proposition; raw upper events `d = (A', C', E')`, a 2-cell `φ : f ⟹ f'` of
`B(A, A)`, not necessarily invertible): `Sh°_d(φ) ; nuOpen(f') = nuOpen(f) ; Sh_{d^b}(φ)`, 2-cells
`C' ⊙ (b′ ⊙ ((f ⊗ U) ⊙ E')) ⟹ (C' ⊙ b′) ⊙ ((f' ⊗ U) ⊙ (b ⊙ (b′ ⊙ E')))`; `Sh°_d(φ) = ShadowEventsUpper.shMap d φ` (the upper word on a 2-cell
of the box), `Sh_{d^b}(φ) = ShadowEvents.shMap d.braided φ` (the lower word at the braided events).
Proof in words: `nuOpen(f)` is `C' ◁ b′ ◁ (f ⊗ U) ◁ W` followed by one associator, with `W = λ⁻¹ ; (ν_{A,A'}⁻¹ ▷ E') ; a` a 2-cell of the
part of the word BEHIND the box, the same for every `f`; `φ ⊗ 1` acts on the box. The two commute by the interchange law of `B`
(`whisker_exchange`), and the associator is natural (`associator_inv_naturality_right`). Syllepsis: `ν_{A,A'}⁻¹` once on each side. -/
def NuOpenNaturalBox (d : ShadowEventsUpper A) {f f' : A ⟶ A} (φ : f ⟶ f') : Prop :=
  d.shMap φ ≫ (d.nuOpen f').hom = (d.nuOpen f).hom ≫ d.braided.shMap φ

end ShadowEventsUpper

end Cattrace
