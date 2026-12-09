import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement
import Cattrace.Bicategory.Monoidal.UnitEndomorphismCategoryWeak
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# A scalar box leaves the upper word at its head and is carried behind it = it leaves the braided lower word at its end — STATEMENT ONLY

One named PROPOSITION, `ShadowEventsUpper.ScBoxUpSwapNu d s f g`; this module holds no theorem and no `sorry`
(typed by SHEAF G4 hand RF2, 2026-12-02).

## In words

`I` is the unit 0-cell, `U_X` the identity 1-cell, `b` the braiding, `ν` the syllepsis. `d : ShadowEventsUpper A` is a 0-cell
`A' = d.dual` with two ARBITRARY 1-cells `c' = d.coev : I ⟶ A' ⊗ A`, `e' = d.ev : A ⊗ A' ⟶ I`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.Upper`; no duality relation is assumed). Its upper word at a box
`X : A ⟶ A` is `d.sh X = c' ⊙ (b_{A',A} ⊙ ((X ⊗ U_{A'}) ⊙ e'))`. Its braided lower events `d.braided = (c' ⊙ b_{A',A}, b_{A',A} ⊙ e')`
have the lower word `d.braided.sh X`, and `d.nuOpen X : d.sh X ≅ d.braided.sh X` opens the upper word into it by `ν_{A,A'}⁻¹`
before the sink (`Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement`). For a scalar `s : I ⟶ I`, `[s]` is the right scalar box
(`Cattrace.ScalarBox.scalarBox`, `Cattrace.Bicategory.Monoidal.ScalarBox`); `f : A ⟶ X`, `g : X ⟶ A` are two boxes with `[s]` between them.

`ScBoxUpSwapNu d s f g` is an equation of 2-cells `d.braided.sh (f ⊙ ([s] ⊙ g)) ⟶ d.sh (f ⊙ g) ⊙ s`:

* left: close the two braidings before the sink (`nuOpen⁻¹`); carry the box out at the HEAD of the upper word, to its left end
  (`Cattrace.ScalarBox.scBoxUp d.coev d.ev s f g`: the centrality of the box at `f` inverted, a tensorator, `braidNat (𝟙 A') [s]` inverted through
  the seam `b_{A',A}`, `Cattrace.ScalarBox.scalarBoxTensorLeft`, the centrality at the source `c'` inverted, `Cattrace.ScalarBox.scalarBoxUnit`); then the
  braiding `β_ s W` of the category `B(I, I)` (the Eckmann–Hilton symmetry, `Cattrace.Bicategory.Monoidal.UnitEndomorphismCategoryWeak`)
  carries the scalar behind the word `W = d.sh (f ⊙ g)`;
* right: carry the box out at the END of the braided lower word, to its right end (`Cattrace.ScalarBox.scBox d.braided.coev d.braided.ev s f g`:
  the centrality at `g`, a tensorator, `braidNat [s] (𝟙 A')` through the seam, `Cattrace.ScalarBox.scalarBoxTensorLeft`, the centrality at the
  sink `b_{A',A} ⊙ e'`, `Cattrace.ScalarBox.scalarBoxUnit`); then close the two braidings (`nuOpen⁻¹ ▷ s`).

Only the right scalar box occurs. The syllepsis occurs once on each side, in `nuOpen⁻¹`. The declaration docstring calls the
proposition (S2).

## The class

The proposition is typed over `SymmetricMonoidalBicategoryWeak`: it names the braiding and the syllepsis of `B`.

## Its proof and its consumer

`ShadowEventsUpper.scBoxUpSwapNu_of_core` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScBoxUpSwapNuOfCore`) derives it from
`ScalarBoxNatSymmetry s (d.sh (f ⊙ g))` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxNatSymmetry`) and
`ScBoxSeamCore d s f g` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScBoxSeamCore`). It is the hypothesis of
`rightTailNuFrame_of_scBoxUpSwapNu` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.RightTailNuFrameReduction`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}

/-- **(S2): head exit followed by `γ_T` is the end exit** (a proposition; raw upper events; rotation-free; not proved in this module):
`nuOpen(f ⊙ ([s] ⊙ g))⁻¹ ; scBoxUp(c', e', s, f, g) ; γ_{s, Sh°(f ⊙ g)} = scBox(c' b′, b′ e', s, f, g) ; nuOpen(f ⊙ g)⁻¹ ▷ s`.
The syllepsis occurs once on each side. -/
def ScBoxUpSwapNu (d : ShadowEventsUpper A) (s : unitObj B ⟶ unitObj B) {X : B} (f : A ⟶ X) (g : X ⟶ A) : Prop :=
  (d.nuOpen (f ≫ (Cattrace.ScalarBox.scalarBox s ≫ g))).inv ≫ (Cattrace.ScalarBox.scBoxUp d.coev d.ev s f g).hom ≫
      (β_ s (d.sh (f ≫ g))).hom =
    (Cattrace.ScalarBox.scBox d.braided.coev d.braided.ev s f g).hom ≫ (d.nuOpen (f ≫ g)).inv ▷ s

end ShadowEventsUpper

end Cattrace
