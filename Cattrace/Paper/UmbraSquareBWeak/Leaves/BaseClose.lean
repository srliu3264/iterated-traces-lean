import Cattrace.Paper.UmbraSquareBWeak.TargetPassengersOfPassengers
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells
import Cattrace.Paper.UmbraSquareBWeak.DualTriangleFrames
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement
import Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSnd
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.PenumbraFunctorsB

/-!
# The closing of the base word, and the two readings of the target as that closing (statements)

One cell and two propositions; nothing is proved here (typed by SHEAF G4 hand RF2, 2026-12-02). `d : TwoDualizableData A`; write `A*`
for `d.dual`, `E*` for `d.evDual`, `E` for `d.ev`, `b′ = b_{A*,A}` and `b = b_{A,A*}` for the braidings, `ν` for the syllepsis and `U`
for an identity 1-cell. For a box `Z : A ⟶ A` the base word is the shadow word
`(bigSqEvBase d).sh Z = (E* ⊙ b′) ⊙ ((Z ⊗ U_{A*}) ⊙ (b ⊙ E))` of the base pair of events `bigSqEvBase d`
(`Cattrace.Paper.UmbraSquareBWeak.TargetPassengersOfPassengers`), and `d.esh.obj Z = E* ⊙ ((U_{A*} ⊗ Z) ⊙ E)`, written `⟨Z⟩⟩` in the docstrings.

* `bigSqBaseClose d Z : (bigSqEvBase d).sh Z ⟶ d.esh.obj Z` — the closing of the base word: the box passes `b′` by the pseudonaturality
  cell `braidNat (𝟙 A*) Z` of the braiding, inverted, and `ν_{A*,A}` closes the pair `b′ ⊙ b` before `E`. These are the last two cells
  of the seam `bigSqSeam` (`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells`), which begins with a tensorator.
* `TgtCloseSinkPass d X M` (a proposition) — on the base word at the box `X ⊙ M`: the passenger `M` out of the box into the sink
  (`shPassSnk M X` inverted; `Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSnd`), the sink 2-cell `bigSqSnkNu d M` whiskered
  into the word, `nuOpen X` inverted for the upper events `upperEventsSnk d (lambdaEshRest d M)`
  (`Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement`) and the seam `bigSqSeam d X M` compose to `bigSqBaseClose d (X ≫ M)`.
* `TgtCloseSourcePass d P g` (a proposition) — on the base word at the box `P ⊙ g`: the passenger `P` out of the box into the source
  (`shPassSrc P g` inverted), one associator, `bigSqSeamAssoc d P g` and the seam `bigSqSeam d P g` compose to
  `bigSqBaseClose d (P ≫ g)`.

The two propositions are proved in `Cattrace.Paper.UmbraSquareBWeak.Leaves.BaseCloseProof`; the naturality of the closing in
the 2-cell of the box is `bigSqBaseClose_natural` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.BaseCloseNatural`).

**The class.** Typed over `SymmetricMonoidalBicategoryWeak`.

**Source.** No document states them; they are used in `Cattrace.Paper.UmbraSquareBWeak.Leaves.TargetPassengersTgt`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

noncomputable section

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A)

/-- **The closing of the base word**: `(E* ⊙ b′) ⊙ ((Z ⊗ U_{A*}) ⊙ (b ⊙ E)) ⟶ E* ⊙ ((U_{A*} ⊗ Z) ⊙ E) = ⟨Z⟩⟩` — the box through `b′`
(`braidNat (𝟙 A*) Z` inverted), then `ν_{A*,A}` on the pair `b′ ⊙ b` (the last two cells of the seam `bigSqSeam`). -/
def bigSqBaseClose (Z : A ⟶ A) : (bigSqEvBase d).sh Z ⟶ d.esh.obj Z :=
  𝟙 ((d.evDual ≫ braid d.dual A) ≫ ((Z ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ⊗≫
    d.evDual ◁ ((braidNat (𝟙 d.dual) Z).inv ▷ (braid A d.dual ≫ d.ev)) ⊗≫
    d.evDual ◁ ((𝟙 d.dual ⊗ₘ Z) ◁ ((syllepsis d.dual A).hom ▷ d.ev)) ⊗≫
    𝟙 (d.evDual ≫ ((𝟙 d.dual ⊗ₘ Z) ≫ d.ev))

/-- **The sink reading of the target is the closing of the base word** (a proposition): on
`Sh_{(E* b′, E)}(X ⊙ M)`, `shPassSnk(M, X)⁻¹ ; Sh(bigSqSnkNu M) ; nuOpen(X)⁻¹ ; bigSqSeam(X, M) = bigSqBaseClose(X ⊙ M)`, 2-cells into
`⟨X ⊙ M⟩⟩`. -/
def TgtCloseSinkPass (X M : A ⟶ A) : Prop :=
  ((bigSqEvBase d).shPassSnk M X).inv ≫
      (bigSqEvBase d).coev ◁ ((X ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁ (bigSqSnkNu d M).hom)) ≫
      ((upperEventsSnk d (lambdaEshRest d M)).nuOpen X).inv ≫ bigSqSeam d X M =
    bigSqBaseClose d (X ≫ M)

/-- **The source reading of the target is the closing of the base word** (a proposition):
on `Sh_{(E* b′, E)}(P ⊙ g)`, `shPassSrc(P, g)⁻¹ ; (a ▷ −) ; bigSqSeamAssoc(P, g) ; bigSqSeam(P, g) = bigSqBaseClose(P ⊙ g)`, 2-cells into
`⟨P ⊙ g⟩⟩`. -/
def TgtCloseSourcePass (P g : A ⟶ A) : Prop :=
  ((bigSqEvBase d).shPassSrc P g).inv ≫
      (α_ d.evDual (braid d.dual A) (P ⊗ₘ 𝟙 d.dual)).hom ▷ ((g ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) ≫
      (bigSqSeamAssoc d P g).hom ≫ bigSqSeam d P g =
    bigSqBaseClose d (P ≫ g)

end

end TwoDualizableData

end Cattrace
