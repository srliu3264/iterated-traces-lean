import Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink
import Cattrace.Paper.UmbraSquareBWeak.RightHalf
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement
import Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSnd
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells
import Cattrace.Paper.UmbraSquareBWeak.FramesAgreeSourceOfCocycle
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSource
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.PenumbraFunctorsB

/-!
# The opening of the word of `csh` by the syllepsis, and the two heads of `κ_csh` as that opening (statements)

One cell and two propositions; nothing is proved here (typed by SHEAF G4 hand RF2, 2026-12-02). `d : TwoDualizableData A`; write `A*`
for `d.dual`, `C` for `d.coev`, `C*` for `d.coevDual`, `b = b_{A,A*}` and `b′ = b_{A*,A}` for the braidings, `ν` for the syllepsis and
`U` for an identity 1-cell. For a box `Z : A ⟶ A`, `d.csh.obj Z = C ⊙ ((Z ⊗ U_{A*}) ⊙ C*)`, written `⟨⟨Z⟩` in the docstrings, and
`(bigSqEvK d).sh Z = C ⊙ ((Z ⊗ U_{A*}) ⊙ (b ⊙ (b′ ⊙ C*)))` is the shadow word of the pair of events `bigSqEvK d = (C, b′ ⊙ C*)`
(`Cattrace.Paper.UmbraSquareBWeak.FramesAgreeSourceOfCocycle`).

* `bigSqCshOpen d Z : d.csh.obj Z ⟶ (bigSqEvK d).sh Z` — the opening: behind the box, a left unitor inverted, `ν_{A,A*}⁻¹` whiskered by
  `C*`, one associator.
* `CshOpenSinkPass d f g` (a proposition) — on `d.csh.obj (f ≫ g)`: the head `kappaCshHead d f g`
  (`Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink`), the sink cell `bigSqSinkPass d g` whiskered into the
  shadow word by `bigSqShSinkIso`, and the passenger `g` back into the box at the sink (`(bigSqEvK d).shPassSnk g f`;
  `Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSnd`) compose to `bigSqCshOpen d (f ≫ g)`.
* `CshOpenSourcePass d f g` (a proposition) — on `d.csh.obj (f ≫ g)`: the head in its source form `kappaCshHeadUp d f g`
  (`Cattrace.Paper.UmbraSquareBWeak.RightHalf`), `nuOpen g` for the upper events `genSourceEvents d f`
  (`Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement`), the source cell `bigSqSrcNu d f` whiskered into the shadow word by
  `bigSqShSourceIso`, inverted, and the passenger `f` out of the source (`(bigSqEvK d).shPassSrc f g`) compose to
  `bigSqCshOpen d (f ≫ g)`.

The cells `bigSqSinkPass`, `bigSqSrcNu` are those of `Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells`. The two propositions are
proved in `Cattrace.Paper.UmbraSquareBWeak.Leaves.CshOpenProof`; the naturality of the opening in the 2-cell of the box is
`bigSqCshOpen_natural` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.CshOpenNatural`).

**The class.** Typed over `SymmetricMonoidalBicategoryWeak`.

**Source.** No document states them; they are used in `Cattrace.Paper.UmbraSquareBWeak.Leaves.MidSourceFrame`.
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

/-- **The ν-opening of the word `⟨⟨Z⟩`**: `C ⊙ ((Z ⊗ U_{A*}) ⊙ C*) ⟶ C ⊙ ((Z ⊗ U_{A*}) ⊙ (b ⊙ (b′ ⊙ C*)))`, the closed word of the raw pair
`(C, b′ ⊙ C*)` (`bigSqEvK d`) — `λ⁻¹`, `ν_{A,A*}⁻¹` before the sink, one associator. -/
def bigSqCshOpen (Z : A ⟶ A) : d.csh.obj Z ⟶ (bigSqEvK d).sh Z :=
  d.coev ◁ ((Z ⊗ₘ 𝟙 d.dual) ◁
    ((λ_ d.coevDual).inv ≫ (syllepsis A d.dual).inv ▷ d.coevDual ≫
      (α_ (braid A d.dual) (braid d.dual A) d.coevDual).hom))

/-- **The sink head of `κ_csh` is the ν-opening** (a proposition): on `⟨⟨f ⊙ g⟩`,
`kappaCshHead(f, g) ; Sh(bigSqSinkPass g) ; shPassSnk(g, f) = bigSqCshOpen(f ⊙ g)`, 2-cells into `Sh_{(C, b′C*)}(f ⊙ g)`. -/
def CshOpenSinkPass (f g : A ⟶ A) : Prop :=
  kappaCshHead d f g ≫ (bigSqShSinkIso (genSinkEvents d g) (bigSqSinkPass d g) f).hom ≫
      ((bigSqEvK d).shPassSnk g f).hom =
    bigSqCshOpen d (f ≫ g)

/-- **The source head of `κ_csh` is the ν-opening** (a proposition): on `⟨⟨f ⊙ g⟩`,
`kappaCshHeadUp(f, g) ; nuOpen(g) ; Sh(bigSqSrcNu f)⁻¹ ; shPassSrc(f, g) = bigSqCshOpen(f ⊙ g)`, 2-cells into `Sh_{(C, b′C*)}(f ⊙ g)`. -/
def CshOpenSourcePass (f g : A ⟶ A) : Prop :=
  kappaCshHeadUp d f g ≫ ((genSourceEvents d f).nuOpen g).hom ≫
      (bigSqShSourceIso ((bigSqEvK d).withSource (d.coev ≫ (f ⊗ₘ 𝟙 d.dual))) (bigSqSrcNu d f) g).inv ≫
      ((bigSqEvK d).shPassSrc f g).hom =
    bigSqCshOpen d (f ≫ g)

end

end TwoDualizableData

end Cattrace
