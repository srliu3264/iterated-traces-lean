import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSinkSigma
import Cattrace.Paper.PenumbraMapsB
import Cattrace.Paper.LeftCompositeEqThreeFoldTwistingWeak.Words
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TriangleAdjunction
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.PenumbraFunctorsB

/-!
# The generalized sink of the left column of `big_square_weak`: `κ_csh` as a 2-cell of the sink of a raw shadow word

Definitions and two theorems (typed and proved by SHEAF G4 hand CCL, 2026-12-02), binding `SymmetricMonoidalBicategoryWeak`, for
`d : TwoDualizableData A` (`Cattrace.Bicategory.Monoidal.TwoDualizable`) and 1-cells of `A ⟶ A`. Notation: `A* = d.dual`,
`C₁ = d.coev`, `E = d.ev`, `E* = d.evDual`, `C* = d.coevDual`, `b`, `b′` the two braidings of `A` and `A*`, `X_f = f ⊗ U_{A*}`,
`⟨f⟩`, `⟨⟨g⟩⟩` the values of the first and of the second shadow (`d.sh`, `d.dsh`), `⟨⟨h⟩` the value of `d.csh`.

* `genSink g : A* ⊗ A ⟶ I` — the GENERALIZED SINK `F := b′ ≫ (X_g ≫ C*)`.
* `genSinkEvents g`, `lowerEvents` — the raw events `(C₁, F)` and `(C₁, E)` (`ShadowEvents`, `Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`:
  a 0-cell, a source and a sink, no triangle 2-cell).
* `genSinkUnit g : F ⟶ E ≫ (E* ≫ F)` — the unit `d.evUnit` of `E ⊣ E*` as a 2-cell out of the generalized sink (a left unitor inverted,
  `d.evUnit ▷ F`, an associator); `genSinkUnit_tgt`: its target is `E ≫ ⟨⟨g⟩⟩` (`rfl`).
* `kappaCshHead f g : ⟨⟨f ≫ g⟩ ⟶ sh_{(C₁, F)}(f)` — the first two cells of `κ_csh(f, g) = d.kappaCsh f g`
  (`Cattrace.Paper.PenumbraMapsB`), a tensorator (`tensorRightComp f g A*`, inverted; `Cattrace.Bicategory.Monoidal.Struct`) and a
  syllepsis (`syllepsis A A*`, inverted; `Cattrace.Bicategory.Monoidal.Weak.Sylleptic`), into the raw shadow word `C₁ ≫ X_f ≫ b ≫ F` of the events `(C₁, F)`. The declaration docstrings call the three cells of `κ_csh`
  [H1], [H3], [H5].
* `kappaCsh_eq_sink f g` — **`κ_csh` in sink form**: `κ_csh(f, g)` is `kappaCshHead f g`, then `genSinkUnit g` whiskered at the place of
  the sink, then a re-bracketing.
* `genSinkRotation` — the raw lower rotation `ShadowEvents.gammaLower` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`) at the events
  `(C₁, F)` (with `F = genSink P`) and `(C₁, E)` and the boxes `M`, `N ≫ T*` (`T* = d.TStar`,
  `Cattrace.Bicategory.Monoidal.TriangleAdjunction`): the generalized sink stands in the sink slot of its first datum.

The left column of the title is the left side of the equation of `big_square_weak` (`Cattrace.Paper.UmbraSquareBWeak`), whose first
map is `κ_csh` at `(M ≫ N, P)`: there `g = P`, as in `genSinkRotation`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- The generalized sink `F := b′ ⊙ X_g ⊙ C*₂ : A* ⊗ A ⟶ I` of the left column. -/
abbrev genSink (g : A ⟶ A) : d.dual ⊗ A ⟶ unitObj B := braid d.dual A ≫ ((g ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)

/-- The raw events `(C₁, F)`: the source of the lower shadow with the generalized sink. -/
abbrev genSinkEvents (g : A ⟶ A) : ShadowEvents A := ⟨d.dual, d.coev, genSink d g⟩

/-- The raw events `(C, E)` of the lower shadow datum. -/
abbrev lowerEvents : ShadowEvents A := ⟨d.dual, d.coev, d.ev⟩

/-- `C_E` as a 2-cell out of the generalized sink: `F ⟹ E ⊙ ⟨⟨g⟩⟩` (`l°⁻¹`, the unit `C_E = d.evUnit` of `E ⊣ E*`, the associator). -/
def genSinkUnit (g : A ⟶ A) : genSink d g ⟶ d.ev ≫ (d.evDual ≫ genSink d g) :=
  (λ_ (genSink d g)).inv ≫ d.evUnit ▷ genSink d g ≫ (α_ d.ev d.evDual (genSink d g)).hom

/-- The target of `genSinkUnit` is `E ⊙ ⟨⟨g⟩⟩` (the value of the second shadow, by `rfl`). -/
theorem genSinkUnit_tgt (g : A ⟶ A) : d.ev ≫ (d.evDual ≫ genSink d g) = d.ev ≫ d.dsh.obj g := rfl

/-- `[H1] ; [H3]` of `κ_csh(f, g)`: from `⟨⟨f ⊙ g⟩` to the generalized shadow word `sh_{(C₁, F)}(f) = C₁ ⊙ X_f ⊙ b ⊙ F`. -/
def kappaCshHead (f g : A ⟶ A) : d.csh.obj (f ≫ g) ⟶ (genSinkEvents d g).sh f :=
  d.coev ◁ ((tensorRightComp f g d.dual).inv ▷ d.coevDual) ⊗≫
    d.coev ◁ ((f ⊗ₘ 𝟙 d.dual) ◁ ((syllepsis A d.dual).inv ▷ ((g ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫
    𝟙 (d.coev ≫ ((f ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ genSink d g)))

/-- **`κ_csh` in sink form**: `κ_csh(f, g)` is `[H1] ; [H3]` into the generalized shadow word, then `C_E` whiskered at the place of
the sink, then the bracketing `sh_{(C₁, E ⊙ ⟨⟨g⟩⟩)}(f) ≅ ⟨f⟩ ⊙ ⟨⟨g⟩⟩`. -/
theorem kappaCsh_eq_sink (f g : A ⟶ A) :
    d.kappaCsh f g = kappaCshHead d f g ≫
      d.coev ◁ ((f ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁ genSinkUnit d g)) ⊗≫
      𝟙 ((d.coev ≫ ((f ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ≫
        (d.evDual ≫ (braid d.dual A ≫ ((g ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) := by
  simp only [kappaCsh, kappaCshHead, genSinkUnit]
  bicategory

/-- The raw rearrangement `Γ(C₁, F; C₁, E; M, N ⊙ T*)` with the generalized sink `F` in the sink slot of its first datum. -/
noncomputable def genSinkRotation :
    (genSinkEvents d P).sh (M ≫ ((lowerEvents d).T ≫ (N ≫ d.TStar))) ≅ (lowerEvents d).sh ((N ≫ d.TStar) ≫ ((genSinkEvents d P).T ≫ M)) :=
  ShadowEvents.gammaLower (genSinkEvents d P) (lowerEvents d) M (N ≫ d.TStar)

end TwoDualizableData

end Cattrace
