import Cattrace.Paper.UmbraSquareBWeak.RightHalf
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The bridge (U): the upper rearrangement is the lower rearrangement at the braided events — the statement

Four definitions and two propositions, no proof (typed by SHEAF G4 hand TR2, 2026-12-02), over a symmetric weak monoidal bicategory. For raw upper
shadow events `d : ShadowEventsUpper A` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Upper`; no triangle 2-cell is assumed) write `A' = d.dual`,
`C' = d.coev : I ⟶ A' ⊗ A` for the source and `E' = d.ev : A ⊗ A' ⟶ I` for the sink; `b` is the braiding, `ν` the syllepsis, `I` the unit 0-cell,
`U_X` the identity 1-cell, `⊙` composition in diagrammatic order.

**The letter (U).** It is the name of the proposition `USquare` of this module; the declaration docstrings use it.

* `d.braided : ShadowEvents A` — the braided lower events `(C' ⊙ b_{A',A}, b_{A',A} ⊙ E')` (`ShadowEvents` of
  `Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`).
* `d.zigzagIso : d.T ≅ d.braided.T` — `ζ`: the upper zigzag of `(C', E')` compared with the lower zigzag of the braided events; it is the cell
  `Cattrace.ZigzagBraided.zigzagBraided d.coev d.ev` of `Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic`.
* `d.nuOpen f : d.sh f ≅ d.braided.sh f`, for `f : A ⟶ A` — the upper shadow word opened into the lower shadow word at the braided events:
  `ν_{A,A'}⁻¹ : 𝟙 ≅ b_{A,A'} ⊙ b_{A',A}` inserted in front of the sink, between a unitor and associators.
* `d.shMapIso φ : d.sh X ≅ d.sh Y`, for `φ : X ≅ Y` — the 2-isomorphism `φ ⊗ U_{A'}` in the box of the upper word.
* **(U)** `USquare dR dS M N`, for `dR : ShadowEventsUpper R`, `dS : ShadowEventsUpper S`, `M : R ⟶ S`, `N : S ⟶ R` — the proposition that
  `gammaUpper dR dS M N` (the raw upper rearrangement, `Cattrace.Bicategory.Monoidal.ShadowEvents.Upper`) equals the composite of
  `dR.shMapIso (M ◁ ζ_S ▷ N)`, the opening `dR.nuOpen`, `ShadowEvents.gammaLower dR.braided dS.braided M N` (the raw lower rearrangement at the
  braided events, `Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`), the inverse of the opening `dS.nuOpen`, and `dS.shMapIso (N ◁ ζ_R⁻¹ ▷ M)`, with
  `ζ_S = dS.zigzagIso`, `ζ_R = dR.zigzagIso`.
* `TwoDualizableData.UAtSource d M N P`, for `d : TwoDualizableData A` and `M N P : A ⟶ A` — the instance
  `USquare (genSourceEvents d M) (upperEvents d) (d.T ⊙ N) P` of (U), at the events `genSourceEvents d M`, `upperEvents d` of
  `Cattrace.Paper.UmbraSquareBWeak.RightHalf`.

**Where (U) is derived.** From two squares on the necklaces: in a later module; from two
head squares and two junctions: in a later module.

**The class.** Everything is typed over and binds `SymmetricMonoidalBicategoryWeak B`.

**Source.** No document states it.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A R S : B}

/-- The braided lower events of upper events: `(C' ⊙ b_{A',A}, b_{A',A} ⊙ E')`. -/
abbrev braided (d : ShadowEventsUpper A) : ShadowEvents A :=
  ⟨d.dual, d.coev ≫ braid d.dual A, braid d.dual A ≫ d.ev⟩

/-- `ζ`: the upper zigzag of `(C', E')` is the lower zigzag of the braided events (the structural cell `Cattrace.ZigzagBraided.zigzagBraided`). -/
def zigzagIso (d : ShadowEventsUpper A) : d.T ≅ d.braided.T :=
  Cattrace.ZigzagBraided.zigzagBraided d.coev d.ev

/-- The upper shadow word opened into the lower shadow word at the braided events: `λ⁻¹`, `ν_{A,A'}⁻¹` before the sink, two associators. -/
def nuOpen (d : ShadowEventsUpper A) (f : A ⟶ A) : d.sh f ≅ d.braided.sh f :=
  whiskerLeftIso d.coev (whiskerLeftIso (braid d.dual A) (whiskerLeftIso (f ⊗ₘ 𝟙 d.dual)
      ((λ_ d.ev).symm ≪≫ whiskerRightIso (syllepsis A d.dual).symm d.ev ≪≫ α_ (braid A d.dual) (braid d.dual A) d.ev))) ≪≫
    (α_ d.coev (braid d.dual A) ((f ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ (braid d.dual A ≫ d.ev)))).symm

/-- A 2-isomorphism in the box of the raw upper word. -/
def shMapIso (d : ShadowEventsUpper A) {X Y : A ⟶ A} (φ : X ≅ Y) : d.sh X ≅ d.sh Y :=
  whiskerLeftIso d.coev (whiskerLeftIso (braid d.dual A)
    (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod φ (Iso.refl (𝟙 d.dual)))) d.ev))

/-- **(U)** (a proposition; no proof here): the raw upper rearrangement is the raw lower
rearrangement at the braided events, between the zigzag comparisons and the two ν-openings:
`Γ°(dR, dS; M, N) = ⟨M ◁ ζ_S ▷ N⟩ ; open_R ; Γ(dR^b, dS^b; M, N) ; open_S⁻¹ ; ⟨N ◁ ζ_R⁻¹ ▷ M⟩`. -/
def USquare (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S) (M : R ⟶ S) (N : S ⟶ R) : Prop :=
  gammaUpper dR dS M N =
    dR.shMapIso (whiskerLeftIso M (whiskerRightIso dS.zigzagIso N)) ≪≫
      dR.nuOpen (M ≫ (dS.braided.T ≫ N)) ≪≫
      ShadowEvents.gammaLower dR.braided dS.braided M N ≪≫
      (dS.nuOpen (N ≫ (dR.braided.T ≫ M))).symm ≪≫
      dS.shMapIso (whiskerLeftIso N (whiskerRightIso dR.zigzagIso.symm M))

end ShadowEventsUpper

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- **(U) at the generalized source** (a proposition): the upper rotation of
the right normal form, `Γ°(G_M, C*; E*, C*; T ⊙ N, P)` with `G_M = C₁ ⊙ X_M ⊙ b`, is the lower rotation at the braided events
`(G_M ⊙ b′, b′ ⊙ C*)`, `(E* ⊙ b′, b′ ⊙ C*)` between `ζ_{(E*,C*)}`, `ζ_{(G_M,C*)}⁻¹` and the two ν-openings. -/
def UAtSource : Prop :=
  ShadowEventsUpper.USquare (genSourceEvents d M) (upperEvents d) (d.T ≫ N) P

end TwoDualizableData

end Cattrace
