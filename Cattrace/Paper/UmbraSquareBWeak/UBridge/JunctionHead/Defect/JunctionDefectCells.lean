import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.Defect.UnitCoreDefect
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideCore
import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction
import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaHalfOpen
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Struct

/-!
# The junction up to the unit defect: the sink square at `χ` and the junction square, each with one automorphism

A statement module (statements by hand UN, typed by SHEAF G4 hand UV, 2026-12-02): three definitions and four propositions, no
theorem. Typed over a weak symmetric monoidal bicategory, `[SymmetricMonoidalBicategoryWeak B]`; raw events and arbitrary 1-cells: no
datum, no triangle 2-cell. Letters: `I` the unit 0-cell, `U_X` the identity 1-cell, `L_R` the left unitor at `R`, `ν` the syllepsis;
for upper events `dR`, `dS`: `R' = dR.dual`, `S' = dS.dual`, `e_R = dR.ev`, `e_S = dS.ev`.

Two squares of the junction are proved elsewhere from the hypothesis `BraidNatRunitTensorWeak R R'`
(`Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorTensor`): the sink square at `χ`, `SinkChiSquare e f`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi`), and the junction square `TailJunctionPrime dR dS`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction`). Without the hypothesis each of them holds up to ONE automorphism:
the slide side of the square (`sinkChiRhs e f`, `tailSlidePrime dR dS`) is the other side preceded by the defect cell
`sinkChiUnitDefect R R'` of the letter `L_R ⊗ U_{R'}`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.Defect.UnitCoreDefect`), whiskered into its place. This module states the two
squares in that form; the statements with the hypothesis stand as they are, beside them.

## The sink square at `χ` (three 0-cells `V, R, R'`, arbitrary `e : V ⟶ I`, `f : R ⊗ R' ⟶ I`)

* `SinkChiSquareUpTo δ e f`, for an automorphism `δ` of `L_R ⊗ U_{R'}` — the equation of `SinkChiSquare e f` with its right side
  `sinkChiRhs e f` preceded by `δ` whiskered by `(e ⊗ U_R) ⊗ U_{R'}` in front and by the sink `f` behind (`L_R ⊗ U_{R'}` is the middle
  letter of the common source `((e ⊗ U_R) ⊗ U_{R'}) ⊙ (L_R ⊗ U_{R'}) ⊙ f`).
* `SinkChiSquareDefect e f` — the same at `δ = (sinkChiUnitDefect R R')⁻¹`: the sink `e` carried over the block `R ⊗ R'` and then
  `χ(V,R,R')` is the inverse of the defect cell followed by the slide side. Proved, with no hypothesis, as `sinkChiSquare_defect` in
  `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.Defect.SinkChiSquareDefect`.

## The junction square (raw upper events `dR : ShadowEventsUpper R`, `dS : ShadowEventsUpper S`)

* `slideDefectOf dR dS δ` — an automorphism `δ` of `L_R ⊗ U_{R'}` whiskered at that letter of the slide word `tailSlideWord₁ dR dS`:
  in front `slideHead R R' S S'` and `(e_S ⊗ U_R) ⊗ U_{R'}`, behind the sink `e_R`.
* `tailJunctionDefectOf dR dS δ` — the same read on the common source `halfOpenTailMirror dR dS` of the two chains of the junction
  square: `slideDefectOf dR dS δ` conjugated by the first step `tailSlideStep₁ dR dS` of the slide chain.
* `TailJunctionPrimeUpTo dR dS δ : Prop := tailSlidePrime dR dS = tailJunctionDefectOf dR dS δ ≪≫ tailFramesPrime dR dS`.
* `tailJunctionDefect dR dS = tailJunctionDefectOf dR dS (sinkChiUnitDefect R R')` — the unit defect of the junction: the defect cell
  itself, not inverted. It stays in front of the sink `e_R`; it is not slid through it.
* `TailJunctionPrimeDefect dR dS : Prop := tailSlidePrime dR dS = tailJunctionDefect dR dS ≪≫ tailFramesPrime dR dS` — the slide chain
  of the junction is the unit defect followed by the frames chain. Proved from the event-free core of the junction as
  `tailJunctionPrimeDefect_of_core` in `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.Defect.TailJunctionDefectClosed`, and
  with no hypothesis as `tailJunctionPrimeDefect` in `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.JunctionClosed`.

The slide side stands on the right of `SinkChiSquare` and on the left of `TailJunctionPrime`; so the first statement carries the
inverse of the cell and the second the cell itself. The statements with a parameter `δ` serve the proofs, which are abstract in `δ`;
at `δ = 𝟙` they are `SinkChiSquare e f` and `TailJunctionPrime dR dS` (`sinkChiSquareUpTo_refl_iff`,
`tailJunctionPrimeUpTo_refl_iff` in the two proof modules), and with `BraidNatRunitTensorWeak R R'` the defect cell is the identity
(`sinkChiUnitDefect_eq_refl_of_runitTensor`). Besides the syllepses of the two squares, the cell holds `ν_{R,R'}⁻¹` and `ν_{R,R'}` once each
(a conjugation).

**Source.** No document states it. The two squares are steps of the direct route for the weak big square; these forms need no
hypothesis about the braiding at the unit object.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

noncomputable section

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {V R R' : B}

/-- **The sink square at `χ` up to an automorphism `δ` of the letter `L_R ⊗ U_{R'}`** (a proposition): `SinkChiSquare e f` with its right
side preceded by `δ` whiskered by `(e ⊗ U_R) ⊗ U_{R'}` in front and by the sink `f` behind. No triangle 2-cell. -/
def SinkChiSquareUpTo (δ : lunit R ⊗ₘ 𝟙 R' ≅ lunit R ⊗ₘ 𝟙 R') (e : V ⟶ unitObj B) (f : R ⊗ R' ⟶ unitObj B) : Prop :=
  sinkOverTensor e f ≪≫ whiskerRightIso (chiStep V R R') ((f ⊗ₘ e) ≫ lunit (unitObj B)) =
    whiskerLeftIso ((e ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') (whiskerRightIso δ f) ≪≫ sinkChiRhs e f

/-- **The sink square at `χ` up to the unit defect** (a proposition; NOT proved here; no hypothesis is needed): the sink `e` carried
over the block `R ⊗ R'` and then `χ(V,R,R')` is the inverse of the defect cell at the letter `L_R ⊗ U_{R'}`, followed by the slide
side (the sink carried over `R`, `ν_{R,R'}⁻¹`, `R ⊗ sink` carried back over `R'`). Arbitrary 1-cells `e`, `f`. With
`BraidNatRunitTensorWeak R R'` the cell is the identity and this is `SinkChiSquare e f`. One syllepsis on each side and the pair of
the cell; no triangle 2-cell. -/
def SinkChiSquareDefect (e : V ⟶ unitObj B) (f : R ⊗ R' ⟶ unitObj B) : Prop :=
  sinkOverTensor e f ≪≫ whiskerRightIso (chiStep V R R') ((f ⊗ₘ e) ≫ lunit (unitObj B)) =
    whiskerLeftIso ((e ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') (whiskerRightIso (sinkChiUnitDefect R R').symm f) ≪≫ sinkChiRhs e f

end

end BraidedMonoidalBicategory

namespace ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

noncomputable section

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S)

/-- An automorphism `δ` of the letter `L_R ⊗ U_{R'}`, whiskered at that letter of the slide word `tailSlideWord₁ dR dS`: in front the
head `slideHead R R' S S'` and the event `(e_S ⊗ U_R) ⊗ U_{R'}`, behind the sink `e_R`. -/
def slideDefectOf (δ : lunit R ⊗ₘ 𝟙 dR.dual ≅ lunit R ⊗ₘ 𝟙 dR.dual) : tailSlideWord₁ dR dS ≅ tailSlideWord₁ dR dS :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (slideHead R dR.dual S dS.dual)
      (whiskerLeftIso ((dS.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) (whiskerRightIso δ dR.ev)) ≪⊗≫
    Iso.refl _

/-- An automorphism `δ` of the letter `L_R ⊗ U_{R'}` read on the common source `halfOpenTailMirror dR dS` of the junction square:
`slideDefectOf dR dS δ` conjugated by the first step `tailSlideStep₁ dR dS` of the slide chain. -/
def tailJunctionDefectOf (δ : lunit R ⊗ₘ 𝟙 dR.dual ≅ lunit R ⊗ₘ 𝟙 dR.dual) :
    halfOpenTailMirror dR dS ≅ halfOpenTailMirror dR dS :=
  tailSlideStep₁ dR dS ≪≫ slideDefectOf dR dS δ ≪≫ (tailSlideStep₁ dR dS).symm

/-- **The junction square up to an automorphism `δ` of the letter `L_R ⊗ U_{R'}`** (a proposition): `TailJunctionPrime dR dS` with its right
side preceded by `tailJunctionDefectOf dR dS δ`. No triangle 2-cell. -/
def TailJunctionPrimeUpTo (δ : lunit R ⊗ₘ 𝟙 dR.dual ≅ lunit R ⊗ₘ 𝟙 dR.dual) : Prop :=
  tailSlidePrime dR dS = tailJunctionDefectOf dR dS δ ≪≫ tailFramesPrime dR dS

/-- **The unit defect of the junction, read on the common source `halfOpenTailMirror dR dS` of the junction square**: the defect cell
`sinkChiUnitDefect R R'` (`R' = dR.dual`; NOT inverted) at the letter `L_R ⊗ U_{R'}` of `tailSlideWord₁ dR dS`, conjugated by the first
step of the slide chain. It stays in front of the sink `e_R`. With `BraidNatRunitTensorWeak R R'` it is the identity. -/
def tailJunctionDefect : halfOpenTailMirror dR dS ≅ halfOpenTailMirror dR dS :=
  tailJunctionDefectOf dR dS (sinkChiUnitDefect R dR.dual)

/-- **The junction square up to the unit defect** (a proposition; NOT proved here; no hypothesis is needed): the slide chain of the
junction is the defect followed by the frames chain. With `BraidNatRunitTensorWeak R R'` this is `TailJunctionPrime dR dS`. No
triangle 2-cell. -/
def TailJunctionPrimeDefect : Prop :=
  tailSlidePrime dR dS = tailJunctionDefect dR dS ≪≫ tailFramesPrime dR dS

end

end ShadowEventsUpper

end Cattrace
