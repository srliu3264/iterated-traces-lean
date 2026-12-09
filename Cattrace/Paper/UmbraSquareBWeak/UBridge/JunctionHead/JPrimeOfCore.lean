import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction
import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaSinkPhase
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Necklace
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideCore
import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaHalfOpen
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement

/-!
# The junction square from its event-free core and one sink square

A statement module with one proved reduction (typed by SHEAF G4 hand UF, 2026-12-02): one definition, one proposition, one theorem,
no `sorry`. A pair of raw upper events `dR : ShadowEventsUpper R`, `dS : ShadowEventsUpper S` (arbitrary 1-cells: no datum, no
triangle 2-cell) in a weak symmetric monoidal bicategory; the module is typed over `[SymmetricMonoidalBicategoryWeak B]`, the class
its theorem binds. Write `R' = dR.dual`, `S' = dS.dual`, `e_R = dR.ev`, `e_S = dS.ev` (the sinks); `b` is the braiding, `L_I` the
left unitor at the unit 0-cell `I`, `⊙` the composition of 1-cells in diagrammatic order.

The junction square of the tail of the half-open necklace, `TailJunctionPrime dR dS`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction`), says that the slide chain `tailSlidePrime dR dS` equals the frames
chain `tailFramesPrime dR dS`. Two cells of the frames chain carry no event: the inverse of the mirror cyclic-shift braid
`cyclicShiftMirrorBraid S S' R R'` and the cell `cyclicShiftMirrorAsBraided S S' R R'` behind the block crossing `b_{R'⊗S,S'⊗R}` (the
declaration docstrings write `(Θ^{mir}_{S,R})⁻¹` and `π_{S,R}` for them). Their composite is the frames side `jPrimeFrames R R' S S'` of
the event-free core of the junction, `JPrimeCore R R' S S' : jPrimeFrames R R' S S' = slideCore R R' S S'`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideCore`). This module separates the junction square into that core and
one square that carries the sinks.

* `tailFramesSlide dR dS` — the frames chain with the slide core in the place of its two event-free cells, a 2-isomorphism from
  `halfOpenTailMirror dR dS` to `b_{R'⊗S,S'⊗R} ⊙ (b_{S',R} ⊗ b_{R',S}) ⊙ ShadowEvents.halfOpenTail dR.braided dS.braided`: the mirror sink
  phase `sinkPhaseMirror dR dS` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaSinkPhase`), the two sinks carried past the block
  crossing (`sinksPastBlock dR dS`), `slideCore R R' S S'` whiskered by the two sinks `(e_R ⊗ e_S) ⊙ L_I`, the tensorator
  `neckSnk dS dR` merging the pair braidings into the braided sinks (`Cattrace.Paper.UmbraSquareBWeak.UBridge.Necklace`), the lower
  sink phase `ShadowEvents.sinkPhase dR.braided dS.braided` inverted.
* `SlideSinkSquare dR dS : Prop := tailSlidePrime dR dS = tailFramesSlide dR dS` — the sink square of the junction: the slide chain is
  the frames chain with the slide core. It is not proved here; it is cut into four squares in
  `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideSinkAssembly`.
* `tailJunctionPrime_of_core : JPrimeCore R R' S S' → SlideSinkSquare dR dS → TailJunctionPrime dR dS` (proved here): the sink square
  rewrites the slide chain to `tailFramesSlide`, the core rewrites `slideCore` back to `jPrimeFrames`, and what is left is a
  re-bracketing of the frames chain (the definitions of `tailFramesPrime` and `jPrimeFrames` unfolded, then the tactic `bicategory`).
  No axiom of the monoidal structure is used.

**Source.** No document states it. It is the first cut of the junction square, a step of the direct route for the weak big square:
by `tailJunction_of_prime` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction`) the junction square gives what the
comparison of the mirror opening with the lower opening at the braided events needs of the tail cell.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S)

/-- The frames chain of the junction square with the slide core in the place of `(Θ^{mir}_{S,R})⁻¹ ; π_{S,R}`. Raw events; no triangle 2-cell. -/
def tailFramesSlide : halfOpenTailMirror dR dS ≅
    braid (dR.dual ⊗ S) (dS.dual ⊗ R) ≫ (braid dS.dual R ⊗ₘ braid dR.dual S) ≫
      ShadowEvents.halfOpenTail dR.braided dS.braided :=
  sinkPhaseMirror dR dS ≪≫ sinksPastBlock dR dS ≪⊗≫
    whiskerRightIso (slideCore R dR.dual S dS.dual) ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≪⊗≫
    whiskerLeftIso (braid (dR.dual ⊗ S) (dS.dual ⊗ R) ≫ (braid dS.dual R ⊗ₘ braid dR.dual S) ≫
        cyclicShift R dR.dual S dS.dual) (whiskerRightIso (neckSnk dS dR) (lunit (unitObj B))) ≪⊗≫
    whiskerLeftIso (braid (dR.dual ⊗ S) (dS.dual ⊗ R) ≫ (braid dS.dual R ⊗ₘ braid dR.dual S))
      (ShadowEvents.sinkPhase dR.braided dS.braided).symm ≪⊗≫
    Iso.refl _

/-- **The sink square of the junction** (a proposition; NOT proved here): the slide chain is the frames chain with the slide core. -/
def SlideSinkSquare : Prop :=
  tailSlidePrime dR dS = tailFramesSlide dR dS

/-- **The junction square from its event-free core and the sink square**: algebra of isomorphisms. -/
theorem tailJunctionPrime_of_core (hC : JPrimeCore R dR.dual S dS.dual) (hS : SlideSinkSquare dR dS) :
    TailJunctionPrime dR dS := by
  unfold SlideSinkSquare at hS
  unfold JPrimeCore at hC
  unfold TailJunctionPrime
  rw [hS]
  unfold tailFramesSlide
  rw [← hC]
  apply Iso.ext
  simp only [tailFramesPrime, jPrimeFrames, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end ShadowEventsUpper

end Cattrace
