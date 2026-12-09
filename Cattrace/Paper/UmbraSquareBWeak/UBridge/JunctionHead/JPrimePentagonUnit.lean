import Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic

/-!
# The pentagon identity of the block square: `pentagonInvPairMirror` is `cyclicShiftMirrorPentR0` with one unit of the associator

A statement module (typed by SHEAF G4 hand UF, 2026-12-02): one proposition, no theorem. Four 0-cells `S S' R R'`; structure cells
of the monoidal bicategory only: no braiding, no syllepsis, no event, no unit object, no triangle 2-cell of a dual pair. The module is
typed over `[SyllepticMonoidalBicategoryStructWeak B]`, the class over which the cell `cyclicShiftMirrorPentR0` is declared. Letters:
`V = S ⊗ S'`; `a`, `a•` the associator and its adjoint inverse, `U_X` the identity 1-cell, `⊙` the composition of 1-cells in
diagrammatic order.

The two cells

`pentagonInvPairMirror S S' R R' : a•_{S,S',R} ⊗ U_{R'} ≅ a_{S,S'⊗R,R'} ⊙ (U_S ⊗ a_{S',R,R'}) ⊙ a•_{S,S',R⊗R'} ⊙ a•_{V,R,R'}`
(`Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper`) and

`cyclicShiftMirrorPentR0 S S' R R' : (a•_{S,S',R} ⊗ U_{R'}) ⊙ a_{V,R,R'} ≅ a_{S,S'⊗R,R'} ⊙ (U_S ⊗ a_{S',R,R'}) ⊙ a•_{S,S',R⊗R'}`
(`Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror`)

are two variations of the same reversed pentagonator `pentRev S S' R R'` (`Cattrace.Bicategory.Monoidal.Weak.Basic`): the second is
the first with its last letter `a•_{V,R,R'}` carried to the source as `a_{V,R,R'}`. The proposition says so in the form in which the
block square of the junction's event-free core consumes it:

`JPrimePentagonUnit S S' R R' : Prop` — `pentagonInvPairMirror S S' R R'` is the unit `assocUnit V R R'` of `a_{V,R,R'}` behind
`a•_{S,S',R} ⊗ U_{R'}` (it inserts `a_{V,R,R'} ⊙ a•_{V,R,R'}`), followed by `cyclicShiftMirrorPentR0 S S' R R'` before `a•_{V,R,R'}`.

The module proves nothing. The proposition is proved as `jPrimePentagonUnit` in
`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.JPrimePentagonUnitProof`, and it is used by the proof of the block square
`JPrimeBlockSquare` (stated in `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.JPrimeCoreParts`, proved in
`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.JPrimeBlockSquareProof`).

**Source.** No document states it. It compares the pentagon cell of the first step of the slide core
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideCore`) with the pentagon cell of the right half of the mirror
cyclic-shift braid at `(S, S', R, R')`; a step of the direct route for the weak big square.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- **The pentagon identity of the block square** (a proposition; NOT proved here; structure only): `pentagonInvPairMirror S S' R R'` is the unit
of `a_{S⊗S',R,R'}` behind `a•_{S,S',R} ⊗ U_{R'}` followed by `cyclicShiftMirrorPentR0 S S' R R'` before `a•_{S⊗S',R,R'}`. -/
def JPrimePentagonUnit (S S' R R' : B) : Prop :=
  pentagonInvPairMirror S S' R R' =
    (Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv S S' R ⊗ₘ 𝟙 R') (assocUnit (S ⊗ S') R R') ≪⊗≫
        whiskerRightIso (cyclicShiftMirrorPentR0 S S' R R') (assocInv (S ⊗ S') R R') ≪⊗≫ Iso.refl _ :
      assocInv S S' R ⊗ₘ 𝟙 R' ≅
        assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≫ assocInv (S ⊗ S') R R')

end BraidedMonoidalBicategory

end Cattrace
