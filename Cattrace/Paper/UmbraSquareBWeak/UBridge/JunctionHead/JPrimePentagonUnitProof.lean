import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.JPrimePentagonUnit
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.JPrimeBlockAbstract
import Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles

/-!
# The pentagon identity of the block square: `pentagonInvPairMirror` is `cyclicShiftMirrorPentR0` with one unit of the associator

One theorem, proved, no `sorry` (proved by SHEAF G1 hand JP for G4, 2026-12-02):

`jPrimePentagonUnit (S S' R R' : B) : JPrimePentagonUnit S S' R R'`.

The proposition is that of its statement module, unchanged (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.JPrimePentagonUnit`). With
`V = S ⊗ S'`, `a`, `a•` the associator and its adjoint inverse, `U_X` the identity 1-cell and `⊙` the composition of 1-cells in diagrammatic
order, it says that

`pentagonInvPairMirror S S' R R' : a•_{S,S',R} ⊗ U_{R'} ≅ a_{S,S'⊗R,R'} ⊙ (U_S ⊗ a_{S',R,R'}) ⊙ a•_{S,S',R⊗R'} ⊙ a•_{V,R,R'}`

(`Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper`) is the unit `assocUnit V R R' : 𝟙 ≅ a_{V,R,R'} ⊙ a•_{V,R,R'}` behind
`a•_{S,S',R} ⊗ U_{R'}`, followed by

`cyclicShiftMirrorPentR0 S S' R R' : (a•_{S,S',R} ⊗ U_{R'}) ⊙ a_{V,R,R'} ≅ a_{S,S'⊗R,R'} ⊙ (U_S ⊗ a_{S',R,R'}) ⊙ a•_{S,S',R⊗R'}`

(`Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror`) before `a•_{V,R,R'}`. Four 0-cells; structure cells of the monoidal bicategory
only: no braiding, no syllepsis, no unit object. The declaration docstring calls it the pentagon identity "of (C4-I)": (C4-I) is the
label of the block square `JPrimeBlockSquare` in `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.JPrimeCoreParts`, whose proof consumes
this identity.

**The class.** Typed over and binds `SyllepticMonoidalBicategoryStructWeak`, the class of the proposition (the cell
`cyclicShiftMirrorPentR0` is declared over it). The proof uses the adjoint equivalence of the associator and the definitions of the two
cells; nothing of the braiding or of the syllepsis.

**Proof.** Both cells are variations of the reversed pentagonator `pentRev S S' R R'` (`Cattrace.Bicategory.Monoidal.Weak.Basic`) along
units and counits of `a` (the variation combinators `varSrcFirst`, `varTgtLast` of `Cattrace.Bicategory.Monoidal.Struct`).
(1) By its definition `cyclicShiftMirrorPentR0 S S' R R'` is `varTgtLast` — the last letter `a•_{V,R,R'}` of the target carried to the source
as `a_{V,R,R'}`, by means of the counit `assocCounit V R R'` — applied to the cell
`varSrcFirst (assocUnit S (S' ⊗ R) R').symm (varSrcFirst (whiskerLeftEquivUnit S (assocUnit S' R R')).symm (pentRev S S' R R'))`, and this cell
is `pentagonInvPairMirror S S' R R'`: the two definitions unfold to the same composite. (The landed `pentagonInvPairMirror_hom_eq`,
`Cattrace.Bicategory.Monoidal.BraidCreationPass`, states this unfolding for the quasistrict class `MonoidalBicategory`; it does not apply to
the weak class and is not cited.)
(2) `JPrimeBlockAbstract.pentagonUnit_abs` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.JPrimeBlockAbstract`; any bicategory) at
`π = pentagonInvPairMirror S S' R R'`, `η = assocUnit V R R'`, `ε = assocCounit V R R'`: a cell whose target ends with `a•_{V,R,R'}` is the unit
behind its source followed by its variation along that last letter. Its hypothesis is the landed right triangle identity of `a ⊣ a•`,
`assocUnit_assocCounit_right V R R'` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles`).
(3) The two sides are compared by the tactic `bicategory` (re-bracketing only).

**Source.** No document states it; it is a formal consequence of the definitions of the two cells and of one triangle identity.

**The consumer.** `jPrimeBlockSquare` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.JPrimeBlockSquareProof`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- **The pentagon identity of (C4-I)**: `pentagonInvPairMirror S S' R R'` is the unit of `a_{S⊗S',R,R'}` behind `a•_{S,S',R} ⊗ U_{R'}`
followed by `cyclicShiftMirrorPentR0 S S' R R'` before `a•_{S⊗S',R,R'}`. One interchange and the right triangle identity of `a`
(`JPrimeBlockAbstract.pentagonUnit_abs`). -/
theorem jPrimePentagonUnit (S S' R R' : B) : JPrimePentagonUnit S S' R R' := by
  unfold JPrimePentagonUnit
  have hQ : varSrcFirst (assocUnit S (S' ⊗ R) R').symm
      (varSrcFirst (whiskerLeftEquivUnit S (assocUnit S' R R')).symm (pentRev S S' R R')) =
        pentagonInvPairMirror S S' R R' := by
    apply Iso.ext
    simp only [pentagonInvPairMirror, varSrcFirst, whiskerLeftEquivUnit, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
      whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc, comp_whiskerRight, Bicategory.whiskerLeft_comp]
  have key := JPrimeBlockAbstract.pentagonUnit_abs (pentagonInvPairMirror S S' R R') (assocUnit (S ⊗ S') R R')
    (assocCounit (S ⊗ S') R R') (assocUnit_assocCounit_right (S ⊗ S') R R')
  apply Iso.ext
  simp only [cyclicShiftMirrorPentR0, hQ, varTgtLast, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine key.trans ?_
  bicategory

end BraidedMonoidalBicategory

end Cattrace
