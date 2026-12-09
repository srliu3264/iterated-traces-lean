import Cattrace.Bicategory.Monoidal.ZigzagBraided.SnkRegions
import Cattrace.Bicategory.Monoidal.ZigzagBraided.ZbThetaEqSnkAbstractA
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk

/-!
# The middle region (ZC) reduced to an equation of two cells `Λ₁ = Λ₂`: the proposition `ZbLambdaEq`, and (ZC) from it

A 1-cell, two 2-isomorphisms, one proposition and one theorem, proved, no `sorry` (typed and proved by SHEAF G4 hand UD, 2026-12-02, on a statement of
hand UC), in the namespace `Cattrace.ZigzagBraided`, over a symmetric weak monoidal bicategory; three 0-cells `Y`, `A`, `X`, no event. Notation: `I` is the unit 0-cell,
`U_Y` the identity 1-cell of `Y`, `b` the braiding and `b_{(f,g)} = braidNat f g` its pseudonaturality cell, `ν` the syllepsis, `a`, `a•` the
associator and its adjoint inverse, `L`, `R` the unitors and `L•`, `R•` their adjoint inverses, `⊙` composition in diagrammatic order.

**The letter (ZC) and step (a).** (ZC) is the name of the proposition `ZbThetaEqSnk Y A X` of
`Cattrace.Bicategory.Monoidal.ZigzagBraided.SnkRegions`, the middle region of the comparison of ζ built through the source with ζ built
through the sink: `ν_{Y,A⊗X}⁻¹` followed by `zbTheta A X Y` equals `ν_{Y⊗A,X}⁻¹` followed by `zbThetaSnk Y A X`, on three 0-cells. The declaration
docstrings below use the letter; "step (a)" there is the theorem of this module, the first step of the proof of (ZC).

* `zcM Y A X` — the 1-cell `M = (b_{A,X} ⊗ U_Y) ⊙ a_{X,A,Y} ⊙ (U_X ⊗ b_{A,Y}) : (A ⊗ X) ⊗ Y ⟶ X ⊗ (Y ⊗ A)`.
* `zcLambda₁ Y A X : b_{A⊗X,Y} ⊙ a•_{Y,A,X} ⊙ b_{Y⊗A,X} ≅ M` — `Λ₁`: `zbTheta A X Y` (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic`) in
  front of `b_{Y⊗A,X}`, then `ν_{X,Y⊗A}` behind `M`.
* `zcLambda₂ Y A X`, of the same type — `Λ₂`: `zbThetaSnk Y A X` (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk`) behind `b_{A⊗X,Y}`,
  then `ν_{A⊗X,Y}` in front of `M`.
* `ZbLambdaEq Y A X` — the proposition `zcLambda₁ Y A X = zcLambda₂ Y A X`; no proof here: it is proved in
  `Cattrace.Bicategory.Monoidal.ZigzagBraided.ZbLambdaEqProof` (`zbLambdaEq`).
* `zbThetaEqSnk_of_lambdaEq Y A X : ZbLambdaEq Y A X → ZbThetaEqSnk Y A X` — (ZC) from `Λ₁ = Λ₂`. Proof: the abstract lemma `Cattrace.ZbThetaEqSnkAbstract.thetaEqSnk_of_lambdaEq`
  (`Cattrace.Bicategory.Monoidal.ZigzagBraided.ZbThetaEqSnkAbstractA`; any bicategory) at the four syllepses `ν_{Y,A⊗X}`, `ν_{A⊗X,Y}`, `ν_{Y⊗A,X}`,
  `ν_{X,Y⊗A}` and the cells `zbTheta A X Y`, `zbThetaSnk Y A X`, with the symmetry axiom `syllepsis_symmetry` at `(Y, A ⊗ X)` and at `(X, Y ⊗ A)` as
  its two zigzag hypotheses.

**The class.** Everything is typed over and binds `SymmetricMonoidalBicategoryWeak B`; the theorem uses the axiom of that class, `syllepsis_symmetry`,
twice, and nothing else of the classes.

**Source.** No document states it; the reduction is a formal consequence of the symmetry axiom and the interchange law.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ZigzagBraided

open Cattrace Cattrace.MonoidalBicategory Cattrace.BraidedMonoidalBicategory Cattrace.SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `M = (b_{A,X} ⊗ U_Y) ⊙ a_{X,A,Y} ⊙ (U_X ⊗ b_{A,Y})`. -/
abbrev zcM (Y A X : B) : (A ⊗ X) ⊗ Y ⟶ X ⊗ (Y ⊗ A) :=
  (braid A X ⊗ₘ 𝟙 Y) ≫ assoc X A Y ≫ (𝟙 X ⊗ₘ braid A Y)

/-- `Λ₁`: `zbTheta A X Y` before `b_{Y⊗A,X}`, then the kill `ν_{X,Y⊗A}` behind `M`. Event-free. -/
def zcLambda₁ (Y A X : B) : braid (A ⊗ X) Y ≫ assocInv Y A X ≫ braid (Y ⊗ A) X ≅ zcM Y A X :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (zbTheta A X Y) (braid (Y ⊗ A) X) ≪⊗≫
    whiskerLeftIso (zcM Y A X) (syllepsis X (Y ⊗ A)) ≪⊗≫ Iso.refl _

/-- `Λ₂`: `zbThetaSnk Y A X` behind `b_{A⊗X,Y}`, then the kill `ν_{A⊗X,Y}` before `M`. Event-free. -/
def zcLambda₂ (Y A X : B) : braid (A ⊗ X) Y ≫ assocInv Y A X ≫ braid (Y ⊗ A) X ≅ zcM Y A X :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (braid (A ⊗ X) Y) (zbThetaSnk Y A X) ≪⊗≫
    whiskerRightIso (syllepsis (A ⊗ X) Y) (zcM Y A X) ≪⊗≫ Iso.refl _

/-- **`Λ₁ = Λ₂`** (a proposition): the statement (ZC) reduces to. Three 0-cells, no event, no triangle 2-cell. -/
def ZbLambdaEq (Y A X : B) : Prop :=
  zcLambda₁ Y A X = zcLambda₂ Y A X

/-- **Step (a)**: (ZC) from `Λ₁ = Λ₂` — the symmetry axiom as a zigzag at `(Y, A ⊗ X)` and at `(X, Y ⊗ A)`, three interchanges
(`Cattrace.ZbThetaEqSnkAbstract.thetaEqSnk_of_lambdaEq`). -/
theorem zbThetaEqSnk_of_lambdaEq (Y A X : B) (h : ZbLambdaEq Y A X) : ZbThetaEqSnk Y A X :=
  Cattrace.ZbThetaEqSnkAbstract.thetaEqSnk_of_lambdaEq (syllepsis Y (A ⊗ X)) (syllepsis (A ⊗ X) Y) (syllepsis (Y ⊗ A) X) (syllepsis X (Y ⊗ A))
    (zbTheta A X Y) (zbThetaSnk Y A X)
    (SymmetricMonoidalBicategoryWeak.syllepsis_symmetry Y (A ⊗ X))
    (SymmetricMonoidalBicategoryWeak.syllepsis_symmetry X (Y ⊗ A)) h

end Cattrace.ZigzagBraided
