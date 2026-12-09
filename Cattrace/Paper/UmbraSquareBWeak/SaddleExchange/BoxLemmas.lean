import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Lemmas
import Cattrace.Bicategory.ComponentModification
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger

/-!
# Two box lemmas of the saddle exchange (SX), shared by (CORE-BOX) and (CURL-BOX), as named propositions

Two propositions; no theorem — nothing is proved here, and there is no `sorry` (typed by SHEAF G4 hand SX, 2026-12-02). (SX) is the
saddle exchange, the proposition `SaddleExchange d M P` of the statement module
(`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeStatements`); (CORE-BOX) and (CURL-BOX) are the box-carrying propositions `SXCoreBox d P M`
(`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CurlPrimeHub`) and `SXCurlBox d P M`
(`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CurlHub`) of its proof. Both carry a box — a 1-cell `f : Z ⟶ Z'` on ONE strand —
across structure cells; the two propositions of this module say that these cells are modifications in such a box. They are stated
on generic 0-cells and take no dualizable datum.

`b` is the braiding, `a`, `a•` the associator and its adjoint inverse, `U` an identity 1-cell. `IsModif n n' θ θ'`
(`Cattrace.Bicategory.ComponentModification`) is the modification axiom of the pair `(θ, θ')` between the squares `n`, `n'`; `compNat`
is the vertical composite of squares and `idNat` the identity square. The squares are written in the passenger cells
`Cattrace.ZigzagBraided.zpAssocIdLeft`, `Cattrace.ZigzagBraided.zpAssocIdRight`, `Cattrace.ZigzagBraided.zpAssocInvIdRight` (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger`), which
carry a 1-cell on one strand through `a`, resp. `a•`, in `blockInterchange` (`Cattrace.Bicategory.Monoidal.ShadowRearrangement`) and in
the pseudonaturality squares of `b` at an identity.

* (Θ-NAT-BOX) `SXThetaNatBox X Y f`: the cell `Θ_{X,Y,−} = Cattrace.ZigzagBraided.zbTheta X Y −`
  (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic`) is a modification in a box `f` on its THIRD strand —
  `IsModif` of `(Cattrace.ZigzagBraided.zbTheta X Y Z').hom`, `(Cattrace.ZigzagBraided.zbTheta X Y Z).hom` between the square of the source word `b_{X⊗Y,Z} ⊙ a•`,
  `compNat (braidNat (𝟙 (X ⊗ Y)) f) (Cattrace.ZigzagBraided.zpAssocInvIdRight f X Y)`, and the square of the target word
  `(b_{X,Y} ⊗ U) ⊙ a ⊙ (U ⊗ b_{X,Z}) ⊙ b_{Y,Z⊗X}`, the `compNat` of `blockInterchange (braid X Y) f`, `Cattrace.ZigzagBraided.zpAssocIdLeft Y X f`,
  `whiskerNatLeft (𝟙 Y) (braidNat (𝟙 X) f)`, `braidNat (𝟙 Y) (f ⊗ₘ 𝟙 X)`. It is the box form of N9, (Θ-NAT) `SXThetaNat f g h` of
  `Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Lemmas`, at identities on the first two strands.
* (ASSOC-COUNIT-BOX) `SXAssocCounitBox f X Y`: the counit `a•_{Z,X,Y} ⊙ a_{Z,X,Y} ≅ 𝟙` of the associator (`assocCounit`,
  `Cattrace.Bicategory.Monoidal.Struct`) is a modification in a box `f` on its FIRST strand — `IsModif` of `(assocCounit Z' X Y).hom`,
  `(assocCounit Z X Y).hom` between `compNat (Cattrace.ZigzagBraided.zpAssocInvIdRight f X Y) (Cattrace.ZigzagBraided.zpAssocIdRight f X Y)` (the box through `a•` and back
  through `a`) and the identity square `idNat (f ⊗ₘ 𝟙 (X ⊗ Y))`.

They are proved in `Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.ThetaNatBox` (`sxThetaNatBox`) and
`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.AssocCounitBox` (`sxAssocCounitBox`).

**The class.** Both are typed over `SymmetricMonoidalBicategoryWeak`; there is no theorem, so nothing binds a class.

**Source.** No document states them; they are typed here as the two box lemmas of the proofs of (CORE-BOX) and (CURL-BOX).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

noncomputable section

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(Θ-NAT-BOX)** (a proposition; NOT proved here): the cell `Θ_{X,Y,Z} = Cattrace.ZigzagBraided.zbTheta X Y Z` is a modification in a box `f` on its third strand, the
squares written in passenger cells (module docstring). Used at `(X, Y) = (A*, A)` with `f = M` in `SXCoreBox` and `f = P` in
`SXCurlBox`. -/
def SXThetaNatBox (X Y : B) {Z Z' : B} (f : Z ⟶ Z') : Prop :=
  IsModif
    (compNat (braidNat (𝟙 (X ⊗ Y)) f) (Cattrace.ZigzagBraided.zpAssocInvIdRight f X Y))
    (compNat (blockInterchange (braid X Y) f)
      (compNat (Cattrace.ZigzagBraided.zpAssocIdLeft Y X f)
        (compNat (whiskerNatLeft (𝟙 Y) (braidNat (𝟙 X) f)) (braidNat (𝟙 Y) (f ⊗ₘ 𝟙 X)))))
    (Cattrace.ZigzagBraided.zbTheta X Y Z').hom (Cattrace.ZigzagBraided.zbTheta X Y Z).hom

/-- **(ASSOC-COUNIT-BOX)** (a proposition; NOT proved here): the counit `a•_{Z,X,Y} ⊙ a_{Z,X,Y} ≅ 1` is a modification in a box `f` on
the first strand, the squares written in passenger cells: `f ⊗ U_{X⊗Y}` through `a•` (`Cattrace.ZigzagBraided.zpAssocInvIdRight f X Y`) and back
through `a` (`Cattrace.ZigzagBraided.zpAssocIdRight f X Y`) is the identity square under the counit. Used for `M` in `SXCurlBox` and for the inserted
pairs `a• ⊙ a` of `θ⁻¹` in `SXCoreBox`, `SXCurlBox`. -/
def SXAssocCounitBox {Z Z' : B} (f : Z ⟶ Z') (X Y : B) : Prop :=
  IsModif
    (compNat (Cattrace.ZigzagBraided.zpAssocInvIdRight f X Y) (Cattrace.ZigzagBraided.zpAssocIdRight f X Y))
    (idNat (f ⊗ₘ 𝟙 (X ⊗ Y)))
    (assocCounit Z' X Y).hom (assocCounit Z X Y).hom

end

end TwoDualizableData

end Cattrace
