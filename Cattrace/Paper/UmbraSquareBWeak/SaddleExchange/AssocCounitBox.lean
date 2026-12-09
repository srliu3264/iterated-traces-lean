import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.BoxLemmas
import Cattrace.Bicategory.ComponentModificationConj
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger
import Cattrace.Bicategory.Monoidal.ModificationAxioms
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# (ASSOC-COUNIT-BOX) proved: the counit `a• ⊙ a ≅ 𝟙` of the associator is a modification in a box on its first strand

Two theorems, proved, no `sorry` (proved by SHEAF G4 hand SXC, 2026-12-02). The second is
`sxAssocCounitBox f X Y : SXAssocCounitBox f X Y`, the second proposition of
`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.BoxLemmas`, unchanged: for a box `f : Z ⟶ Z'`, the counit
`a•_{Z,X,Y} ⊙ a_{Z,X,Y} ≅ 𝟙` (`assocCounit`) satisfies the modification axiom between the square of the word `a• ⊙ a` at the box
`f ⊗ U_{X⊗Y}`, written in the passenger cells `Cattrace.ZigzagBraided.zpAssocInvIdRight f X Y`, `Cattrace.ZigzagBraided.zpAssocIdRight f X Y`
(`Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger`), and the identity square. It is a box lemma of the saddle exchange (SX),
the proposition `SaddleExchange d M P` of the statement module (`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeStatements`).

`a`, `a•` are the associator and its adjoint inverse, `U` an identity 1-cell; `τ = tensorIdRight f X Y` is the unit constraint of `⊗`
from the box `f ⊗ (U_X ⊗ U_Y)` to the box `f ⊗ U_{X⊗Y}`.

## Proof

The landed `assocCounit_isModif f (𝟙 X) (𝟙 Y)` (`Cattrace.Bicategory.Monoidal.ModificationAxioms`) is the modification axiom of the
counit at the box `f ⊗ (U_X ⊗ U_Y)`. `ComponentModificationConj.isModif_conj`
(`Cattrace.Bicategory.ComponentModificationConj`) carries it to the box `f ⊗ U_{X⊗Y}`, on both sides, since the squares
are conjugate by `τ`:

* `sxAssocCounitBox_src`: `compNat (Cattrace.ZigzagBraided.zpAssocInvIdRight f X Y) (Cattrace.ZigzagBraided.zpAssocIdRight f X Y)` is
  `compNat (assocInvNat f (𝟙 X) (𝟙 Y)) (assocNat f (𝟙 X) (𝟙 Y))` conjugated by `τ` on both sides — by `ComponentModificationConj.compNat_conj`:
  `Cattrace.ZigzagBraided.zpAssocInvIdRight f X Y` is by definition `τ⁻¹` followed by `assocInvNat f (𝟙 X) (𝟙 Y)`, and `Cattrace.ZigzagBraided.zpAssocIdRight f X Y` is
  `assocNat f (𝟙 X) (𝟙 Y)` followed by `τ`;
* the identity squares at the two boxes are conjugate (`ComponentModificationConj.idNat_conj`).

**The class.** The two theorems bind `SymmetricMonoidalBicategoryWeak`, the class over which the proposition is typed. Landed cells:
`assocCounit`, `tensorIdRight`, `assocNat`, `assocInvNat` (`Cattrace.Bicategory.Monoidal.Struct`).

**Source.** No document states it; it is the box lemma (ASSOC-COUNIT-BOX) of the proofs of (CORE-BOX) and (CURL-BOX), the
box-carrying propositions `SXCoreBox d P M` (`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CurlPrimeHub`) and
`SXCurlBox d P M` (`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CurlHub`) of the proof of (SX).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The square of the word `a• ⊙ a` at the box `f ⊗ U_{X⊗Y}`, in passenger cells, is its square at `f ⊗ (U_X ⊗ U_Y)` conjugated by
`tensorIdRight f X Y` on both sides. -/
theorem sxAssocCounitBox_src {Z Z' : B} (f : Z ⟶ Z') (X Y : B) :
    (tensorIdRight f X Y).hom ▷ (assocInv Z' X Y ≫ assoc Z' X Y) ≫
        (compNat (Cattrace.ZigzagBraided.zpAssocInvIdRight f X Y) (Cattrace.ZigzagBraided.zpAssocIdRight f X Y)).hom =
      (compNat (assocInvNat f (𝟙 X) (𝟙 Y)) (assocNat f (𝟙 X) (𝟙 Y))).hom ≫
        (assocInv Z X Y ≫ assoc Z X Y) ◁ (tensorIdRight f X Y).hom := by
  refine ComponentModificationConj.compNat_conj (tensorIdRight f X Y) (Iso.refl _) (tensorIdRight f X Y) ?_ ?_
  · rw [show (Cattrace.ZigzagBraided.zpAssocInvIdRight f X Y).hom =
        (tensorIdRight f X Y).inv ▷ assocInv Z' X Y ≫ (assocInvNat f (𝟙 X) (𝟙 Y)).hom from rfl,
      hom_inv_whiskerRight_assoc, Iso.refl_hom, whiskerLeft_id, Category.comp_id]
  · rw [show (Cattrace.ZigzagBraided.zpAssocIdRight f X Y).hom =
        (assocNat f (𝟙 X) (𝟙 Y)).hom ≫ assoc Z X Y ◁ (tensorIdRight f X Y).hom from rfl,
      Iso.refl_hom, id_whiskerRight, Category.id_comp]

/-- **(ASSOC-COUNIT-BOX)**: the counit `a•_{Z,X,Y} ⊙ a_{Z,X,Y} ≅ 1` is a modification in a box `f` on the first strand, the squares
written in passenger cells. -/
theorem sxAssocCounitBox {Z Z' : B} (f : Z ⟶ Z') (X Y : B) : SXAssocCounitBox f X Y :=
  ComponentModificationConj.isModif_conj (tensorIdRight f X Y) (tensorIdRight f X Y) (sxAssocCounitBox_src f X Y)
    (ComponentModificationConj.idNat_conj (tensorIdRight f X Y)) (assocCounit_isModif f (𝟙 X) (𝟙 Y))

end TwoDualizableData

end Cattrace
