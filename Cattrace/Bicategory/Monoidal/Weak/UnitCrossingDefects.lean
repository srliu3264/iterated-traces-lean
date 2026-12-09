import Cattrace.Bicategory.Monoidal.Weak.SourcePassUnitCore
import Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisDefects
import Cattrace.Bicategory.EquivalenceCancel
import Cattrace.Bicategory.EquivalenceCancelSection
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.PseudonaturalAdjointEquivalence

/-!
# The two unit defects read on the crossings, and the defect cell of the unit core of the source pass

Three cells, one named PROPOSITION that is not proved here, and five theorems that are proved; no `sorry`; no unit statement is proved
or assumed (typed and proved by SHEAF G4 hand UQ, 2026-12-02).

## In words

`I` is the unit 0-cell, `U_W` the identity 1-cell, `b` the braiding, `L_W : I ⊗ W ⟶ W` and `R_W : W ⊗ I ⟶ W` the unitors, `R•_W` the adjoint
inverse of `R_W`. `unitZetaTensorDefect Z T` is a 2-automorphism of `R_{Z⊗T} ⊙ b_{Z,T}` and `unitUTensorDefect X Z` one of `L_{X⊗Z} ⊙ b_{X,Z}`
(`Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisDefects`). The unitors are adjoint equivalences, so each defect is its unitor
whiskered with ONE 2-automorphism of the CROSSING:

* `unitZetaCrossingDefect Z T : b_{Z,T} ≅ b_{Z,T}` — the left cancellation of `unitZetaTensorDefect Z T` along `R_{Z⊗T}`
  (`Bicategory.leftCancelIso` with the counit of `R` at `Z ⊗ T`; `Cattrace.Bicategory.EquivalenceCancel`).
  `runit_whiskerLeft_unitZetaCrossingDefect`: `R_{Z⊗T} ◁ (unitZetaCrossingDefect Z T).hom = (unitZetaTensorDefect Z T).hom`;
  `whiskerLeftIso_runit_unitZetaCrossingDefect`: the same as an equation of isomorphisms.
* `unitUCrossingDefect X Z : b_{X,Z} ≅ b_{X,Z}` — the same for `unitUTensorDefect X Z` along `L_{X⊗Z}`;
  `lunit_whiskerLeft_unitUCrossingDefect`, `whiskerLeftIso_lunit_unitUCrossingDefect`.
* `sourcePassCoreDefect R' A` — **the defect cell of the unit core of the source pass**: the inverse of `unitZetaCrossingDefect R' A`
  whiskered behind by `(R•_A ⊗ U_{R'}) ⊙ (b_{A,I} ⊗ U_{R'})`, a 2-automorphism of the word
  `sourcePassCoreSrc R' A = b_{R',A} ⊙ (R•_A ⊗ U_{R'}) ⊙ (b_{A,I} ⊗ U_{R'})` of `Cattrace.Bicategory.Monoidal.Weak.SourcePassUnitCore`: the
  `ζ`-defect at `R' ⊗ A` read on the first letter of that word.

## The proposition

`SourcePassCoreDefect R' A : Prop := SourcePassCoreUpTo R' A (sourcePassCoreDefect R' A)` — the unit core of the source pass holds up
to the `ζ`-defect on its crossing; by `sourcePassCoreDefect_iff` (`Iff.rfl`) it reads
`sourcePassCoreMirror R' A = sourcePassCoreDefect R' A ≪≫ sourcePassCoreLower R' A`. It is `SourcePassCoreUpTo`, the declaration
docstrings' (T1), at this cell. Not proved here.

## The class and the proofs

Everything binds `BraidedMonoidalBicategoryHexStructWeak`. The two whiskering theorems are the section identity of the left
cancellation along an adjoint equivalence, `Bicategory.whiskerLeft_leftCancel` (`Cattrace.Bicategory.EquivalenceCancelSection`), with
the left triangle identity of the component at `Z ⊗ T`, resp. `X ⊗ Z`, of the right, resp. left, unitor (Mathlib's
`Bicategory.Equivalence.left_triangle_hom`); the two isomorphism forms follow by `Iso.ext`.

**Source.** No document states it. No datum, no event, no box and no syllepsis occurs.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

noncomputable section

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- **The `ζ`-defect at a tensor, read on the crossing**: the 2-automorphism of `b_{Z,T}` cancelled from `unitZetaTensorDefect Z T`
along the right unitor `R_{Z⊗T}`. -/
def unitZetaCrossingDefect (Z T : B) : braid Z T ≅ braid Z T :=
  Bicategory.leftCancelIso (e := runit (Z ⊗ T)) (e' := runitInv (Z ⊗ T))
    (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) (Z ⊗ T)) (unitZetaTensorDefect Z T)

/-- **The `u`-defect at a tensor, read on the crossing**: the 2-automorphism of `b_{X,Z}` cancelled from `unitUTensorDefect X Z` along
the left unitor `L_{X⊗Z}`. -/
def unitUCrossingDefect (X Z : B) : braid X Z ≅ braid X Z :=
  Bicategory.leftCancelIso (e := lunit (X ⊗ Z)) (e' := lunitInv (X ⊗ Z))
    (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) (X ⊗ Z)) (unitUTensorDefect X Z)

/-- `R_{Z⊗T} ◁ (the ζ-defect on the crossing) = unitZetaTensorDefect Z T`. -/
theorem runit_whiskerLeft_unitZetaCrossingDefect (Z T : B) :
    runit (Z ⊗ T) ◁ (unitZetaCrossingDefect Z T).hom = (unitZetaTensorDefect Z T).hom :=
  Bicategory.whiskerLeft_leftCancel (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) (Z ⊗ T))
    (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) (Z ⊗ T))
    ((runitEquiv B).app (Z ⊗ T)).left_triangle_hom (unitZetaTensorDefect Z T).hom

/-- `L_{X⊗Z} ◁ (the u-defect on the crossing) = unitUTensorDefect X Z`. -/
theorem lunit_whiskerLeft_unitUCrossingDefect (X Z : B) :
    lunit (X ⊗ Z) ◁ (unitUCrossingDefect X Z).hom = (unitUTensorDefect X Z).hom :=
  Bicategory.whiskerLeft_leftCancel (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) (X ⊗ Z))
    (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) (X ⊗ Z))
    ((lunitEquiv B).app (X ⊗ Z)).left_triangle_hom (unitUTensorDefect X Z).hom

/-- The same as isomorphisms. -/
theorem whiskerLeftIso_runit_unitZetaCrossingDefect (Z T : B) :
    whiskerLeftIso (runit (Z ⊗ T)) (unitZetaCrossingDefect Z T) = unitZetaTensorDefect Z T :=
  Iso.ext (runit_whiskerLeft_unitZetaCrossingDefect Z T)

/-- The same as isomorphisms. -/
theorem whiskerLeftIso_lunit_unitUCrossingDefect (X Z : B) :
    whiskerLeftIso (lunit (X ⊗ Z)) (unitUCrossingDefect X Z) = unitUTensorDefect X Z :=
  Iso.ext (lunit_whiskerLeft_unitUCrossingDefect X Z)

/-- **The defect cell of the unit core of the source pass**: the inverse of the `ζ`-defect on the crossing `b_{R',A}`, whiskered
behind by the other two letters of the source word. -/
def sourcePassCoreDefect (R' A : B) : sourcePassCoreSrc R' A ≅ sourcePassCoreSrc R' A :=
  whiskerRightIso (unitZetaCrossingDefect R' A).symm ((runitInv A ⊗ₘ 𝟙 R') ≫ (braid A (unitObj B) ⊗ₘ 𝟙 R'))

/-- **(T1) of record: the unit core of the source pass up to its defect** (a proposition; NOT proved here; no hypothesis is to be
used): the mirror route is the defect cell followed by the lower route. No datum; no triangle 2-cell; no syllepsis. -/
def SourcePassCoreDefect (R' A : B) : Prop :=
  SourcePassCoreUpTo R' A (sourcePassCoreDefect R' A)

/-- (T1) written out. -/
theorem sourcePassCoreDefect_iff (R' A : B) :
    SourcePassCoreDefect R' A ↔ sourcePassCoreMirror R' A = sourcePassCoreDefect R' A ≪≫ sourcePassCoreLower R' A :=
  Iff.rfl

end

end BraidedMonoidalBicategory

end Cattrace
