import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.BoxLemmas
import Cattrace.Bicategory.ComponentModificationConj
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.ThetaNat
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.Monoidal.WhiskerNatLean
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# (Θ-NAT-BOX) proved: `Θ` is a modification in a box on its third strand, in passenger cells

Four theorems, proved, no `sorry` (proved by SHEAF G4 hand SXC, 2026-12-02). The last is
`sxThetaNatBox X Y f : SXThetaNatBox X Y f`, the first proposition of
`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.BoxLemmas`, unchanged: the cell `Θ_{X,Y,−} = Cattrace.ZigzagBraided.zbTheta X Y −`
(`Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic`) satisfies the modification axiom in a box `f : Z ⟶ Z'` on its third strand,
the squares of its source word `b_{X⊗Y,Z} ⊙ a•` and of its target word `(b_{X,Y} ⊗ U) ⊙ a ⊙ (U ⊗ b_{X,Z}) ⊙ b_{Y,Z⊗X}` written in the passenger
cells of `Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger`. It is a box lemma of the saddle exchange (SX), the proposition
`SaddleExchange d M P` of the statement module (`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeStatements`).

`b` is the braiding, `a`, `a•` the associator and its adjoint inverse, `U` an identity 1-cell; `ι = tensorIdLeft X Y f` is the unit
constraint of `⊗` from the box `(U_X ⊗ U_Y) ⊗ f` to the box `U_{X⊗Y} ⊗ f`.

## Proof

N9, (Θ-NAT) — the theorem `sxThetaNat (𝟙 X) (𝟙 Y) f` of `Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.ThetaNat` — is
the modification axiom of `Θ` at the box `(U_X ⊗ U_Y) ⊗ f`. `ComponentModificationConj.isModif_conj_left`
(`Cattrace.Bicategory.ComponentModificationConj`) carries it to the box `U_{X⊗Y} ⊗ f`, since the two pairs of squares
are conjugate by `ι`:

* `sxThetaNatBox_src` — the source word: the square `compNat (braidNat (𝟙 (X ⊗ Y)) f) (Cattrace.ZigzagBraided.zpAssocInvIdRight f X Y)` is
  `compNat (braidNat (𝟙 X ⊗ₘ 𝟙 Y) f) (assocInvNat f (𝟙 X) (𝟙 Y))` conjugated by `ι`. By `ComponentModificationConj.compNat_conj_left`: the landed
  `braidNat_natural` (`Cattrace.Bicategory.Monoidal.BraidingNaturality`) at the unit constraint of `⊗` at `(X, Y)` and `𝟙 f` turns
  `tensorIdLeft X Y f` in front of `b` into `tensorIdRight f X Y` behind it; `Cattrace.ZigzagBraided.zpAssocInvIdRight f X Y` is by definition
  `tensorIdRight f X Y` inverted followed by `assocInvNat f (𝟙 X) (𝟙 Y)`.
* `sxThetaNatBox_interchange` — the square `whiskerNatRight (braidNat (𝟙 X) (𝟙 Y)) f` is `blockInterchange (braid X Y) f` between
  the unit constraints `tensorIdLeft X Y f` and `tensorIdLeft Y X f`: `braidNat (𝟙 X) (𝟙 Y)` is the unit swap `unitSwapIso`
  (`Cattrace.Bicategory.Monoidal.SlotRemovalSteps`) of the braiding, by `braidNat_id_id_hom`
  (`Cattrace.Bicategory.Monoidal.BraidingNaturality`), and the landed `whiskerNatRight_unitSwapIso`
  (`Cattrace.Bicategory.Monoidal.WhiskerNatLean`) reads `whiskerNatRight` of a unit swap as `blockInterchange` between the two
  constraints.
* `sxThetaNatBox_tgt` — the target word: the `compNat` of `blockInterchange (braid X Y) f`, `Cattrace.ZigzagBraided.zpAssocIdLeft Y X f`,
  `whiskerNatLeft (𝟙 Y) (braidNat (𝟙 X) f)`, `braidNat (𝟙 Y) (f ⊗ₘ 𝟙 X)` is the `compNat` of
  `whiskerNatRight (braidNat (𝟙 X) (𝟙 Y)) f`, `assocNat (𝟙 Y) (𝟙 X) f` and the same last two squares, conjugated by `ι`. By
  `ComponentModificationConj.compNat_conj_left` with `sxThetaNatBox_interchange` and `ComponentModificationConj.compNat_conj_fst`; `Cattrace.ZigzagBraided.zpAssocIdLeft Y X f`
  is by definition `tensorIdLeft Y X f` inverted followed by `assocNat (𝟙 Y) (𝟙 X) f`.

**The class.** The four theorems bind `SymmetricMonoidalBicategoryWeak`, the class over which the proposition is typed. Landed cells:
`tensorIdLeft`, `tensorIdRight`, `assocNat`, `assocInvNat`, `whiskerNatRight`, `whiskerNatLeft` (`Cattrace.Bicategory.Monoidal.Struct`);
`blockInterchange` (`Cattrace.Bicategory.Monoidal.ShadowRearrangement`).

**Source.** No document states it; it is the box lemma (Θ-NAT-BOX) of the proofs of (CORE-BOX) and (CURL-BOX), the box-carrying
propositions `SXCoreBox d P M` (`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CurlPrimeHub`) and `SXCurlBox d P M`
(`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CurlHub`) of the proof of (SX).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The square of `b_{X,Y} ⊗ U` at the box `(U_X ⊗ U_Y) ⊗ f` (the pseudonaturality cell `b_{(U_X,U_Y)}` tensored with `f`) is the
interchange of the blocks `b_{X,Y}` and `f`, between the unit constraints `tensorIdLeft X Y f` and `tensorIdLeft Y X f`.
Proof: `b_{(U_X,U_Y)}` is the unit swap through `ι_{X,Y}`, `ι_{Y,X}` (`braidNat_id_id_hom`), and the landed
`whiskerNatRight_unitSwapIso` reads `whiskerNatRight` of a unit swap as `blockInterchange` between the two constraints. -/
theorem sxThetaNatBox_interchange (X Y : B) {Z Z' : B} (f : Z ⟶ Z') :
    (tensorIdLeft X Y f).hom ▷ (braid X Y ⊗ₘ 𝟙 Z') ≫ (blockInterchange (braid X Y) f).hom =
      (whiskerNatRight (braidNat (𝟙 X) (𝟙 Y)) f).hom ≫ (braid X Y ⊗ₘ 𝟙 Z) ◁ (tensorIdLeft Y X f).hom := by
  have e : braidNat (𝟙 X) (𝟙 Y) =
      MonoidalBicategory.unitSwapIso ((tensorFun B).mapId (X, Y)) ((tensorFun B).mapId (Y, X)) (braid X Y) :=
    Iso.ext (by rw [BraidedMonoidalBicategory.braidNat_id_id_hom, MonoidalBicategory.unitSwapIso_hom])
  have h := congrArg Iso.hom (MonoidalBicategory.whiskerNatRight_unitSwapIso ((tensorFun B).mapId (X, Y))
    ((tensorFun B).mapId (Y, X)) (braid X Y) f)
  rw [e, h]
  show _ = ((tensorIdLeft X Y f).hom ▷ (braid X Y ⊗ₘ 𝟙 Z') ≫ (blockInterchange (braid X Y) f).hom ≫
    (braid X Y ⊗ₘ 𝟙 Z) ◁ (tensorIdLeft Y X f).inv) ≫ (braid X Y ⊗ₘ 𝟙 Z) ◁ (tensorIdLeft Y X f).hom
  simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]

/-- The square of the source word `b_{X⊗Y,Z} ⊙ a•` at the box `U_{X⊗Y} ⊗ f`, in passenger cells, is its square at
`(U_X ⊗ U_Y) ⊗ f` conjugated by `tensorIdLeft X Y f`. -/
theorem sxThetaNatBox_src (X Y : B) {Z Z' : B} (f : Z ⟶ Z') :
    (tensorIdLeft X Y f).hom ▷ (braid (X ⊗ Y) Z' ≫ assocInv Z' X Y) ≫
        (compNat (braidNat (𝟙 (X ⊗ Y)) f) (Cattrace.ZigzagBraided.zpAssocInvIdRight f X Y)).hom =
      (compNat (braidNat (𝟙 X ⊗ₘ 𝟙 Y) f) (assocInvNat f (𝟙 X) (𝟙 Y))).hom := by
  refine ComponentModificationConj.compNat_conj_left (tensorIdLeft X Y f) (tensorIdRight f X Y) ?_ ?_
  · exact BraidedMonoidalBicategory.braidNat_natural ((tensorFun B).mapId (X, Y)).hom (𝟙 f)
  · rw [show (Cattrace.ZigzagBraided.zpAssocInvIdRight f X Y).hom =
        (tensorIdRight f X Y).inv ▷ assocInv Z' X Y ≫ (assocInvNat f (𝟙 X) (𝟙 Y)).hom from rfl,
      hom_inv_whiskerRight_assoc]

/-- The square of the target word `(b_{X,Y} ⊗ U) ⊙ a ⊙ (U ⊗ b_{X,Z}) ⊙ b_{Y,Z⊗X}` at the box `U_{X⊗Y} ⊗ f`, in passenger cells, is
its square at `(U_X ⊗ U_Y) ⊗ f` conjugated by `tensorIdLeft X Y f`. -/
theorem sxThetaNatBox_tgt (X Y : B) {Z Z' : B} (f : Z ⟶ Z') :
    (tensorIdLeft X Y f).hom ▷
          ((braid X Y ⊗ₘ 𝟙 Z') ≫ assoc Y X Z' ≫ (𝟙 Y ⊗ₘ braid X Z') ≫ braid Y (Z' ⊗ X)) ≫
        (compNat (blockInterchange (braid X Y) f)
          (compNat (Cattrace.ZigzagBraided.zpAssocIdLeft Y X f)
            (compNat (whiskerNatLeft (𝟙 Y) (braidNat (𝟙 X) f)) (braidNat (𝟙 Y) (f ⊗ₘ 𝟙 X))))).hom =
      (compNat (whiskerNatRight (braidNat (𝟙 X) (𝟙 Y)) f)
        (compNat (assocNat (𝟙 Y) (𝟙 X) f)
          (compNat (whiskerNatLeft (𝟙 Y) (braidNat (𝟙 X) f)) (braidNat (𝟙 Y) (f ⊗ₘ 𝟙 X))))).hom := by
  refine ComponentModificationConj.compNat_conj_left (tensorIdLeft X Y f) (tensorIdLeft Y X f) ?_ ?_
  · exact sxThetaNatBox_interchange X Y f
  · refine ComponentModificationConj.compNat_conj_fst (tensorIdLeft Y X f) ?_
    rw [show (Cattrace.ZigzagBraided.zpAssocIdLeft Y X f).hom =
        (tensorIdLeft Y X f).inv ▷ assoc Y X Z' ≫ (assocNat (𝟙 Y) (𝟙 X) f).hom from rfl,
      hom_inv_whiskerRight_assoc]

/-- **(Θ-NAT-BOX)**: the cell `Θ_{X,Y,−} = Cattrace.ZigzagBraided.zbTheta X Y −` is a modification in a box `f` on its third strand, the squares written in passenger
cells. -/
theorem sxThetaNatBox (X Y : B) {Z Z' : B} (f : Z ⟶ Z') : SXThetaNatBox X Y f :=
  ComponentModificationConj.isModif_conj_left (tensorIdLeft X Y f) (sxThetaNatBox_src X Y f) (sxThetaNatBox_tgt X Y f)
    (sxThetaNat (𝟙 X) (𝟙 Y) f)

end TwoDualizableData

end Cattrace
