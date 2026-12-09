import Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Gen

/-!
# The comparison of ζ built through the source with ζ built through the sink: three regions and a unit fact, four propositions

Four propositions and no proof (typed by SHEAF G4 hand UC, 2026-12-02), in the namespace `Cattrace.ZigzagBraided`, over a symmetric weak monoidal bicategory. They are
stated for 0-cells and for raw 1-cells — a source `c : I ⟶ Z`, a sink `e : W ⟶ I` —; no triangle 2-cell enters. Notation: `I` is the unit 0-cell,
`U_Y` the identity 1-cell of `Y`, `b` the braiding and `b_{(f,g)} = braidNat f g` its pseudonaturality cell, `ν` the syllepsis, `a`, `a•` the
associator and its adjoint inverse, `L`, `R` the unitors and `L•`, `R•` their adjoint inverses, `⊙` composition in diagrammatic order.

**The letters.** (ζ-snk) is the proposition `ZigzagBraidedEqSnkGen c e` of `Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk`, for a source
`c : I ⟶ A' ⊗ X` and a sink `e : Y ⊗ A' ⟶ I`: `zigzagBraidedGen c e = zigzagBraidedSnkGen c e` — the cell ζ at three 0-cells built through the source
(`Cattrace.Bicategory.Monoidal.ZigzagBraided.Gen`) equals the cell built through the sink. (UR), (ZA), (ZB), (ZC) are the four propositions
of this module — a unit fact and the three regions into which that comparison is cut:

* **(UR)** `SyllepsisUnitRight Y` — the syllepsis at the unit in the second slot: `runitInv_iso_lunitInv_braidUnit Y : R•_Y ≅ L•_Y ⊙ b_{I,Y}`
  (`Cattrace.Bicategory.Monoidal.BraidingUnit`) is `ν_{Y,I}⁻¹` behind `R•_Y` followed by `braidUnitInvZeta Y : R•_Y ⊙ b_{Y,I} ≅ L•_Y`
  (`Cattrace.Bicategory.Monoidal.NecklaceMoves`) in front of `b_{I,Y}`. One 0-cell.
* **(ZA)** `ZbSrcGenEqSnk Y c` — the source pass: `zbSrcGen Y c : R•_Y ⊙ (U_Y ⊗ c) ≅ L•_Y ⊙ ((c ⊗ U_Y) ⊙ b_{Z,Y})`
  (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Gen`) is `ν_{Y,Z}⁻¹` behind `R•_Y ⊙ (U_Y ⊗ c)` followed by
  `zbSrcSnk Y c : R•_Y ⊙ ((U_Y ⊗ c) ⊙ b_{Y,Z}) ≅ L•_Y ⊙ (c ⊗ U_Y)` (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk`) in front of
  `b_{Z,Y}`.
* **(ZB)** `SinkSlideUpEqSnk X e` — the sink pass: `sinkSlideUp e X` (`Cattrace.Bicategory.Monoidal.NecklaceMoves`) is `ν_{W,X}⁻¹` in front of
  `(e ⊗ U_X) ⊙ L_X` followed by `zbSnkGen X e : b_{X,W} ⊙ ((e ⊗ U_X) ⊙ L_X) ≅ (U_X ⊗ e) ⊙ R_X`
  (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Gen`) behind `b_{W,X}`.
* **(ZC)** `ZbThetaEqSnk Y A' X` — the middle region, three 0-cells and no event: `ν_{Y,A'⊗X}⁻¹` in front of `a•_{Y,A',X}` followed by
  `zbTheta A' X Y` (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic`) behind `b_{Y,A'⊗X}` equals `ν_{Y⊗A',X}⁻¹` behind `a•_{Y,A',X}` followed
  by `zbThetaSnk Y A' X` (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk`) in front of `b_{X,Y⊗A'}`; both sides are 2-isomorphisms
  `a•_{Y,A',X} ≅ b_{Y,A'⊗X} ⊙ (b_{A',X} ⊗ U_Y) ⊙ a_{X,A',Y} ⊙ (U_X ⊗ b_{A',Y}) ⊙ b_{X,Y⊗A'}`.

**The class.** The four propositions are typed over and bind `SymmetricMonoidalBicategoryWeak B`, the class of the cells `zbSrcGen`, `zbSrcSnk`,
`zbSnkGen`, `zbTheta`, `zbThetaSnk` in their modules.

**Where they are proved.** (UR): `syllepsisUnitRight` (`Cattrace.Bicategory.Monoidal.Weak.SyllepsisUnitRight`). (ZA), from (UR):
`zbSrcGenEqSnk_of_unitRight` (`Cattrace.Bicategory.Monoidal.ZigzagBraided.SnkSource`). (ZB): `sinkSlideUpEqSnk`
(`Cattrace.Bicategory.Monoidal.ZigzagBraided.SnkSink`). (ZC): `zbThetaEqSnk` (`Cattrace.Bicategory.Monoidal.ZigzagBraided.ZbLambdaEqProof`).
(ζ-snk) from the three regions: `zigzagBraidedEqSnkGen_of_regions` (`Cattrace.Bicategory.Monoidal.ZigzagBraided.SnkAssembly`).

**Source.** No document states them; they are the cut of the comparison (ζ-snk) along its three cells.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ZigzagBraided

open Cattrace Cattrace.MonoidalBicategory Cattrace.BraidedMonoidalBicategory Cattrace.SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(UR)** (a proposition): the syllepsis at the unit in the second slot — `R•_Y ≅ L•_Y ⊙ b_{I,Y}` is `ν_{Y,I}⁻¹` followed by
`R•_Y ⊙ b_{Y,I} ≅ L•_Y`. No event, one 0-cell. -/
def SyllepsisUnitRight (Y : B) : Prop :=
  runitInv_iso_lunitInv_braidUnit Y =
    Iso.refl _ ≪⊗≫ whiskerLeftIso (runitInv Y) (syllepsis Y (unitObj B)).symm ≪⊗≫
      whiskerRightIso (braidUnitInvZeta Y) (braid (unitObj B) Y)

/-- **(ZA)** (a proposition): the source pass — `zbSrcGen Y c` is `ν_{Y,Z}⁻¹` behind the source followed by `zbSrcSnk Y c`. Raw source
`c : I ⟶ Z`, no triangle 2-cell. -/
def ZbSrcGenEqSnk {Z : B} (Y : B) (c : unitObj B ⟶ Z) : Prop :=
  zbSrcGen Y c =
    Iso.refl _ ≪⊗≫ whiskerLeftIso (runitInv Y ≫ (𝟙 Y ⊗ₘ c)) (syllepsis Y Z).symm ≪⊗≫
      whiskerRightIso (zbSrcSnk Y c) (braid Z Y) ≪⊗≫ Iso.refl _

/-- **(ZB)** (a proposition): the sink pass — `sinkSlideUp e X` is `ν_{W,X}⁻¹` before the sink followed by `zbSnkGen X e`. Raw sink
`e : W ⟶ I`, no triangle 2-cell. -/
def SinkSlideUpEqSnk {W : B} (X : B) (e : W ⟶ unitObj B) : Prop :=
  sinkSlideUp e X =
    Iso.refl _ ≪⊗≫ whiskerRightIso (syllepsis W X).symm ((e ⊗ₘ 𝟙 X) ≫ lunit X) ≪⊗≫
      whiskerLeftIso (braid W X) (zbSnkGen X e) ≪⊗≫ Iso.refl _

/-- **(ZC)** (a proposition): the middle of (ζ-snk), event-free — `ν_{Y,A'⊗X}⁻¹` followed by `zbTheta A' X Y` is `ν_{Y⊗A',X}⁻¹` followed
by `zbThetaSnk Y A' X`. Three 0-cells, no event. -/
def ZbThetaEqSnk (Y A' X : B) : Prop :=
  (Iso.refl _ ≪⊗≫ whiskerRightIso (syllepsis Y (A' ⊗ X)).symm (assocInv Y A' X) ≪⊗≫
      whiskerLeftIso (braid Y (A' ⊗ X)) (zbTheta A' X Y) :
    assocInv Y A' X ≅ braid Y (A' ⊗ X) ≫ (braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y) ≫ braid X (Y ⊗ A')) =
    Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv Y A' X) (syllepsis (Y ⊗ A') X).symm ≪⊗≫
      whiskerRightIso (zbThetaSnk Y A' X) (braid X (Y ⊗ A')) ≪⊗≫ Iso.refl _

end Cattrace.ZigzagBraided
