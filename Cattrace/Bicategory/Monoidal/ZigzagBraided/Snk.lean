import Cattrace.Bicategory.Monoidal.ZigzagBraided.Gen
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic

/-!
# (ζ-snk): the comparison ζ built through the sink — the cell and the statement that it is ζ

Six 2-isomorphisms (definitions), two propositions and one formal theorem; no `sorry` (typed by SHEAF G4 hand UB, 2026-12-02). The
two propositions are stated here without proof; they are proved in
`Cattrace.Bicategory.Monoidal.ZigzagBraided.SnkClosed` (`zigzagBraidedEqSnkGen`, `zigzagBraidedEqSnk`). The declarations
stand in the namespace `Cattrace.ZigzagBraided`.

## In words

`I` is the unit 0-cell, `U_W` the identity 1-cell, `b` the braiding, `a`, `a•` the associator and its adjoint inverse, `L`, `R` the unitors,
`L•`, `R•` their adjoint inverses, `ν_{X,Y} : b_{X,Y} ⊙ b_{Y,X} ≅ 𝟙` the syllepsis. The cell ζ — `Cattrace.ZigzagBraided.zigzagBraided c e`
(`Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic`), at three 0-cells `Cattrace.ZigzagBraided.zigzagBraidedGen c e`
(`Cattrace.Bicategory.Monoidal.ZigzagBraided.Gen`) — compares the upper zigzag of a pair `(c, e)` with the lower zigzag of
the braided pair `(c ⊙ b, b ⊙ e)` by letting the through strand pass the SOURCE first. Here the same two 1-cells are compared by the
path that lets the outgoing strand pass the SINK first; its one syllepsis cell is `ν_{Y,A'}⁻¹`, on the two legs of the sink. For
`c : I ⟶ A' ⊗ X`, `e : Y ⊗ A' ⟶ I`:

* `zbSyllepsisLeft X Y Z : (U_X ⊗ b_{Y,Z}) ⊙ (U_X ⊗ b_{Z,Y}) ≅ U_{X⊗(Y⊗Z)}` — the tensorator, `U_X ⊗ ν_{Y,Z}`, the unit constraint of `⊗`;
* `zbHexRSnk Y X Z : a•_{Y,X,Z} ⊙ (b_{Y,X} ⊗ U_Z) ⊙ a_{X,Y,Z} ⊙ (U_X ⊗ b_{Y,Z}) ≅ b_{Y,X⊗Z} ⊙ a_{X,Z,Y}` — the inverse of the counit of
  `a_{X,Z,Y}` (`assocCounit X Z Y`) and the inverse of `hexRVar₁ Y X Z`;
* `zbThetaSnk Y A' X : a•_{Y,A',X} ⊙ b_{Y⊗A',X} ≅ b_{Y,A'⊗X} ⊙ (b_{A',X} ⊗ U_Y) ⊙ a_{X,A',Y} ⊙ (U_X ⊗ b_{A',Y})` — four cells: `hexSVarLast Y A' X`
  (the hexagon `S` solved along its last associator), the inverse of `zbSyllepsisLeft X Y A'`, `zbHexRSnk Y X A'`, the
  pseudonaturality square of `b` at `(U_Y, b_{A',X})`;
* `zbSrcSnk Y c : R•_Y ⊙ ((U_Y ⊗ c) ⊙ b_{Y,Z}) ≅ L•_Y ⊙ (c ⊗ U_Y)`, for `c : I ⟶ Z` — the pseudonaturality square of `b` at `(U_Y, c)` and
  `braidUnitInvZeta Y : R•_Y ⊙ b_{Y,I} ≅ L•_Y`;
* `zigzagBraidedSnkGen c e`, of the type of `zigzagBraidedGen c e`:
  `R•_Y ⊙ (U_Y ⊗ c) ⊙ a•_{Y,A',X} ⊙ (e ⊗ U_X) ⊙ L_X ≅ L•_Y ⊙ ((c ⊙ b_{A',X}) ⊗ U_Y) ⊙ a_{X,A',Y} ⊙ (U_X ⊗ (b_{A',Y} ⊙ e)) ⊙ R_X` — five cells:
  `sinkSlideUp e X` (the strand `X` passes the sink), `zbThetaSnk Y A' X`, `zbSrcSnk Y c`, the tensorators
  `tensorRightComp c (braid A' X) Y` and `tensorLeftComp X (braid A' Y) e`;
* `zigzagBraidedSnk c e`, for `c : I ⟶ A' ⊗ A`, `e : A ⊗ A' ⟶ I`: the same cell at `X = Y = A`, with the type of `zigzagBraided c e`.

**(ζ-snk)** is the proposition `ZigzagBraidedEqSnkGen c e : zigzagBraidedGen c e = zigzagBraidedSnkGen c e` — ζ built through the
source is ζ built through the sink — and `ZigzagBraidedEqSnk c e : zigzagBraided c e = zigzagBraidedSnk c e` at one 0-cell.
`zigzagBraidedEqSnk_of_gen`: the second is the instance `X = Y = A` of the first (by definition).

## The class and the landed cells

Everything is typed over `SymmetricMonoidalBicategoryWeak`; the one theorem uses no axiom. Landed cells: `sinkSlideUp`,
`braidUnitInvZeta` (`Cattrace.Bicategory.Monoidal.NecklaceMoves`); `hexSVarLast`, `hexRVar₁`
(`Cattrace.Bicategory.Monoidal.Weak.Braided`); `syllepsis` (`Cattrace.Bicategory.Monoidal.Weak.Sylleptic`); `assocCounit`
(`Cattrace.Bicategory.Monoidal.Struct`).

## Where it stands

The middle cells of the sink form (`sinkSlideUp`, `zbThetaSnk`, the tensorator) are the second slide step of the tail cell of the
bridge of the weak big square (a later module).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ZigzagBraided

open Cattrace Cattrace.MonoidalBicategory Cattrace.BraidedMonoidalBicategory Cattrace.SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The syllepsis under `U_X ⊗ −`: `(U_X ⊗ b_{Y,Z}) ⊙ (U_X ⊗ b_{Z,Y}) ≅ U_{X⊗(Y⊗Z)}` (the tensorator, `1 ⊗ ν_{Y,Z}`, the unit constraint);
the mirror of `zbSyllepsisRight`. -/
def zbSyllepsisLeft (X Y Z : B) :
    (𝟙 X ⊗ₘ braid Y Z) ≫ (𝟙 X ⊗ₘ braid Z Y) ≅ 𝟙 (X ⊗ (Y ⊗ Z)) :=
  tensorLeftComp X (braid Y Z) (braid Z Y) ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) (syllepsis Y Z)) ≪≫ (tensorFun B).mapId (X, Y ⊗ Z)

/-- The hexagon `R` merged before the associator: `a•_{Y,X,Z} ⊙ (b_{Y,X} ⊗ U_Z) ⊙ a_{X,Y,Z} ⊙ (U_X ⊗ b_{Y,Z}) ≅ b_{Y,X⊗Z} ⊙ a_{X,Z,Y}`
(`hexRVar₁` inverted, the counit of `a_{X,Z,Y}`); the mirror of `zbHexR`. -/
def zbHexRSnk (Y X Z : B) :
    assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≅ braid Y (X ⊗ Z) ≫ assoc X Z Y :=
  (ρ_ (assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z))).symm ≪≫
    whiskerLeftIso (assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z)) (assocCounit X Z Y).symm ≪⊗≫
    whiskerRightIso (hexRVar₁ Y X Z).symm (assoc X Z Y)

/-- `Θ^{snk}_{Y,A',X}`: a pair `Y ⊗ A'` braided past `X` as one block, against `Y` braided past the block `A' ⊗ X`, the swap of
`A'` and `X`, and `A'` braided back past `Y`: `a•_{Y,A',X} ⊙ b_{Y⊗A',X} ≅ b_{Y,A'⊗X} ⊙ (b_{A',X} ⊗ U_Y) ⊙ a_{X,A',Y} ⊙ (U_X ⊗ b_{A',Y})`
(the two hexagons, the syllepsis `ν_{Y,A'}` once, the pseudonaturality of `b` at `b_{A',X}`); the mirror of `zbTheta`. -/
def zbThetaSnk (Y A' X : B) :
    assocInv Y A' X ≫ braid (Y ⊗ A') X ≅
      braid Y (A' ⊗ X) ≫ (braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y) :=
  hexSVarLast Y A' X ≪⊗≫
    whiskerLeftIso ((𝟙 Y ⊗ₘ braid A' X) ≫ assocInv Y X A' ≫ (braid Y X ⊗ₘ 𝟙 A') ≫ assoc X Y A')
      (zbSyllepsisLeft X Y A').symm ≪⊗≫
    whiskerLeftIso (𝟙 Y ⊗ₘ braid A' X) (whiskerRightIso (zbHexRSnk Y X A') (𝟙 X ⊗ₘ braid A' Y)) ≪⊗≫
    whiskerRightIso (braidNat (𝟙 Y) (braid A' X)) (assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y)) ≪⊗≫
    Iso.refl (braid Y (A' ⊗ X) ≫ (braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y))

/-- The strand `Y` passes a source `c : I ⟶ Z` on the other side: `R•_Y ⊙ ((U_Y ⊗ c) ⊙ b_{Y,Z}) ≅ L•_Y ⊙ (c ⊗ U_Y)` (the pseudonaturality
of `b` at `(U_Y, c)`, `R•_Y ⊙ b_{Y,I} ≅ L•_Y`). -/
def zbSrcSnk {Z : B} (Y : B) (c : unitObj B ⟶ Z) :
    runitInv Y ≫ ((𝟙 Y ⊗ₘ c) ≫ braid Y Z) ≅ lunitInv Y ≫ (c ⊗ₘ 𝟙 Y) :=
  whiskerLeftIso (runitInv Y) (braidNat (𝟙 Y) c) ≪≫ (α_ (runitInv Y) (braid Y (unitObj B)) (c ⊗ₘ 𝟙 Y)).symm ≪≫
    whiskerRightIso (braidUnitInvZeta Y) (c ⊗ₘ 𝟙 Y)

variable {A' X Y : B}

/-- **ζ in sink form, at three 0-cells**: the same two 1-cells as `zigzagBraidedGen c e`, compared by the path that passes the sink
first and creates the double crossing on the legs of the sink (`ν_{Y,A'}⁻¹`). -/
def zigzagBraidedSnkGen (c : unitObj B ⟶ A' ⊗ X) (e : Y ⊗ A' ⟶ unitObj B) :
    runitInv Y ≫ (𝟙 Y ⊗ₘ c) ≫ assocInv Y A' X ≫ (e ⊗ₘ 𝟙 X) ≫ lunit X ≅
      lunitInv Y ≫ ((c ≫ braid A' X) ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ (braid A' Y ≫ e)) ≫ runit X :=
  Iso.refl (runitInv Y ≫ (𝟙 Y ⊗ₘ c) ≫ assocInv Y A' X ≫ (e ⊗ₘ 𝟙 X) ≫ lunit X) ≪⊗≫
    whiskerLeftIso (runitInv Y ≫ (𝟙 Y ⊗ₘ c) ≫ assocInv Y A' X) (sinkSlideUp e X) ≪⊗≫
    whiskerLeftIso (runitInv Y ≫ (𝟙 Y ⊗ₘ c)) (whiskerRightIso (zbThetaSnk Y A' X) ((𝟙 X ⊗ₘ e) ≫ runit X)) ≪⊗≫
    whiskerRightIso (zbSrcSnk Y c)
      ((braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y) ≫ (𝟙 X ⊗ₘ e) ≫ runit X) ≪⊗≫
    whiskerLeftIso (lunitInv Y)
      (whiskerRightIso (tensorRightComp c (braid A' X) Y)
        (assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y) ≫ (𝟙 X ⊗ₘ e) ≫ runit X)) ≪⊗≫
    whiskerLeftIso (lunitInv Y ≫ ((c ≫ braid A' X) ⊗ₘ 𝟙 Y) ≫ assoc X A' Y)
      (whiskerRightIso (tensorLeftComp X (braid A' Y) e) (runit X)) ≪⊗≫
    Iso.refl (lunitInv Y ≫ ((c ≫ braid A' X) ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ (braid A' Y ≫ e)) ≫ runit X)

/-- **(ζ-snk) at three 0-cells** (a proposition; no proof here): ζ built through the source equals ζ built through
the sink. -/
def ZigzagBraidedEqSnkGen (c : unitObj B ⟶ A' ⊗ X) (e : Y ⊗ A' ⟶ unitObj B) : Prop :=
  zigzagBraidedGen c e = zigzagBraidedSnkGen c e

variable {A : B}

/-- **ζ in sink form** at one 0-cell: the type of `zigzagBraided c e`. -/
def zigzagBraidedSnk (c : unitObj B ⟶ A' ⊗ A) (e : A ⊗ A' ⟶ unitObj B) :
    MonoidalBicategory.triangleOneCellDual (A := A') (A' := A) c e ≅
      MonoidalBicategory.triangleOneCell (c ≫ braid A' A) (braid A' A ≫ e) :=
  zigzagBraidedSnkGen c e

/-- **(ζ-snk)** (a proposition; no proof here): the cell ζ, `zigzagBraided c e`, whose syllepsis `ν_{A',A}⁻¹` sits on the legs of the
source, equals ζ in sink form, whose syllepsis `ν_{A,A'}⁻¹` sits on the legs of the sink. -/
def ZigzagBraidedEqSnk (c : unitObj B ⟶ A' ⊗ A) (e : A ⊗ A' ⟶ unitObj B) : Prop :=
  zigzagBraided c e = zigzagBraidedSnk c e

/-- (ζ-snk) at one 0-cell is the instance `X = Y = A` of the statement at three 0-cells (`zigzagBraided_eq_gen`, `rfl`). -/
theorem zigzagBraidedEqSnk_of_gen (c : unitObj B ⟶ A' ⊗ A) (e : A ⊗ A' ⟶ unitObj B)
    (h : ZigzagBraidedEqSnkGen c e) : ZigzagBraidedEqSnk c e :=
  h

end Cattrace.ZigzagBraided
