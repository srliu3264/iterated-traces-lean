import Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic
import Cattrace.Bicategory.Monoidal.BraidingLeftUnitor
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The comparison ζ of the upper zigzag with the lower zigzag of the braided pair, at three 0-cells

Four 2-isomorphisms (definitions) and four theorems proved by `rfl`; no `sorry` (typed by SHEAF G4 hand UB, 2026-12-02). The
declarations stand in the namespace `Cattrace.ZigzagBraided`, beside the cells of `Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic`, which this
module imports and does not change.

## In words

`I` is the unit 0-cell, `U_W` the identity 1-cell, `b` the braiding, `a`, `a•` the associator and its adjoint inverse, `L`, `R` the unitors,
`L•`, `R•` their adjoint inverses. The cell ζ of the imported module, `Cattrace.ZigzagBraided.zigzagBraided c e`, is built for a pair `c : I ⟶ A' ⊗ A`,
`e : A ⊗ A' ⟶ I` at ONE 0-cell `A`: the strand that enters the zigzag and the strand that leaves it carry the same 0-cell. Its cells do
not use that; here they are stated with three 0-cells — `Y` (the incoming strand), `A'` (the dual strand), `X` (the outgoing strand):

* `zbSrcGen Y c`, for `c : I ⟶ Z` any 1-cell out of the unit — the strand `Y` passes the source:
  `R•_Y ⊙ (U_Y ⊗ c) ≅ L•_Y ⊙ ((c ⊗ U_Y) ⊙ b_{Z,Y})`. Two cells: `runitInv_iso_lunitInv_braidUnit Y : R•_Y ≅ L•_Y ⊙ b_{I,Y}`
  (`Cattrace.Bicategory.Monoidal.BraidingUnit`) and the inverse of the pseudonaturality square of `b` at `(c, U_Y)`.
* `zbSnkGen X e`, for `e : Z ⟶ I` any 1-cell into the unit — the strand `X` passes the sink:
  `b_{X,Z} ⊙ ((e ⊗ U_X) ⊙ L_X) ≅ (U_X ⊗ e) ⊙ R_X`. Two cells: the inverse of the pseudonaturality square of `b` at `(U_X, e)` and
  `braidUnitZetaIso X : b_{X,I} ⊙ L_X ≅ R_X` (`Cattrace.Bicategory.Monoidal.BraidingLeftUnitor`).
* `zbMidGen X e`, for `e : Y ⊗ A' ⟶ I` — the sink half:
  `b_{A'⊗X,Y} ⊙ (a•_{Y,A',X} ⊙ (e ⊗ U_X) ⊙ L_X) ≅ (b_{A',X} ⊗ U_Y) ⊙ (a_{X,A',Y} ⊙ (U_X ⊗ (b_{A',Y} ⊙ e)) ⊙ R_X)`. Three cells: `zbTheta A' X Y` of the
  imported module (stated there for three 0-cells), `zbSnkGen X e`, the tensorator `tensorLeftComp X (braid A' Y) e`.
* `zigzagBraidedGen c e`, for `c : I ⟶ A' ⊗ X`, `e : Y ⊗ A' ⟶ I` — ζ at three 0-cells, a 2-isomorphism between 1-cells `Y ⟶ X`:
  `R•_Y ⊙ (U_Y ⊗ c) ⊙ a•_{Y,A',X} ⊙ (e ⊗ U_X) ⊙ L_X ≅ L•_Y ⊙ ((c ⊙ b_{A',X}) ⊗ U_Y) ⊙ a_{X,A',Y} ⊙ (U_X ⊗ (b_{A',Y} ⊙ e)) ⊙ R_X`. Three cells:
  `zbSrcGen Y c`, `zbMidGen X e`, the tensorator `tensorRightComp c (braid A' X) Y`.

At `X = Y = A` they are the cells of the imported module, by `rfl`: `zbSrc_eq_gen` (`zbSrc c = zbSrcGen A c`), `zbSnk_eq_gen`
(`zbSnk e = zbSnkGen A e`), `zbMid_eq_gen` (`zbMid e = zbMidGen A e`), `zigzagBraided_eq_gen`
(`zigzagBraided c e = zigzagBraidedGen c e`).

## The class

Everything is typed over `SymmetricMonoidalBicategoryWeak`, the class of the imported module; the four theorems are definitional
equalities and use no axiom.

## Where it stands

The general cells are for a zigzag whose incoming strand and outgoing strand carry different 0-cells.
`Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk` builds the same comparison through the sink and states that the two
agree.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ZigzagBraided

open Cattrace Cattrace.MonoidalBicategory Cattrace.BraidedMonoidalBicategory Cattrace.SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The source half at a general strand: the strand `Y` passes a source `c : I ⟶ Z`:
`R•_Y ⊙ (U_Y ⊗ c) ≅ L•_Y ⊙ ((c ⊗ U_Y) ⊙ b_{Z,Y})` (`R• ≅ L• ⊙ b_{I,Y}`, the pseudonaturality of `b` at `(c, U_Y)`). -/
def zbSrcGen {Z : B} (Y : B) (c : unitObj B ⟶ Z) :
    runitInv Y ≫ (𝟙 Y ⊗ₘ c) ≅ lunitInv Y ≫ ((c ⊗ₘ 𝟙 Y) ≫ braid Z Y) :=
  whiskerRightIso (runitInv_iso_lunitInv_braidUnit Y) (𝟙 Y ⊗ₘ c) ≪≫
    α_ (lunitInv Y) (braid (unitObj B) Y) (𝟙 Y ⊗ₘ c) ≪≫ whiskerLeftIso (lunitInv Y) (braidNat c (𝟙 Y)).symm

/-- The strand `X` passes a sink `e : Z ⟶ I`: `b_{X,Z} ⊙ ((e ⊗ U_X) ⊙ L_X) ≅ (U_X ⊗ e) ⊙ R_X` (the pseudonaturality of `b` at
`(U_X, e)`, `b_{X,I} ⊙ L ≅ R`). -/
def zbSnkGen {Z : B} (X : B) (e : Z ⟶ unitObj B) :
    braid X Z ≫ ((e ⊗ₘ 𝟙 X) ≫ lunit X) ≅ (𝟙 X ⊗ₘ e) ≫ runit X :=
  (α_ (braid X Z) (e ⊗ₘ 𝟙 X) (lunit X)).symm ≪≫ whiskerRightIso (braidNat (𝟙 X) e).symm (lunit X) ≪≫
    α_ (𝟙 X ⊗ₘ e) (braid X (unitObj B)) (lunit X) ≪≫ whiskerLeftIso (𝟙 X ⊗ₘ e) (braidUnitZetaIso X)

variable {A' Y : B}

/-- The sink half at three 0-cells: `b_{A'⊗X,Y} ⊙ (a•_{Y,A',X} ⊙ (e ⊗ U_X) ⊙ L_X) ≅ (b_{A',X} ⊗ U_Y) ⊙ (a_{X,A',Y} ⊙ (U_X ⊗ (b_{A',Y} ⊙ e)) ⊙ R_X)` —
`Θ_{A',X,Y}` (`zbTheta`), the strand `X` past the sink, the tensorator at `(b_{A',Y}, e)`. -/
def zbMidGen (X : B) (e : Y ⊗ A' ⟶ unitObj B) :
    braid (A' ⊗ X) Y ≫ (assocInv Y A' X ≫ (e ⊗ₘ 𝟙 X) ≫ lunit X) ≅
      (braid A' X ⊗ₘ 𝟙 Y) ≫ (assoc X A' Y ≫ (𝟙 X ⊗ₘ (braid A' Y ≫ e)) ≫ runit X) :=
  Iso.refl (braid (A' ⊗ X) Y ≫ (assocInv Y A' X ≫ (e ⊗ₘ 𝟙 X) ≫ lunit X)) ≪⊗≫
    whiskerRightIso (zbTheta A' X Y) ((e ⊗ₘ 𝟙 X) ≫ lunit X) ≪⊗≫
    whiskerLeftIso ((braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y)) (zbSnkGen X e) ≪⊗≫
    whiskerLeftIso ((braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y) (whiskerRightIso (tensorLeftComp X (braid A' Y) e) (runit X)) ≪⊗≫
    Iso.refl ((braid A' X ⊗ₘ 𝟙 Y) ≫ (assoc X A' Y ≫ (𝟙 X ⊗ₘ (braid A' Y ≫ e)) ≫ runit X))

/-- **ζ at three 0-cells**: for `c : I ⟶ A' ⊗ X` and `e : Y ⊗ A' ⟶ I` the upper zigzag `Y ⟶ X` is the lower zigzag of the braided
pair: the source half, the sink half, the tensorator at `(c, b_{A',X})`. -/
def zigzagBraidedGen {X : B} (c : unitObj B ⟶ A' ⊗ X) (e : Y ⊗ A' ⟶ unitObj B) :
    runitInv Y ≫ (𝟙 Y ⊗ₘ c) ≫ assocInv Y A' X ≫ (e ⊗ₘ 𝟙 X) ≫ lunit X ≅
      lunitInv Y ≫ ((c ≫ braid A' X) ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ (braid A' Y ≫ e)) ≫ runit X :=
  Iso.refl (runitInv Y ≫ (𝟙 Y ⊗ₘ c) ≫ assocInv Y A' X ≫ (e ⊗ₘ 𝟙 X) ≫ lunit X) ≪⊗≫
    whiskerRightIso (zbSrcGen Y c) (assocInv Y A' X ≫ (e ⊗ₘ 𝟙 X) ≫ lunit X) ≪⊗≫
    whiskerLeftIso (lunitInv Y ≫ (c ⊗ₘ 𝟙 Y)) (zbMidGen X e) ≪⊗≫
    whiskerLeftIso (lunitInv Y)
      (whiskerRightIso (tensorRightComp c (braid A' X) Y) (assoc X A' Y ≫ (𝟙 X ⊗ₘ (braid A' Y ≫ e)) ≫ runit X)) ≪⊗≫
    Iso.refl (lunitInv Y ≫ ((c ≫ braid A' X) ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ (braid A' Y ≫ e)) ≫ runit X)

/-! ### At one 0-cell these are the cells of the imported module -/

variable {A : B}

/-- The source half `zbSrc` is the general one at the strand `A`. -/
theorem zbSrc_eq_gen (c : unitObj B ⟶ A' ⊗ A) : zbSrc c = zbSrcGen A c := rfl

/-- The sink slide `zbSnk` is the general one at the strand `A`. -/
theorem zbSnk_eq_gen (e : A ⊗ A' ⟶ unitObj B) : zbSnk e = zbSnkGen A e := rfl

/-- The sink half `zbMid` is the general one at `X = Y = A`. -/
theorem zbMid_eq_gen (e : A ⊗ A' ⟶ unitObj B) : zbMid e = zbMidGen A e := rfl

/-- The cell ζ, `zigzagBraided`, is the general one at `X = Y = A`. -/
theorem zigzagBraided_eq_gen (c : unitObj B ⟶ A' ⊗ A) (e : A ⊗ A' ⟶ unitObj B) :
    zigzagBraided c e = zigzagBraidedGen c e := rfl

end Cattrace.ZigzagBraided
