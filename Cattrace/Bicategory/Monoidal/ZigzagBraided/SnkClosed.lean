import Cattrace.Bicategory.Monoidal.ZigzagBraided.SnkProof
import Cattrace.Bicategory.Monoidal.ZigzagBraided.ZbLambdaEqProof
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk

/-!
# ζ built through the source equals ζ built through the sink: `zigzagBraidedEqSnkGen`, `zigzagBraidedEqSnk`

Two theorems, proved, no `sorry` and no hypothesis (proved by SHEAF G4 hand UD, 2026-12-02), in the namespace `Cattrace.ZigzagBraided`, over a symmetric weak monoidal
bicategory; raw events `c`, `e` (arbitrary 1-cells; no triangle 2-cell enters).

**The letter (ζ-snk).** (ζ-snk) is the proposition `ZigzagBraidedEqSnkGen c e` of `Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk`, for a
source `c : I ⟶ A' ⊗ X` and a sink `e : Y ⊗ A' ⟶ I`: `zigzagBraidedGen c e = zigzagBraidedSnkGen c e` — the cell ζ at three 0-cells built through the
source (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Gen`) equals the cell built through the sink. `ZigzagBraidedEqSnk c e`
(`Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk`), for `c : I ⟶ A' ⊗ A` and `e : A ⊗ A' ⟶ I`, is the comparison at one 0-cell:
`zigzagBraided c e = zigzagBraidedSnk c e`, with `zigzagBraided` the cell ζ of `Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic` and
`zigzagBraidedSnk` its sink form. The declaration docstrings below call both (ζ-snk).

* `zigzagBraidedEqSnkGen c e : ZigzagBraidedEqSnkGen c e`, for `c : I ⟶ A' ⊗ X`, `e : Y ⊗ A' ⟶ I` — at three 0-cells:
  `zigzagBraidedEqSnkGen_of_thetaEqSnk` (`Cattrace.Bicategory.Monoidal.ZigzagBraided.SnkProof`: the source pass, the unit fact, the sink
  pass and their assembly) at the middle region `zbThetaEqSnk Y A' X` (`Cattrace.Bicategory.Monoidal.ZigzagBraided.ZbLambdaEqProof`).
* `zigzagBraidedEqSnk c e : ZigzagBraidedEqSnk c e`, for `c : I ⟶ A' ⊗ A`, `e : A ⊗ A' ⟶ I` — at one 0-cell: `zigzagBraidedEqSnk_of_thetaEqSnk`
  (`Cattrace.Bicategory.Monoidal.ZigzagBraided.SnkProof`) at `zbThetaEqSnk A A' A`.

**The class.** Everything binds `SymmetricMonoidalBicategoryWeak B`, as the propositions do in their modules.

**Source.** No document states them; the propositions are those of `Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk`, unchanged.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.ZigzagBraided

open Cattrace Cattrace.MonoidalBicategory Cattrace.BraidedMonoidalBicategory Cattrace.SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A' X Y : B}

/-- **(ζ-snk) at three 0-cells**: `zigzagBraidedGen c e = zigzagBraidedSnkGen c e`. Raw events, no triangle 2-cell. -/
theorem zigzagBraidedEqSnkGen (c : unitObj B ⟶ A' ⊗ X) (e : Y ⊗ A' ⟶ unitObj B) : ZigzagBraidedEqSnkGen c e :=
  zigzagBraidedEqSnkGen_of_thetaEqSnk c e (zbThetaEqSnk Y A' X)

/-- **(ζ-snk)**: the cell `zigzagBraided c e` (syllepsis on the legs of the source) equals ζ in sink form (syllepsis on the legs of the sink). Raw
events, no triangle 2-cell. -/
theorem zigzagBraidedEqSnk {A : B} (c : unitObj B ⟶ A' ⊗ A) (e : A ⊗ A' ⟶ unitObj B) : ZigzagBraidedEqSnk c e :=
  zigzagBraidedEqSnk_of_thetaEqSnk c e (zbThetaEqSnk A A' A)

end Cattrace.ZigzagBraided
