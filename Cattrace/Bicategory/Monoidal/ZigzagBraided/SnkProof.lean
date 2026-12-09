import Cattrace.Bicategory.Monoidal.ZigzagBraided.SnkAssembly
import Cattrace.Bicategory.Monoidal.ZigzagBraided.SnkSink
import Cattrace.Bicategory.Monoidal.ZigzagBraided.SnkSource
import Cattrace.Bicategory.Monoidal.Weak.SyllepsisUnitRight
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk
import Cattrace.Bicategory.Monoidal.ZigzagBraided.SnkRegions

/-!
# The comparison of the two forms of ζ from its middle region alone

Two theorems, proved, no `sorry` (proved by SHEAF G4 hand UC, 2026-12-02), in the namespace `Cattrace.ZigzagBraided`, over a symmetric weak monoidal bicategory; raw
events `c`, `e` (arbitrary 1-cells; no triangle 2-cell enters). The middle region is a hypothesis of both.

**The letters.** (ζ-snk) is the proposition `ZigzagBraidedEqSnkGen c e` of `Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk`, for a source
`c : I ⟶ A' ⊗ X` and a sink `e : Y ⊗ A' ⟶ I`: `zigzagBraidedGen c e = zigzagBraidedSnkGen c e` — the cell ζ at three 0-cells built through the source
(`Cattrace.Bicategory.Monoidal.ZigzagBraided.Gen`) equals the cell built through the sink. `ZigzagBraidedEqSnk c e`
(`Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk`), for `c : I ⟶ A' ⊗ A` and `e : A ⊗ A' ⟶ I`, is the comparison at one 0-cell:
`zigzagBraided c e = zigzagBraidedSnk c e`, with `zigzagBraided` the cell ζ of `Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic` and
`zigzagBraidedSnk` its sink form; the declaration docstrings call both (ζ-snk). (ZC) is `ZbThetaEqSnk Y A' X`
(`Cattrace.Bicategory.Monoidal.ZigzagBraided.SnkRegions`), the middle region of the comparison on three 0-cells: `ν_{Y,A'⊗X}⁻¹` followed by
`zbTheta A' X Y` equals `ν_{Y⊗A',X}⁻¹` followed by `zbThetaSnk Y A' X`.

* `zigzagBraidedEqSnkGen_of_thetaEqSnk c e hC : ZigzagBraidedEqSnkGen c e`, for `hC : ZbThetaEqSnk Y A' X` — at three 0-cells: the assembly
  `zigzagBraidedEqSnkGen_of_regions` (`Cattrace.Bicategory.Monoidal.ZigzagBraided.SnkAssembly`) at the source pass
  `zbSrcGenEqSnk_of_unitRight Y c` (`Cattrace.Bicategory.Monoidal.ZigzagBraided.SnkSource`) with the unit fact `syllepsisUnitRight Y`
  (`Cattrace.Bicategory.Monoidal.Weak.SyllepsisUnitRight`), at the sink pass `sinkSlideUpEqSnk X e`
  (`Cattrace.Bicategory.Monoidal.ZigzagBraided.SnkSink`), and at `hC`.
* `zigzagBraidedEqSnk_of_thetaEqSnk c e hC : ZigzagBraidedEqSnk c e`, for `hC : ZbThetaEqSnk A A' A` — at one 0-cell: the first theorem through
  `zigzagBraidedEqSnk_of_gen` (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk`).

The hypothesis is discharged in `Cattrace.Bicategory.Monoidal.ZigzagBraided.SnkClosed`.

**The class.** Everything binds `SymmetricMonoidalBicategoryWeak B`, as the propositions do in their modules.

**Source.** No document states them; the propositions are those of their statement modules, unchanged.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.ZigzagBraided

open Cattrace Cattrace.MonoidalBicategory Cattrace.BraidedMonoidalBicategory Cattrace.SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A' X Y : B}

/-- **(ζ-snk) at three 0-cells from (ZC)**: the source pass, the unit fact and the sink pass are proved. -/
theorem zigzagBraidedEqSnkGen_of_thetaEqSnk (c : unitObj B ⟶ A' ⊗ X) (e : Y ⊗ A' ⟶ unitObj B)
    (hC : ZbThetaEqSnk Y A' X) : ZigzagBraidedEqSnkGen c e :=
  zigzagBraidedEqSnkGen_of_regions c e (zbSrcGenEqSnk_of_unitRight Y c (syllepsisUnitRight Y)) (sinkSlideUpEqSnk X e) hC

/-- **(ζ-snk) at one 0-cell from (ZC)**: the cell `zigzagBraided c e` is ζ in sink form. -/
theorem zigzagBraidedEqSnk_of_thetaEqSnk {A : B} (c : unitObj B ⟶ A' ⊗ A) (e : A ⊗ A' ⟶ unitObj B)
    (hC : ZbThetaEqSnk A A' A) : ZigzagBraidedEqSnk c e :=
  zigzagBraidedEqSnk_of_gen c e (zigzagBraidedEqSnkGen_of_thetaEqSnk c e hC)

end Cattrace.ZigzagBraided
