import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.Assembly
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.UnitSquare
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.UnitCore
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.OverTensorNat
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.RhsNat
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.UnitCells
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorTensor
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Struct

/-!
# The sink square at `χ` from the combined unit leaf: `sinkChiSquare`

Two theorems, proved, no `sorry` (proved by SHEAF G4 hand UG, 2026-12-02), in the namespace `Cattrace.BraidedMonoidalBicategory` over a symmetric weak
monoidal bicategory. Throughout, `V`, `R`, `R'` are 0-cells and `e : V ⟶ I`, `f : R ⊗ R' ⟶ I` arbitrary 1-cells (two sinks; no triangle 2-cell is
assumed). Notation: `I` is the unit 0-cell, `U_X` the identity 1-cell of `X`, `a`, `a•` the associator and its adjoint inverse, `b` the braiding and
`b_{(f,g)} = braidNat f g` its pseudonaturality cell, `lunit`, `runit` the unitors, `u_X = braidUnitUIso X : b_{I,X} ⊙ runit X ≅ lunit X` the unit
cell of the braiding (`Cattrace.Bicategory.Monoidal.BraidingUnit`), `ν` the syllepsis, `⊙` composition in diagrammatic order.

**The letters.** (N-χ) is the proposition `SinkChiSquare e f` of the statement module
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi`), the sink square at `χ`: `sinkOverTensor e f` (the sink `e` carried over the block
`R ⊗ R'`) followed by `chiStep V R R'` equals `sinkChiRhs e f` (the sink carried over `R`, then `ν_{R,R'}⁻¹`, then `R ⊗ sink` carried back over `R'`),
where `chiStep V R R' : a_{V,R,R'} ⊙ b_{V,R⊗R'} ≅ (b_{V,R} ⊗ U_{R'}) ⊙ chiTail V R R'` is the cell `χ`. (N-L) is `SinkOverTensorNat e f`, (N-R) is
`SinkChiRhsNat e f`, (S1) is `SinkUnitSquare g`, (S3) is `SinkChiUnitCore R R'` and (U) is `SinkChiUnitSquare f` — the five propositions of
`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.UnitCells`, the sub-squares into which (N-χ) is cut; (S2) is the modification property
of `χ` in its variable `V` (`chiStep_isModif`, `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.Assembly`). The declaration docstrings
use these names.

* `sinkChiSquare_of_rhsNat e f hR hleaf : SinkChiSquare e f`, for `hR : SinkChiRhsNat e f` and `hleaf : BraidNatRunitTensorWeak R R'` — (N-χ) from
  (N-R) and the leaf: the assembly `sinkChiSquare_of_parts` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.Assembly`) at (N-L)
  `sinkOverTensorNat e f` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.OverTensorNat`), at `hR`, and at the unit-level square
  `sinkChiUnitSquare_of_unitCore f` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.UnitSquare`) of the unit core
  `sinkChiUnitCore_of_runitTensor R R' hleaf` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.UnitCore`).
* `sinkChiSquare e f hleaf : SinkChiSquare e f`, for `hleaf : BraidNatRunitTensorWeak R R'` — (N-χ), THE SINK SQUARE AT `χ`, from the combined unit
  leaf `BraidNatRunitTensorWeak R R'`, a proposition of `Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorTensor`: the first theorem at (N-R)
  `sinkChiRhsNat e f` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.RhsNat`).

**The class.** Both theorems bind `SymmetricMonoidalBicategoryWeak B`. The leaf at `(R, R')` is their one HYPOTHESIS; it is passed on to
`sinkChiUnitCore_of_runitTensor` and enters nowhere else.

**Source.** No document states them; the proposition (N-χ) is that of the statement module, unchanged.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]
variable {V R R' : B} (e : V ⟶ unitObj B) (f : R ⊗ R' ⟶ unitObj B)

/-- (N-χ) from (N-R) and the combined unit leaf at `(R, R')`. -/
theorem sinkChiSquare_of_rhsNat (hR : SinkChiRhsNat e f) (hleaf : BraidNatRunitTensorWeak R R') : SinkChiSquare e f :=
  sinkChiSquare_of_parts e f (sinkOverTensorNat e f) hR
    (sinkChiUnitSquare_of_unitCore f (sinkChiUnitCore_of_runitTensor R R' hleaf))

/-- **(N-χ), the sink square at `χ`, from the combined unit leaf at `(R, R')`**: the sink `e` carried over the block `R ⊗ R'` and
then `χ(V,R,R')` is the sink carried over `R`, `ν_{R,R'}⁻¹`, and `R ⊗ sink` carried back over `R'`. -/
theorem sinkChiSquare (hleaf : BraidNatRunitTensorWeak R R') : SinkChiSquare e f :=
  sinkChiSquare_of_rhsNat e f (sinkChiRhsNat e f) hleaf

end BraidedMonoidalBicategory

end Cattrace
