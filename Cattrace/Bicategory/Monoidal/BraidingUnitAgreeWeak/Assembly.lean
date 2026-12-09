import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.UnitResidualClosing
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22UnitLettersVanish

/-!
# The assembly (D): `u_I ; υ_I = (b_{I,I} ◁ υ_I⁻¹) ; ζ_I` from the regions

DAG node `lem_braiding_unit_2cells_agree_weak` (G3), the direct route (a) from Stay's axioms (BU's PLAN.md §§3, 13; the human's direction of
2026-11-17 against the coherence route). The claim is the (W) equation of region A read back through `braidUnitZeta_agree_weak_of_W`;
(W) is, by the ledgers of C1/C2, the vanishing of the single sum of the four unit letters of the (2,2)-shuffle axiom at `(I,I,I,I)` at BL's
canonical trivialisations (`braidUnitAgreeW_iff_unitLetters`, `UnitResidualClosing`: the hexagon content `r̂ − tr_a ŝ` through `H_W_at_junctions`,
the braiding letters `b̂_{(L_I,U)}`, `b̂_{(U,R_I)}` and the stock's mismatch class `m` all `0`); that sum is `0` by BL's evaluation of the five
`I⁴` loops (`Shuffle22.unitLetters_sum_eq_zero`, BL's `Shuffle22UnitLettersVanish`). The trivialisation `β` of `b_{I,I}` is `braidUnitBetaIso` (`lem_braiding_unit` (2a)); any `β` would do — the
ledgers are reference choices and (W) does not mention `β`. Nothing else is in this module: the parent imports it and proves its theorem (statement unchanged) by
`braidUnitZeta_agree_weak_of_W braidUnitAgreeW_holds` (a second statement of the claim here would be a verbatim duplicate, rule 5).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- **(W) holds**: the sum of the four unit letters at `β := braidUnitBetaIso` vanishes (BL), so `braidUnitAgreeW B`. -/
theorem braidUnitAgreeW_holds : braidUnitAgreeW B :=
  braidUnitAgreeW_of_unitLetters braidUnitBetaIso (Shuffle22.unitLetters_sum_eq_zero braidUnitBetaIso)

end Cattrace.BraidedMonoidalBicategory
