import Cattrace.Bicategory.Monoidal.SlotUnitForms.SlotBoxLowerNest
import Cattrace.Bicategory.Monoidal.SlotUnitForms.PentNatSletter

/-! # The source block law (SH): the names its letter laws are stated with

The generic source block law `sh_core` (`SlotUnitForms.SrcBlockLaw`) is stated on the library's `slotBoxLower'`, `nestAssoc`
(`SlotBoxLowerNest`), `srcRegroup`, `srcBottomPast`, and its three letter laws `sh_L`, `sh_S`, `sh_A` (`SrcBlockLaw.L/S/A`) on the
interface cell `st_pent` (`PentNatSletter`), the pentagonator with every letter inverted. This module holds the one name of
their frozen statements that the library does not have: `sh_pent`, an abbreviation of `st_pent`. Nothing is defined here that
the library already states. G4 hand-stage worker, 2026-10-26. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- The interface cell of (SH) under the name its letter laws are stated with: `st_pent X Y Z W` (`PentNatSletter`), the
pentagonator with every letter inverted, `a•_{X,Y⊗Z,W} ⊙ (a•_{X,Y,Z} ⊗ U_W) ≅ (U_X ⊗ a_{Y,Z,W}) ⊙ a•_{X,Y,Z⊗W} ⊙ a•_{X⊗Y,Z,W}`. -/
abbrev sh_pent (X Y Z W : B) := st_pent X Y Z W

end MonoidalBicategory

end Cattrace
