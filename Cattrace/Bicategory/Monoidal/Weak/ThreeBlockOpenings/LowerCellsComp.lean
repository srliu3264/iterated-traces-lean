import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCells

/-!
# The lower box-moving cells `w9`-`w12` are the generic cells `k9Gen`-`k12Gen` (the bridges for step S2 of `sort_bot`)

Step S2 of `lem_three_block_openings_sort_bot` decomposes the cells of `κ^{(b)}_1 = kappaLower dR dS M G` at the COMPOSITE box
`G = N ⊙ (T_P ⊙ Q)` — `k9 dR G`, `k10 dR dS G`, `k11 dR dS G`, `k12 dR dS G` — into the same cells at the FACTORS of the box. The
factors of `G` after `N` start at `P`, `(P ⊗ P') ⊗ P`, …, not at the 0-cell `S` of `dS`, so neither `k9`-`k12` nor their output-free
forms `w9`-`w12` of `ShadowThreeBlockOpeningCells` can be taken at them: the decomposition is stated for the generic cells
`k9Gen`, `k10Gen`, `k11Gen`, `k12Gen` of `Weak/ThreeBlockCells/BoxMoveGenericCells` (`k9Gen_comp`, …), and this module records
that the landed cells ARE those generic cells at the data (`rfl`: the same bodies), both for `k` and for `w`, and that `k9`-`k12` are
`w9`-`w12` (`k9_eq_w9`, …, the lower twins of `UpperCellsComp.k9Mirror_eq_w9Mirror`, `k10Mirror_eq_w10Mirror`) — the bridges the
sorting rewrites with, as `KappaGenericCells.k2_eq_k2Gen` does for the coevaluation moves; the decompositions at a composite box are
the generic `k9Gen_comp` … `k12Gen_comp` (`BoxMoveGenericCells(Comp)`), which the bridges make apply to `k9 dR G` etc. directly.

G4 hand SB (text protocol for G2), 2026-11-14.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `w9 dX N` is the generic cell `k9Gen N dX.dual`, by definition. -/
theorem w9_eq_k9Gen {X Y Z : B} (dX : ShadowDatum .lower X) (N : Y ⟶ Z) : w9 dX N = k9Gen N dX.dual := rfl

/-- `w10 dX dY N` is the generic cell `k10Gen dY.ev N dX.dual`, by definition. -/
theorem w10_eq_k10Gen {X Y Z : B} (dX : ShadowDatum .lower X) (dY : ShadowDatum .lower Y) (N : Y ⟶ Z) :
    w10 dX dY N = k10Gen dY.ev N dX.dual := rfl

/-- `w11 dX dY N` is the generic cell `k11Gen dY.dual Y N dX.dual`, by definition. -/
theorem w11_eq_k11Gen {X Y Z : B} (dX : ShadowDatum .lower X) (dY : ShadowDatum .lower Y) (N : Y ⟶ Z) :
    w11 dX dY N = k11Gen dY.dual Y N dX.dual := rfl

/-- `w12 dX dY N` is the generic cell `k12Gen dY.dual Y N dX.dual`, by definition. -/
theorem w12_eq_k12Gen {X Y Z : B} (dX : ShadowDatum .lower X) (dY : ShadowDatum .lower Y) (N : Y ⟶ Z) :
    w12 dX dY N = k12Gen dY.dual Y N dX.dual := rfl

/-- `k9 dR N` is `w9 dR N` (its output-free form), by definition (the lower twin of `UpperCellsComp.k9Mirror_eq_w9Mirror`). -/
theorem k9_eq_w9 {R S : B} (dR : ShadowDatum .lower R) (N : S ⟶ R) : k9 dR N = w9 dR N := rfl

/-- `k10 dR dS N` is `w10 dR dS N`, by definition (the lower twin of `UpperCellsComp.k10Mirror_eq_w10Mirror`). -/
theorem k10_eq_w10 {R S : B} (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (N : S ⟶ R) :
    k10 dR dS N = w10 dR dS N := rfl

/-- `k11 dR dS N` is `w11 dR dS N`, by definition. -/
theorem k11_eq_w11 {R S : B} (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (N : S ⟶ R) :
    k11 dR dS N = w11 dR dS N := rfl

/-- `k12 dR dS N` is `w12 dR dS N`, by definition. -/
theorem k12_eq_w12 {R S : B} (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (N : S ⟶ R) :
    k12 dR dS N = w12 dR dS N := rfl

/-- `k9 dR N` is the generic cell `k9Gen N dR.dual`, by definition. -/
theorem k9_eq_k9Gen {R S : B} (dR : ShadowDatum .lower R) (N : S ⟶ R) : k9 dR N = k9Gen N dR.dual := rfl

/-- `k10 dR dS N` is the generic cell `k10Gen dS.ev N dR.dual`, by definition. -/
theorem k10_eq_k10Gen {R S : B} (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (N : S ⟶ R) :
    k10 dR dS N = k10Gen dS.ev N dR.dual := rfl

/-- `k11 dR dS N` is the generic cell `k11Gen dS.dual S N dR.dual`, by definition. -/
theorem k11_eq_k11Gen {R S : B} (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (N : S ⟶ R) :
    k11 dR dS N = k11Gen dS.dual S N dR.dual := rfl

/-- `k12 dR dS N` is the generic cell `k12Gen dS.dual S N dR.dual`, by definition. -/
theorem k12_eq_k12Gen {R S : B} (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (N : S ⟶ R) :
    k12 dR dS N = k12Gen dS.dual S N dR.dual := rfl

end Cattrace.ShadowDatum
