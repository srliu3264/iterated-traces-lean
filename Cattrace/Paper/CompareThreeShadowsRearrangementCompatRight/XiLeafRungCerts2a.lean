import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafRungCastsB
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafRungCerts1
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafCasts1
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafCasts2
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafCasts3
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafChainCasts1
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafChainCasts2
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafChainCasts3
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafChainCasts4
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafChainCasts5
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafChainCasts6
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.G4ChainCasts

/-!
# The right xi leaf: the g4-dependent rung casts are casts, part a

`isCast_rcRxl_s7, s8, s10, s11` (the connectors `jumpUnderStrand`/transports of `jEy`, the `rebr` bridges to G2's chain words, G2's chain `isCast_rcRg4Cmp` (`G4ChainCasts`), Ξ_slot's second chain). By `kit_closure`. Part b: `XiLeafRungCerts2b`. G3, right residue worker, 2026-10-31.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The rung cast `rcRxl_s7` is a cast. -/
theorem isCast_rcRxl_s7 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRxl_s7 d M N P) := by
  unfold rcRxl_s7; kit_closure

/-- The rung cast `rcRxl_s8` is a cast. -/
theorem isCast_rcRxl_s8 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRxl_s8 d M N P) := by
  unfold rcRxl_s8; kit_closure

/-- The rung cast `rcRxl_s10` is a cast. -/
theorem isCast_rcRxl_s10 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRxl_s10 d M N P) := by
  unfold rcRxl_s10; kit_closure

/-- The rung cast `rcRxl_s11` is a cast. -/
theorem isCast_rcRxl_s11 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRxl_s11 d M N P) := by
  unfold rcRxl_s11; kit_closure

end Cattrace
