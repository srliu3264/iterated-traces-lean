import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafRungCastsB
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafRungCerts1
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafRungCerts2a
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
# The right xi leaf: the g4-dependent rung casts are casts, part b

`isCast_rcRxl_s12, s13` (as part a), `isCast_rcRxl_s9` (the jump, then `rcRxl_s10`), `isCast_rcRxl_p13` (the slot/pent junction: the landed steps 14–23, `rcR_betaA`, `rcRxl_s13`, the B steps 12–14, `rcR_RBbraid`). By `kit_closure`. G3, right residue worker, 2026-10-31.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The rung cast `rcRxl_s12` is a cast. -/
theorem isCast_rcRxl_s12 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRxl_s12 d M N P) := by
  unfold rcRxl_s12; kit_closure

/-- The rung cast `rcRxl_s13` is a cast. -/
theorem isCast_rcRxl_s13 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRxl_s13 d M N P) := by
  unfold rcRxl_s13; kit_closure

/-- The derived rung cast `rcRxl_s9` is a cast. -/
theorem isCast_rcRxl_s9 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRxl_s9 d M N P) := by
  unfold rcRxl_s9; kit_closure

/-- The derived rung cast `rcRxl_p13` (the slot/pent junction) is a cast. -/
theorem isCast_rcRxl_p13 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRxl_p13 d M N P) := by
  unfold rcRxl_p13; kit_closure

end Cattrace
