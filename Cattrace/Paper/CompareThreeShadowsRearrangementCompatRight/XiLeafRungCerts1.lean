import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafRungCastsA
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

/-!
# The right xi leaf: the rung casts that do not depend on g4 are casts

`isCast_rcRxl_s1, p4, p3, p2, p1` (Ξ_slot's / Ξ_pent's chains whiskered: `isCast_slotBraidCompatR1/R2`, `isCast_pentRBraidCompat` of `XiLeafChainCasts*`, the `_eq` casts), `isCast_rcRxl_s6`, `isCast_rcRxl_p12` (derived: the landed steps' certificates `XiLeafCasts*`). By `kit_closure`. G3, right residue worker, 2026-10-31.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The rung cast `rcRxl_s1` is a cast. -/
theorem isCast_rcRxl_s1 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRxl_s1 d M N P) := by
  unfold rcRxl_s1; kit_closure

/-- The rung cast `rcRxl_p4` is a cast. -/
theorem isCast_rcRxl_p4 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRxl_p4 d M N P) := by
  unfold rcRxl_p4; kit_closure

/-- The rung cast `rcRxl_p3` is a cast. -/
theorem isCast_rcRxl_p3 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRxl_p3 d M N P) := by
  unfold rcRxl_p3; kit_closure

/-- The rung cast `rcRxl_p2` is a cast. -/
theorem isCast_rcRxl_p2 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRxl_p2 d M N P) := by
  unfold rcRxl_p2; kit_closure

/-- The rung cast `rcRxl_p1` is a cast. -/
theorem isCast_rcRxl_p1 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRxl_p1 d M N P) := by
  unfold rcRxl_p1; kit_closure

/-- The derived rung cast `rcRxl_s6` is a cast. -/
theorem isCast_rcRxl_s6 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRxl_s6 d M N P) := by
  unfold rcRxl_s6; kit_closure

/-- The derived rung cast `rcRxl_p12` is a cast. -/
theorem isCast_rcRxl_p12 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRxl_p12 d M N P) := by
  unfold rcRxl_p12; kit_closure

end Cattrace
