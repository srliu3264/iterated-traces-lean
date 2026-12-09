import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeA.PentStage
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.EvalIsCast
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.TransportCast

/-!
# The right xi leaf, cast certificates 3: the 8 cast steps of the pent-A stage `rcRbrApent` (`BridgeA/PentStage`)

`rcR_xi_leaf` (`…CompatRight/Leaves`) by the direct route (`lean/.sandbox/G3/residues/R/SCOPE_XI_R_DIRECT.md` §7): every step of the landed
`N_full` stages that is not a Σ pass (a swap of two generating events) is a cast under the quasistrict ruling; these are their
certificates, by `kit_closure` (`NecklaceCasts/Tactic`). The Σ steps are not casts and are not stated. G3, right residue worker, 2026-10-31.
The Σ steps of `rcRbrApent`: 1 (`C7/C1`), 2, 3, 4 (`C*_7` past `M, N, P`), 13 (`C7/E6`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- Step 5 of `rcRbrApent` (`C*_7` past `jEy`: transport) is a cast. -/
theorem isCast_rcRbrApentStep5 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRbrApentStep5 d M N P) := by
  unfold rcRbrApentStep5; kit_closure

/-- Step 6 of `rcRbrApent` (`C*_7` past `b'`) is a cast. -/
theorem isCast_rcRbrApentStep6 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRbrApentStep6 d M N P) := by
  unfold rcRbrApentStep6; kit_closure

/-- Step 7 of `rcRbrApent` (`C*_7` past `jEb`) is a cast. -/
theorem isCast_rcRbrApentStep7 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRbrApentStep7 d M N P) := by
  unfold rcRbrApentStep7; kit_closure

/-- Step 8 of `rcRbrApent` (`C*_7` past `b`) is a cast. -/
theorem isCast_rcRbrApentStep8 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRbrApentStep8 d M N P) := by
  unfold rcRbrApentStep8; kit_closure

/-- Step 9 of `rcRbrApent` (`C*_7` across `t1` (`sinkAcrossWg`)) is a cast. -/
theorem isCast_rcRbrApentStep9 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRbrApentStep9 d M N P) := by
  unfold rcRbrApentStep9; kit_closure

/-- Step 10 of `rcRbrApent` (`C*_7` past `t2`) is a cast. -/
theorem isCast_rcRbrApentStep10 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRbrApentStep10 d M N P) := by
  unfold rcRbrApentStep10; kit_closure

/-- Step 11 of `rcRbrApent` (`C*_7` past `t3`) is a cast. -/
theorem isCast_rcRbrApentStep11 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRbrApentStep11 d M N P) := by
  unfold rcRbrApentStep11; kit_closure

/-- Step 12 of `rcRbrApent` (`C*_7` past `t4`) is a cast. -/
theorem isCast_rcRbrApentStep12 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRbrApentStep12 d M N P) := by
  unfold rcRbrApentStep12; kit_closure

end Cattrace
