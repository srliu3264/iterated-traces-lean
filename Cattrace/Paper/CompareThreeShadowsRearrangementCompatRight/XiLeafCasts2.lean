import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeB.SlotStage
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeB.PentStage
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.EvalIsCast
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.TransportCast

/-!
# The right xi leaf, cast certificates 2: the 7 cast steps of the slot-B stage `rcRbrBslot` and the 3 of the pent-B stage `rcRbrBpent`

`rcR_xi_leaf` (`…CompatRight/Leaves`) by the direct route (`lean/.sandbox/G3/residues/R/SCOPE_XI_R_DIRECT.md` §7): every step of the landed
`N_full` stages that is not a Σ pass (a swap of two generating events) is a cast under the quasistrict ruling; these are their
certificates, by `kit_closure` (`NecklaceCasts/Tactic`). The Σ steps are not casts and are not stated. G3, right residue worker, 2026-10-31.
The Σ steps: `rcRbrBslot` 1, 6, 7, 8, 9, 10, 11; `rcRbrBpent` 1, 2, 3, 4, 8.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- Step 2 of `rcRbrBslot` (`E*_y` past `b`: transport) is a cast. -/
theorem isCast_rcRbrBslotStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRbrBslotStep2 d M N P) := by
  unfold rcRbrBslotStep2; kit_closure

/-- Step 3 of `rcRbrBslot` (`E*_y` past `c₁`: transport) is a cast. -/
theorem isCast_rcRbrBslotStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRbrBslotStep3 d M N P) := by
  unfold rcRbrBslotStep3; kit_closure

/-- Step 4 of `rcRbrBslot` (`E*_y` past `G2b`: transport) is a cast. -/
theorem isCast_rcRbrBslotStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRbrBslotStep4 d M N P) := by
  unfold rcRbrBslotStep4; kit_closure

/-- Step 5 of `rcRbrBslot` (`E*_y` past `G2a`: transport) is a cast. -/
theorem isCast_rcRbrBslotStep5 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRbrBslotStep5 d M N P) := by
  unfold rcRbrBslotStep5; kit_closure

/-- Step 12 of `rcRbrBslot` (`E_6` past `b'`) is a cast. -/
theorem isCast_rcRbrBslotStep12 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRbrBslotStep12 d M N P) := by
  unfold rcRbrBslotStep12; kit_closure

/-- Step 13 of `rcRbrBslot` (`E_6` past `c₂`) is a cast. -/
theorem isCast_rcRbrBslotStep13 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRbrBslotStep13 d M N P) := by
  unfold rcRbrBslotStep13; kit_closure

/-- Step 14 of `rcRbrBslot` (`E_6` past `G1`) is a cast. -/
theorem isCast_rcRbrBslotStep14 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRbrBslotStep14 d M N P) := by
  unfold rcRbrBslotStep14; kit_closure

/-- Step 5 of `rcRbrBpent` (`C*_7` past `G2a` (`sinkAcrossCrossAbove`)) is a cast. -/
theorem isCast_rcRbrBpentStep5 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRbrBpentStep5 d M N P) := by
  unfold rcRbrBpentStep5; kit_closure

/-- Step 6 of `rcRbrBpent` (`C*_7` past `G2b` (`sinkAcrossCrossBottom`)) is a cast. -/
theorem isCast_rcRbrBpentStep6 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRbrBpentStep6 d M N P) := by
  unfold rcRbrBpentStep6; kit_closure

/-- Step 7 of `rcRbrBpent` (`C*_7` past `G1`: transport) is a cast. -/
theorem isCast_rcRbrBpentStep7 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRbrBpentStep7 d M N P) := by
  unfold rcRbrBpentStep7; kit_closure

end Cattrace
