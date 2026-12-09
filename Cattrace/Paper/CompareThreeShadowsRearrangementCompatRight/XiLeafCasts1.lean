import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeA.SlotStage
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.EvalIsCast
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.TransportCast

/-!
# The right xi leaf, cast certificates 1: the 16 cast steps of the slot-A `N_full` stage `rcRbrAslot` (`BridgeA/SlotStage`)

`rcR_xi_leaf` (`…CompatRight/Leaves`) by the direct route (`lean/.sandbox/G3/residues/R/SCOPE_XI_R_DIRECT.md` §7): every step of the landed
`N_full` stages that is not a Σ pass (a swap of two generating events) is a cast under the quasistrict ruling; these are their
certificates, by `kit_closure` (`NecklaceCasts/Tactic`). The Σ steps are not casts and are not stated. G3, right residue worker, 2026-10-31.
The Σ steps of `rcRbrAslot` are 1 (`E6s/Ey`), 7, 8, 9 (`P, N, M` past `E*_y`), 11, 12, 13 (`Eb/Ey`, `C1/Ey`, `C1/Eb`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- Step 2 of `rcRbrAslot` (`E*_y` past `b`: transport) is a cast. -/
theorem isCast_rcRbrAslotStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRbrAslotStep2 d M N P) := by
  unfold rcRbrAslotStep2; kit_closure

/-- Step 3 of `rcRbrAslot` (the unmerge of `s8a`) is a cast. -/
theorem isCast_rcRbrAslotStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRbrAslotStep3 d M N P) := by
  unfold rcRbrAslotStep3; kit_closure

/-- Step 4 of `rcRbrAslot` (`srcAcrossCrossTop` at `s8ab`) is a cast. -/
theorem isCast_rcRbrAslotStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRbrAslotStep4 d M N P) := by
  unfold rcRbrAslotStep4; kit_closure

/-- Step 5 of `rcRbrAslot` (`E*_y` past `s8aa`: transport) is a cast. -/
theorem isCast_rcRbrAslotStep5 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRbrAslotStep5 d M N P) := by
  unfold rcRbrAslotStep5; kit_closure

/-- Step 6 of `rcRbrAslot` (`E*_y` past `beta1`: transport) is a cast. -/
theorem isCast_rcRbrAslotStep6 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRbrAslotStep6 d M N P) := by
  unfold rcRbrAslotStep6; kit_closure

/-- Step 10 of `rcRbrAslot` (the jump of `E*_y` under `ccA*`) is a cast. -/
theorem isCast_rcRbrAslotStep10 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRbrAslotStep10 d M N P) := by
  unfold rcRbrAslotStep10; kit_closure

/-- Step 14 of `rcRbrAslot` (`M` past `jEy`) is a cast. -/
theorem isCast_rcRbrAslotStep14 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRbrAslotStep14 d M N P) := by
  unfold rcRbrAslotStep14; kit_closure

/-- Step 15 of `rcRbrAslot` (`N` past `jEy`) is a cast. -/
theorem isCast_rcRbrAslotStep15 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRbrAslotStep15 d M N P) := by
  unfold rcRbrAslotStep15; kit_closure

/-- Step 16 of `rcRbrAslot` (`P` past `jEy`) is a cast. -/
theorem isCast_rcRbrAslotStep16 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRbrAslotStep16 d M N P) := by
  unfold rcRbrAslotStep16; kit_closure

/-- Step 17 of `rcRbrAslot` (`E_6` past `b'`) is a cast. -/
theorem isCast_rcRbrAslotStep17 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRbrAslotStep17 d M N P) := by
  unfold rcRbrAslotStep17; kit_closure

/-- Step 18 of `rcRbrAslot` (`E_6` past `s8b`) is a cast. -/
theorem isCast_rcRbrAslotStep18 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRbrAslotStep18 d M N P) := by
  unfold rcRbrAslotStep18; kit_closure

/-- Step 19 of `rcRbrAslot` (`E_6` past `jEb`) is a cast. -/
theorem isCast_rcRbrAslotStep19 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRbrAslotStep19 d M N P) := by
  unfold rcRbrAslotStep19; kit_closure

/-- Step 20 of `rcRbrAslot` (`E_6` past `t1`) is a cast. -/
theorem isCast_rcRbrAslotStep20 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRbrAslotStep20 d M N P) := by
  unfold rcRbrAslotStep20; kit_closure

/-- Step 21 of `rcRbrAslot` (`E_6` past `t2`) is a cast. -/
theorem isCast_rcRbrAslotStep21 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRbrAslotStep21 d M N P) := by
  unfold rcRbrAslotStep21; kit_closure

/-- Step 22 of `rcRbrAslot` (`E_6` past `t3`) is a cast. -/
theorem isCast_rcRbrAslotStep22 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRbrAslotStep22 d M N P) := by
  unfold rcRbrAslotStep22; kit_closure

/-- Step 23 of `rcRbrAslot` (the re-merge of `s8aa`, `s8ab`) is a cast. -/
theorem isCast_rcRbrAslotStep23 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRbrAslotStep23 d M N P) := by
  unfold rcRbrAslotStep23; kit_closure

end Cattrace
