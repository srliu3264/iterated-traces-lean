import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Reduction.SlotCells
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningBridge
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Glue
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.Fold
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.Bridge
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.Boundaries
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Paper
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Chains
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiUnitLeafCasts
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiUnitCastTools
import Cattrace.Bicategory.Monoidal.BraidingNatRunitInv
import Cattrace.Bicategory.Monoidal.QuasistrictCastsG3
import Cattrace.Paper.ShadowThreeBlockOpeningUpper.Dictionary

/-!
# `rcrRS_squares`, the hand's start block (G1 text-protocol hand, 2026-10-31)

`hand_start` of G4's `RSSquares` (`…/Closed/RS.lean`): the hand's start block `hsRAssemblyStart ≪≫ hsRADict0` (HAND_LEFT rows
1–2: coherence and the κ-type dictionary cells) is a cast under the quasistrict ruling (the kit's `kit_closure`), so it is the
`eqToHom` of the 1-cell equality `openFrameR (𝟙 X) = hsRAWord0` it witnesses (`rs_hW`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.RSCore

open TwoDualizableData MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory ShadowDatum Cattrace.CastConj

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

section Hand

variable (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- The hand's start block is a cast. -/
theorem rs_hand_isCast : IsCastIso (hsRAssemblyStart d M N P ≪≫ hsRADict0 d M N P) := by kit_closure

/-- `hW`: the frame at the identity slot and the hand word are the same 1-cell. -/
theorem rs_hW : openFrameR d M N P (𝟙 (A ⊗ d.dual)) = hsRAWord0 d M N P := (rs_hand_isCast d M N P).choose

/-- `hand_start`: the hand's start block is the cast of `rs_hW`. -/
theorem rs_hand_start : (hsRAssemblyStart d M N P).hom ≫ (hsRADict0 d M N P).hom = eqToHom (rs_hW d M N P) := by
  have h := IsCast.eq_of (rs_hand_isCast d M N P) (rs_hW d M N P)
  rwa [Iso.trans_hom] at h

end Hand

end

end Cattrace.RSCore
