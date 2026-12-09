import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.K.P203
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.Bricks.Shared

/-!
# rcR_sideA_leaf: the cast facts of the κ-runs, part 1 (G4 erase+sort emitter, es_fold.py)
`<run>Step<k>_isCast`, `<run>Brick<k>_isCast` for every cast step of every κ-run (kit_closure); the squares use them.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcRSideALeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL0` is a cast (kit). -/
theorem kL0Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL0Step4 d M N P) := by
  unfold kL0Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL0` is a cast (kit). -/
theorem kL0Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL0Step7 d M N P) := by
  unfold kL0Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.coev (braid A d.dual)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kL0` is a cast (kit). -/
theorem kL0Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL0Step14 d M N P) := by
  unfold kL0Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kL0` is a cast (kit). -/
theorem kL0Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL0Step17 d M N P) := by
  unfold kL0Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (braid A d.dual))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kL0` is a cast (kit). -/
theorem kL0Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL0Step21 d M N P) := by
  unfold kL0Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (braid A d.dual) (topInsertUnnest d.dual A d.evDual) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality (braid A d.dual)) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (assoc d.dual A (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (A ⊗ d.dual)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.evDual).symm (assoc d.dual A (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) (RcRSideALeaf.kL0Aux1 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest A d.dual d.evDual).symm (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kL0` is a cast (kit). -/
theorem kL0Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL0Step29 d M N P) := by
  unfold kL0Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (sinkBottomPast d.ev (braid d.dual A)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL1` is a cast (kit). -/
theorem kL1Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL1Step3 d M N P) := by
  unfold kL1Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL1` is a cast (kit). -/
theorem kL1Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL1Step6 d M N P) := by
  unfold kL1Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kL1` is a cast (kit). -/
theorem kL1Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL1Step13 d M N P) := by
  unfold kL1Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kL1` is a cast (kit). -/
theorem kL1Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL1Step16 d M N P) := by
  unfold kL1Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kL1` is a cast (kit). -/
theorem kL1Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL1Step20 d M N P) := by
  unfold kL1Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL1Brick20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (braid A d.dual) (topInsertUnnest d.dual A d.evDual) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality (braid A d.dual)) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (assoc d.dual A (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (A ⊗ d.dual)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.evDual).symm (assoc d.dual A (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) (RcRSideALeaf.kL1Aux1 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest A d.dual d.evDual).symm (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kL1` is a cast (kit). -/
theorem kL1Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL1Step28 d M N P) := by
  unfold kL1Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL2` is a cast (kit). -/
theorem kL2Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL2Step2 d M N P) := by
  unfold kL2Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL2` is a cast (kit). -/
theorem kL2Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL2Step5 d M N P) := by
  unfold kL2Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kL2` is a cast (kit). -/
theorem kL2Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL2Step12 d M N P) := by
  unfold kL2Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kL2` is a cast (kit). -/
theorem kL2Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL2Step15 d M N P) := by
  unfold kL2Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kL2` is a cast (kit). -/
theorem kL2Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL2Step19 d M N P) := by
  unfold kL2Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL2Brick19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (braid A d.dual) (topInsertUnnest d.dual A d.evDual) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality (braid A d.dual)) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (assoc d.dual A (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (A ⊗ d.dual)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.evDual).symm (assoc d.dual A (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) (RcRSideALeaf.kL2Aux1 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest A d.dual d.evDual).symm (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kL2` is a cast (kit). -/
theorem kL2Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL2Step27 d M N P) := by
  unfold kL2Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kL3` is a cast (kit). -/
theorem kL3Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL3Step1 d M N P) := by
  unfold kL3Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL3` is a cast (kit). -/
theorem kL3Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL3Step4 d M N P) := by
  unfold kL3Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kL3` is a cast (kit). -/
theorem kL3Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL3Step11 d M N P) := by
  unfold kL3Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kL3` is a cast (kit). -/
theorem kL3Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL3Step14 d M N P) := by
  unfold kL3Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kL3` is a cast (kit). -/
theorem kL3Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL3Step18 d M N P) := by
  unfold kL3Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (braid A d.dual) (topInsertUnnest d.dual A d.evDual) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality (braid A d.dual)) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (assoc d.dual A (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (A ⊗ d.dual)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.evDual).symm (assoc d.dual A (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) (RcRSideALeaf.kL3Aux1 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest A d.dual d.evDual).symm (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kL3` is a cast (kit). -/
theorem kL3Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL3Step26 d M N P) := by
  unfold kL3Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL4` is a cast (kit). -/
theorem kL4Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL4Step3 d M N P) := by
  unfold kL4Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kL4` is a cast (kit). -/
theorem kL4Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL4Step10 d M N P) := by
  unfold kL4Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kL4` is a cast (kit). -/
theorem kL4Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL4Step13 d M N P) := by
  unfold kL4Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kL4` is a cast (kit). -/
theorem kL4Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL4Step17 d M N P) := by
  unfold kL4Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (braid A d.dual) (topInsertUnnest d.dual A d.evDual) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality (braid A d.dual)) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (assoc d.dual A (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (A ⊗ d.dual)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.evDual).symm (assoc d.dual A (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) (RcRSideALeaf.kL4Aux1 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest A d.dual d.evDual).symm (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kL4` is a cast (kit). -/
theorem kL4Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL4Step25 d M N P) := by
  unfold kL4Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL5` is a cast (kit). -/
theorem kL5Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL5Step2 d M N P) := by
  unfold kL5Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kL5` is a cast (kit). -/
theorem kL5Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL5Step9 d M N P) := by
  unfold kL5Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kL5` is a cast (kit). -/
theorem kL5Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL5Step12 d M N P) := by
  unfold kL5Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kL5` is a cast (kit). -/
theorem kL5Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL5Step16 d M N P) := by
  unfold kL5Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL5Brick16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (braid A d.dual) (topInsertUnnest d.dual A d.evDual) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality (braid A d.dual)) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (assoc d.dual A (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (A ⊗ d.dual)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.evDual).symm (assoc d.dual A (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) (RcRSideALeaf.kL5Aux1 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest A d.dual d.evDual).symm (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kL5` is a cast (kit). -/
theorem kL5Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL5Step24 d M N P) := by
  unfold kL5Step24
  kit_closure


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
