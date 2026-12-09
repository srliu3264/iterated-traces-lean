import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.KC.P27

/-!
# rcR_sideA_leaf: the cast facts of the κ-runs, part 28 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 1 of `kL82` is a cast (kit). -/
theorem kL82Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL82Step1 d M N P) := by
  unfold kL82Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL82` is a cast (kit). -/
theorem kL82Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL82Step2 d M N P) := by
  unfold kL82Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL82` is a cast (kit). -/
theorem kL82Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL82Step3 d M N P) := by
  unfold kL82Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kL83` is a cast (kit). -/
theorem kL83Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL83Step1 d M N P) := by
  unfold kL83Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL83` is a cast (kit). -/
theorem kL83Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL83Step2 d M N P) := by
  unfold kL83Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kL84` is a cast (kit). -/
theorem kL84Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL84Step1 d M N P) := by
  unfold kL84Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR1` is a cast (kit). -/
theorem kR1Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR1Step4 d M N P) := by
  unfold kR1Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR1` is a cast (kit). -/
theorem kR1Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR1Step7 d M N P) := by
  unfold kR1Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR1` is a cast (kit). -/
theorem kR1Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR1Step14 d M N P) := by
  unfold kR1Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR1` is a cast (kit). -/
theorem kR1Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR1Step17 d M N P) := by
  unfold kR1Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kR1` is a cast (kit). -/
theorem kR1Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR1Step20 d M N P) := by
  unfold kR1Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kR1` is a cast (kit). -/
theorem kR1Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR1Step28 d M N P) := by
  unfold kR1Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR1Brick28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcRSideALeaf.kR1Aux1 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR2` is a cast (kit). -/
theorem kR2Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR2Step4 d M N P) := by
  unfold kR2Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR2` is a cast (kit). -/
theorem kR2Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR2Step6 d M N P) := by
  unfold kR2Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR2Brick6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.coev (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR2` is a cast (kit). -/
theorem kR2Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR2Step14 d M N P) := by
  unfold kR2Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR2` is a cast (kit). -/
theorem kR2Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR2Step16 d M N P) := by
  unfold kR2Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR2Brick16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR2` is a cast (kit). -/
theorem kR2Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR2Step27 d M N P) := by
  unfold kR2Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR2Brick27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcRSideALeaf.kR2Aux1 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR3` is a cast (kit). -/
theorem kR3Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR3Step4 d M N P) := by
  unfold kR3Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR3` is a cast (kit). -/
theorem kR3Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR3Step6 d M N P) := by
  unfold kR3Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR3` is a cast (kit). -/
theorem kR3Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR3Step14 d M N P) := by
  unfold kR3Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR3` is a cast (kit). -/
theorem kR3Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR3Step16 d M N P) := by
  unfold kR3Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kR3` is a cast (kit). -/
theorem kR3Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR3Step26 d M N P) := by
  unfold kR3Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcRSideALeaf.kR3Aux1 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR4` is a cast (kit). -/
theorem kR4Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR4Step4 d M N P) := by
  unfold kR4Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR4` is a cast (kit). -/
theorem kR4Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR4Step6 d M N P) := by
  unfold kR4Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR4` is a cast (kit). -/
theorem kR4Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR4Step14 d M N P) := by
  unfold kR4Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR4` is a cast (kit). -/
theorem kR4Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR4Step16 d M N P) := by
  unfold kR4Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kR4` is a cast (kit). -/
theorem kR4Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR4Step25 d M N P) := by
  unfold kR4Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR4Brick25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcRSideALeaf.kR4Aux1 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR5` is a cast (kit). -/
theorem kR5Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR5Step5 d M N P) := by
  unfold kR5Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR5` is a cast (kit). -/
theorem kR5Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR5Step6 d M N P) := by
  unfold kR5Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR5` is a cast (kit). -/
theorem kR5Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR5Step15 d M N P) := by
  unfold kR5Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR5Brick15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR5` is a cast (kit). -/
theorem kR5Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR5Step16 d M N P) := by
  unfold kR5Step16
  kit_closure


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
