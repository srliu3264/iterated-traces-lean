import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.KC.P50

/-!
# rcR_sideA_leaf: the cast facts of the κ-runs, part 51 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 3 of `kR86` is a cast (kit). -/
theorem kR86Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR86Step3 d M N P) := by
  unfold kR86Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR86Brick3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR86Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR86` is a cast (kit). -/
theorem kR86Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR86Step4 d M N P) := by
  unfold kR86Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR86Brick4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR86Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR86` is a cast (kit). -/
theorem kR86Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR86Step5 d M N P) := by
  unfold kR86Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR86Brick5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR86Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR86` is a cast (kit). -/
theorem kR86Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR86Step9 d M N P) := by
  unfold kR86Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR86` is a cast (kit). -/
theorem kR86Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR86Step10 d M N P) := by
  unfold kR86Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR86` is a cast (kit). -/
theorem kR86Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR86Step11 d M N P) := by
  unfold kR86Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR86` is a cast (kit). -/
theorem kR86Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR86Step13 d M N P) := by
  unfold kR86Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR86Brick13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcRSideALeaf.kR86Aux4 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR86` is a cast (kit). -/
theorem kR86Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR86Step15 d M N P) := by
  unfold kR86Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR86Brick15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR86Aux5 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR86` is a cast (kit). -/
theorem kR86Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR86Step17 d M N P) := by
  unfold kR86Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR86` is a cast (kit). -/
theorem kR86Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR86Step18 d M N P) := by
  unfold kR86Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kR86` is a cast (kit). -/
theorem kR86Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR86Step19 d M N P) := by
  unfold kR86Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kR86` is a cast (kit). -/
theorem kR86Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR86Step20 d M N P) := by
  unfold kR86Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR86Brick20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR86Aux6 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kR86` is a cast (kit). -/
theorem kR86Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR86Step22 d M N P) := by
  unfold kR86Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR86Brick22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR86Aux7 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR87` is a cast (kit). -/
theorem kR87Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR87Step3 d M N P) := by
  unfold kR87Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR87Brick3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR87Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR87` is a cast (kit). -/
theorem kR87Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR87Step4 d M N P) := by
  unfold kR87Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR87Brick4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR87Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR87` is a cast (kit). -/
theorem kR87Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR87Step8 d M N P) := by
  unfold kR87Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR87` is a cast (kit). -/
theorem kR87Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR87Step9 d M N P) := by
  unfold kR87Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR87` is a cast (kit). -/
theorem kR87Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR87Step10 d M N P) := by
  unfold kR87Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR87` is a cast (kit). -/
theorem kR87Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR87Step12 d M N P) := by
  unfold kR87Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR87Brick12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcRSideALeaf.kR87Aux3 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR87` is a cast (kit). -/
theorem kR87Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR87Step14 d M N P) := by
  unfold kR87Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR87Brick14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR87Aux4 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR87` is a cast (kit). -/
theorem kR87Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR87Step16 d M N P) := by
  unfold kR87Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR87` is a cast (kit). -/
theorem kR87Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR87Step17 d M N P) := by
  unfold kR87Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR87` is a cast (kit). -/
theorem kR87Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR87Step18 d M N P) := by
  unfold kR87Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kR87` is a cast (kit). -/
theorem kR87Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR87Step19 d M N P) := by
  unfold kR87Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR87Brick19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR87Aux5 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR87` is a cast (kit). -/
theorem kR87Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR87Step21 d M N P) := by
  unfold kR87Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR87Brick21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR87Aux6 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR88` is a cast (kit). -/
theorem kR88Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR88Step3 d M N P) := by
  unfold kR88Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR88Brick3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR88Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR88` is a cast (kit). -/
theorem kR88Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR88Step7 d M N P) := by
  unfold kR88Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR88` is a cast (kit). -/
theorem kR88Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR88Step8 d M N P) := by
  unfold kR88Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR88` is a cast (kit). -/
theorem kR88Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR88Step9 d M N P) := by
  unfold kR88Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR88` is a cast (kit). -/
theorem kR88Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR88Step11 d M N P) := by
  unfold kR88Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR88Brick11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcRSideALeaf.kR88Aux2 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR88` is a cast (kit). -/
theorem kR88Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR88Step13 d M N P) := by
  unfold kR88Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR88Brick13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR88Aux3 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR88` is a cast (kit). -/
theorem kR88Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR88Step15 d M N P) := by
  unfold kR88Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR88` is a cast (kit). -/
theorem kR88Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR88Step16 d M N P) := by
  unfold kR88Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR88` is a cast (kit). -/
theorem kR88Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR88Step17 d M N P) := by
  unfold kR88Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR88` is a cast (kit). -/
theorem kR88Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR88Step18 d M N P) := by
  unfold kR88Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR88Brick18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR88Aux4 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kR88` is a cast (kit). -/
theorem kR88Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR88Step20 d M N P) := by
  unfold kR88Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR88Brick20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR88Aux5 d M N P)) := by
  kit_closure


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
