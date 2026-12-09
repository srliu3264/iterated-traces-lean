import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.KC.P43

/-!
# rcR_sideA_leaf: the cast facts of the κ-runs, part 44 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 3 of `kR72` is a cast (kit). -/
theorem kR72Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR72Step3 d M N P) := by
  unfold kR72Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR72` is a cast (kit). -/
theorem kR72Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR72Step4 d M N P) := by
  unfold kR72Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR72` is a cast (kit). -/
theorem kR72Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR72Step5 d M N P) := by
  unfold kR72Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR72` is a cast (kit). -/
theorem kR72Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR72Step12 d M N P) := by
  unfold kR72Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR72` is a cast (kit). -/
theorem kR72Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR72Step13 d M N P) := by
  unfold kR72Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR72` is a cast (kit). -/
theorem kR72Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR72Step14 d M N P) := by
  unfold kR72Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR72` is a cast (kit). -/
theorem kR72Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR72Step17 d M N P) := by
  unfold kR72Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR72Brick17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR72Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR72` is a cast (kit). -/
theorem kR72Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR72Step18 d M N P) := by
  unfold kR72Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR72Brick18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR72Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kR72` is a cast (kit). -/
theorem kR72Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR72Step19 d M N P) := by
  unfold kR72Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR72Brick19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR72Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kR72` is a cast (kit). -/
theorem kR72Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR72Step23 d M N P) := by
  unfold kR72Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kR72` is a cast (kit). -/
theorem kR72Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR72Step24 d M N P) := by
  unfold kR72Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kR72` is a cast (kit). -/
theorem kR72Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR72Step25 d M N P) := by
  unfold kR72Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR72` is a cast (kit). -/
theorem kR72Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR72Step27 d M N P) := by
  unfold kR72Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR72Brick27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcRSideALeaf.kR72Aux4 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kR72` is a cast (kit). -/
theorem kR72Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR72Step29 d M N P) := by
  unfold kR72Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR72Brick29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR72Aux5 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 31 of `kR72` is a cast (kit). -/
theorem kR72Step31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR72Step31 d M N P) := by
  unfold kR72Step31
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 32 of `kR72` is a cast (kit). -/
theorem kR72Step32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR72Step32 d M N P) := by
  unfold kR72Step32
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 33 of `kR72` is a cast (kit). -/
theorem kR72Step33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR72Step33 d M N P) := by
  unfold kR72Step33
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 34 of `kR72` is a cast (kit). -/
theorem kR72Step34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR72Step34 d M N P) := by
  unfold kR72Step34
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR72Brick34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR72Aux6 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 36 of `kR72` is a cast (kit). -/
theorem kR72Step36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR72Step36 d M N P) := by
  unfold kR72Step36
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR72Brick36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR72Aux7 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR73` is a cast (kit). -/
theorem kR73Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR73Step2 d M N P) := by
  unfold kR73Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR73` is a cast (kit). -/
theorem kR73Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR73Step3 d M N P) := by
  unfold kR73Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR73` is a cast (kit). -/
theorem kR73Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR73Step4 d M N P) := by
  unfold kR73Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR73` is a cast (kit). -/
theorem kR73Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR73Step11 d M N P) := by
  unfold kR73Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR73` is a cast (kit). -/
theorem kR73Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR73Step12 d M N P) := by
  unfold kR73Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR73` is a cast (kit). -/
theorem kR73Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR73Step13 d M N P) := by
  unfold kR73Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR73` is a cast (kit). -/
theorem kR73Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR73Step16 d M N P) := by
  unfold kR73Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR73Brick16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR73Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR73` is a cast (kit). -/
theorem kR73Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR73Step17 d M N P) := by
  unfold kR73Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR73Brick17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR73Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR73` is a cast (kit). -/
theorem kR73Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR73Step18 d M N P) := by
  unfold kR73Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR73Brick18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR73Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kR73` is a cast (kit). -/
theorem kR73Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR73Step22 d M N P) := by
  unfold kR73Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kR73` is a cast (kit). -/
theorem kR73Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR73Step23 d M N P) := by
  unfold kR73Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kR73` is a cast (kit). -/
theorem kR73Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR73Step24 d M N P) := by
  unfold kR73Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kR73` is a cast (kit). -/
theorem kR73Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR73Step26 d M N P) := by
  unfold kR73Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR73Brick26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcRSideALeaf.kR73Aux4 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kR73` is a cast (kit). -/
theorem kR73Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR73Step28 d M N P) := by
  unfold kR73Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR73Brick28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR73Aux5 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 30 of `kR73` is a cast (kit). -/
theorem kR73Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR73Step30 d M N P) := by
  unfold kR73Step30
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 31 of `kR73` is a cast (kit). -/
theorem kR73Step31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR73Step31 d M N P) := by
  unfold kR73Step31
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 32 of `kR73` is a cast (kit). -/
theorem kR73Step32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR73Step32 d M N P) := by
  unfold kR73Step32
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 33 of `kR73` is a cast (kit). -/
theorem kR73Step33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR73Step33 d M N P) := by
  unfold kR73Step33
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR73Brick33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR73Aux6 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 35 of `kR73` is a cast (kit). -/
theorem kR73Step35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR73Step35 d M N P) := by
  unfold kR73Step35
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR73Brick35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR73Aux7 d M N P)) := by
  kit_closure


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
