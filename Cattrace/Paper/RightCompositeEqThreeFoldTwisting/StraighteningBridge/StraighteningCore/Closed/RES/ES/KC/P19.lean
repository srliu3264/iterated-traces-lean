import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.ES.KC.P18

/-!
# rcrRES: the cast facts of the κ-runs, part 19 (G4 erase+sort emitter, es_fold.py)
`<run>Step<k>_isCast`, `<run>Brick<k>_isCast` for every cast step of every κ-run (kit_closure); the squares use them.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcrRES

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR41` is a cast (kit). -/
theorem kR41Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR41Step1 d M N P) := by
  unfold kR41Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR41Brick1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcrRES.kR41Aux1 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR41` is a cast (kit). -/
theorem kR41Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR41Step4 d M N P) := by
  unfold kR41Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR41` is a cast (kit). -/
theorem kR41Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR41Step5 d M N P) := by
  unfold kR41Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR41` is a cast (kit). -/
theorem kR41Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR41Step6 d M N P) := by
  unfold kR41Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR41` is a cast (kit). -/
theorem kR41Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR41Step8 d M N P) := by
  unfold kR41Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR41Brick8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR41Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR41` is a cast (kit). -/
theorem kR41Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR41Step9 d M N P) := by
  unfold kR41Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR41Brick9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR41Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR41` is a cast (kit). -/
theorem kR41Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR41Step10 d M N P) := by
  unfold kR41Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR41Brick10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR41Aux4 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR41` is a cast (kit). -/
theorem kR41Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR41Step13 d M N P) := by
  unfold kR41Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR41` is a cast (kit). -/
theorem kR41Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR41Step14 d M N P) := by
  unfold kR41Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR41` is a cast (kit). -/
theorem kR41Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR41Step15 d M N P) := by
  unfold kR41Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR41` is a cast (kit). -/
theorem kR41Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR41Step16 d M N P) := by
  unfold kR41Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR41Brick16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcrRES.kR41Aux5 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR42` is a cast (kit). -/
theorem kR42Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR42Step1 d M N P) := by
  unfold kR42Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR42` is a cast (kit). -/
theorem kR42Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR42Step2 d M N P) := by
  unfold kR42Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR42` is a cast (kit). -/
theorem kR42Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR42Step3 d M N P) := by
  unfold kR42Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR42` is a cast (kit). -/
theorem kR42Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR42Step4 d M N P) := by
  unfold kR42Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR42Brick4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcrRES.kR42Aux1 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR42` is a cast (kit). -/
theorem kR42Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR42Step7 d M N P) := by
  unfold kR42Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR42Brick7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR42Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR42` is a cast (kit). -/
theorem kR42Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR42Step8 d M N P) := by
  unfold kR42Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR42Brick8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR42Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR42` is a cast (kit). -/
theorem kR42Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR42Step9 d M N P) := by
  unfold kR42Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR42Brick9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR42Aux4 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR42` is a cast (kit). -/
theorem kR42Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR42Step12 d M N P) := by
  unfold kR42Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR42` is a cast (kit). -/
theorem kR42Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR42Step13 d M N P) := by
  unfold kR42Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR42` is a cast (kit). -/
theorem kR42Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR42Step14 d M N P) := by
  unfold kR42Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR42` is a cast (kit). -/
theorem kR42Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR42Step15 d M N P) := by
  unfold kR42Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR42Brick15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcrRES.kR42Aux5 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR43` is a cast (kit). -/
theorem kR43Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR43Step1 d M N P) := by
  unfold kR43Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR43` is a cast (kit). -/
theorem kR43Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR43Step2 d M N P) := by
  unfold kR43Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR43` is a cast (kit). -/
theorem kR43Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR43Step3 d M N P) := by
  unfold kR43Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR43Brick3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcrRES.kR43Aux1 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR43` is a cast (kit). -/
theorem kR43Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR43Step6 d M N P) := by
  unfold kR43Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR43Brick6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR43Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR43` is a cast (kit). -/
theorem kR43Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR43Step7 d M N P) := by
  unfold kR43Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR43Brick7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR43Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR43` is a cast (kit). -/
theorem kR43Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR43Step8 d M N P) := by
  unfold kR43Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR43Brick8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR43Aux4 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR43` is a cast (kit). -/
theorem kR43Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR43Step11 d M N P) := by
  unfold kR43Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR43` is a cast (kit). -/
theorem kR43Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR43Step12 d M N P) := by
  unfold kR43Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR43` is a cast (kit). -/
theorem kR43Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR43Step13 d M N P) := by
  unfold kR43Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR43` is a cast (kit). -/
theorem kR43Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR43Step14 d M N P) := by
  unfold kR43Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR43Brick14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcrRES.kR43Aux5 d M N P)) := by
  kit_closure


end

end RcrRES

end TwoDualizableData

end Cattrace
