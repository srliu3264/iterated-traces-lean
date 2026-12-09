import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.ES.KC.P17

/-!
# rcrRES: the cast facts of the κ-runs, part 18 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 1 of `kR38` is a cast (kit). -/
theorem kR38Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR38Step1 d M N P) := by
  unfold kR38Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR38Brick1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcrRES.kR38Aux1 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR38` is a cast (kit). -/
theorem kR38Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR38Step7 d M N P) := by
  unfold kR38Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR38` is a cast (kit). -/
theorem kR38Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR38Step8 d M N P) := by
  unfold kR38Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR38` is a cast (kit). -/
theorem kR38Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR38Step9 d M N P) := by
  unfold kR38Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR38` is a cast (kit). -/
theorem kR38Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR38Step11 d M N P) := by
  unfold kR38Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR38Brick11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR38Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR38` is a cast (kit). -/
theorem kR38Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR38Step12 d M N P) := by
  unfold kR38Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR38Brick12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR38Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR38` is a cast (kit). -/
theorem kR38Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR38Step13 d M N P) := by
  unfold kR38Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR38Brick13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR38Aux4 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR38` is a cast (kit). -/
theorem kR38Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR38Step16 d M N P) := by
  unfold kR38Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR38` is a cast (kit). -/
theorem kR38Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR38Step17 d M N P) := by
  unfold kR38Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR38` is a cast (kit). -/
theorem kR38Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR38Step18 d M N P) := by
  unfold kR38Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kR38` is a cast (kit). -/
theorem kR38Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR38Step19 d M N P) := by
  unfold kR38Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR38Brick19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcrRES.kR38Aux5 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR39` is a cast (kit). -/
theorem kR39Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR39Step1 d M N P) := by
  unfold kR39Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR39Brick1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcrRES.kR39Aux1 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR39` is a cast (kit). -/
theorem kR39Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR39Step6 d M N P) := by
  unfold kR39Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR39` is a cast (kit). -/
theorem kR39Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR39Step7 d M N P) := by
  unfold kR39Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR39` is a cast (kit). -/
theorem kR39Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR39Step8 d M N P) := by
  unfold kR39Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR39` is a cast (kit). -/
theorem kR39Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR39Step10 d M N P) := by
  unfold kR39Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR39Brick10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR39Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR39` is a cast (kit). -/
theorem kR39Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR39Step11 d M N P) := by
  unfold kR39Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR39Brick11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR39Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR39` is a cast (kit). -/
theorem kR39Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR39Step12 d M N P) := by
  unfold kR39Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR39Brick12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR39Aux4 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR39` is a cast (kit). -/
theorem kR39Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR39Step15 d M N P) := by
  unfold kR39Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR39` is a cast (kit). -/
theorem kR39Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR39Step16 d M N P) := by
  unfold kR39Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR39` is a cast (kit). -/
theorem kR39Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR39Step17 d M N P) := by
  unfold kR39Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR39` is a cast (kit). -/
theorem kR39Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR39Step18 d M N P) := by
  unfold kR39Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR39Brick18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcrRES.kR39Aux5 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR40` is a cast (kit). -/
theorem kR40Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR40Step1 d M N P) := by
  unfold kR40Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR40Brick1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcrRES.kR40Aux1 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR40` is a cast (kit). -/
theorem kR40Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR40Step5 d M N P) := by
  unfold kR40Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR40` is a cast (kit). -/
theorem kR40Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR40Step6 d M N P) := by
  unfold kR40Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR40` is a cast (kit). -/
theorem kR40Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR40Step7 d M N P) := by
  unfold kR40Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR40` is a cast (kit). -/
theorem kR40Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR40Step9 d M N P) := by
  unfold kR40Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR40Brick9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR40Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR40` is a cast (kit). -/
theorem kR40Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR40Step10 d M N P) := by
  unfold kR40Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR40Brick10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR40Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR40` is a cast (kit). -/
theorem kR40Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR40Step11 d M N P) := by
  unfold kR40Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR40Brick11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR40Aux4 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR40` is a cast (kit). -/
theorem kR40Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR40Step14 d M N P) := by
  unfold kR40Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR40` is a cast (kit). -/
theorem kR40Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR40Step15 d M N P) := by
  unfold kR40Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR40` is a cast (kit). -/
theorem kR40Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR40Step16 d M N P) := by
  unfold kR40Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR40` is a cast (kit). -/
theorem kR40Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR40Step17 d M N P) := by
  unfold kR40Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR40Brick17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcrRES.kR40Aux5 d M N P)) := by
  kit_closure


end

end RcrRES

end TwoDualizableData

end Cattrace
