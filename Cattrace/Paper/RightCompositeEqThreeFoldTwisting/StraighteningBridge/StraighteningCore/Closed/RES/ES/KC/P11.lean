import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.ES.KC.P10

/-!
# rcrRES: the cast facts of the κ-runs, part 11 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 3 of `kR9` is a cast (kit). -/
theorem kR9Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR9Step3 d M N P) := by
  unfold kR9Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR9` is a cast (kit). -/
theorem kR9Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR9Step4 d M N P) := by
  unfold kR9Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR9Brick4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcrRES.kR9Aux1 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR9` is a cast (kit). -/
theorem kR9Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR9Step9 d M N P) := by
  unfold kR9Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kR9` is a cast (kit). -/
theorem kR9Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR9Step19 d M N P) := by
  unfold kR9Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR10` is a cast (kit). -/
theorem kR10Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR10Step1 d M N P) := by
  unfold kR10Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR10Brick1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (braid d.dual A) (topInsertUnnest A d.dual d.evDual) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality (braid d.dual A)) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) ≫ (assoc A d.dual (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ A)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.evDual).symm (assoc A d.dual (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) (RcrRES.kR10Aux1 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual A d.evDual).symm (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR10` is a cast (kit). -/
theorem kR10Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR10Step4 d M N P) := by
  unfold kR10Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR10` is a cast (kit). -/
theorem kR10Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR10Step5 d M N P) := by
  unfold kR10Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR10Brick5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcrRES.kR10Aux2 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR10` is a cast (kit). -/
theorem kR10Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR10Step10 d M N P) := by
  unfold kR10Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kR10` is a cast (kit). -/
theorem kR10Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR10Step20 d M N P) := by
  unfold kR10Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR11` is a cast (kit). -/
theorem kR11Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR11Step1 d M N P) := by
  unfold kR11Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR11Brick1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (braid d.dual A) (topInsertUnnest A d.dual d.evDual) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality (braid d.dual A)) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) ≫ (assoc A d.dual (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ A)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.evDual).symm (assoc A d.dual (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) (RcrRES.kR11Aux1 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual A d.evDual).symm (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR11` is a cast (kit). -/
theorem kR11Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR11Step4 d M N P) := by
  unfold kR11Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR11Brick4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcrRES.kR11Aux2 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR11` is a cast (kit). -/
theorem kR11Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR11Step9 d M N P) := by
  unfold kR11Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR11` is a cast (kit). -/
theorem kR11Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR11Step13 d M N P) := by
  unfold kR11Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR11` is a cast (kit). -/
theorem kR11Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR11Step18 d M N P) := by
  unfold kR11Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR11Brick18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR11Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR11` is a cast (kit). -/
theorem kR11Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR11Step21 d M N P) := by
  unfold kR11Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR12` is a cast (kit). -/
theorem kR12Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR12Step1 d M N P) := by
  unfold kR12Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR12Brick1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (braid d.dual A) (topInsertUnnest A d.dual d.evDual) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality (braid d.dual A)) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) ≫ (assoc A d.dual (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ A)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.evDual).symm (assoc A d.dual (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) (RcrRES.kR12Aux1 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual A d.evDual).symm (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR12` is a cast (kit). -/
theorem kR12Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR12Step4 d M N P) := by
  unfold kR12Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR12Brick4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcrRES.kR12Aux2 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR12` is a cast (kit). -/
theorem kR12Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR12Step9 d M N P) := by
  unfold kR12Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR12` is a cast (kit). -/
theorem kR12Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR12Step14 d M N P) := by
  unfold kR12Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR12Brick14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (blockInterchange M (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kR12` is a cast (kit). -/
theorem kR12Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR12Step19 d M N P) := by
  unfold kR12Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR12Brick19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR12Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR12` is a cast (kit). -/
theorem kR12Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR12Step21 d M N P) := by
  unfold kR12Step21
  kit_closure


end

end RcrRES

end TwoDualizableData

end Cattrace
