import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.ES.KC.P12

/-!
# rcrRES: the cast facts of the κ-runs, part 13 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 1 of `kR16` is a cast (kit). -/
theorem kR16Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR16Step1 d M N P) := by
  unfold kR16Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR16Brick1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (braid d.dual A) (topInsertUnnest A d.dual d.evDual) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality (braid d.dual A)) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) ≫ (assoc A d.dual (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ A)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.evDual).symm (assoc A d.dual (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) (RcrRES.kR16Aux1 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual A d.evDual).symm (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR16` is a cast (kit). -/
theorem kR16Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR16Step4 d M N P) := by
  unfold kR16Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR16Brick4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcrRES.kR16Aux2 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR16` is a cast (kit). -/
theorem kR16Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR16Step9 d M N P) := by
  unfold kR16Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR16` is a cast (kit). -/
theorem kR16Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR16Step10 d M N P) := by
  unfold kR16Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR16` is a cast (kit). -/
theorem kR16Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR16Step13 d M N P) := by
  unfold kR16Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR16Brick13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.evDual ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR16` is a cast (kit). -/
theorem kR16Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR16Step18 d M N P) := by
  unfold kR16Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kR16` is a cast (kit). -/
theorem kR16Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR16Step20 d M N P) := by
  unfold kR16Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kR16` is a cast (kit). -/
theorem kR16Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR16Step23 d M N P) := by
  unfold kR16Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR16Brick23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR16Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR17` is a cast (kit). -/
theorem kR17Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR17Step2 d M N P) := by
  unfold kR17Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR17Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcrRES.kR17Aux1 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR17` is a cast (kit). -/
theorem kR17Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR17Step8 d M N P) := by
  unfold kR17Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR18` is a cast (kit). -/
theorem kR18Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR18Step2 d M N P) := by
  unfold kR18Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR18Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcrRES.kR18Aux1 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR18` is a cast (kit). -/
theorem kR18Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR18Step8 d M N P) := by
  unfold kR18Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR19` is a cast (kit). -/
theorem kR19Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR19Step2 d M N P) := by
  unfold kR19Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR19Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcrRES.kR19Aux1 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR19` is a cast (kit). -/
theorem kR19Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR19Step8 d M N P) := by
  unfold kR19Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR20` is a cast (kit). -/
theorem kR20Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR20Step2 d M N P) := by
  unfold kR20Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR20Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcrRES.kR20Aux1 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR20` is a cast (kit). -/
theorem kR20Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR20Step8 d M N P) := by
  unfold kR20Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR21` is a cast (kit). -/
theorem kR21Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR21Step2 d M N P) := by
  unfold kR21Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR21Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcrRES.kR21Aux1 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR21` is a cast (kit). -/
theorem kR21Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR21Step7 d M N P) := by
  unfold kR21Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR22` is a cast (kit). -/
theorem kR22Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR22Step2 d M N P) := by
  unfold kR22Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR22Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcrRES.kR22Aux1 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR22` is a cast (kit). -/
theorem kR22Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR22Step7 d M N P) := by
  unfold kR22Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR22` is a cast (kit). -/
theorem kR22Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR22Step13 d M N P) := by
  unfold kR22Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kR22` is a cast (kit). -/
theorem kR22Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR22Step22 d M N P) := by
  unfold kR22Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR22Brick22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcrRES.kR22Aux2 d M N P)) := by
  kit_closure


end

end RcrRES

end TwoDualizableData

end Cattrace
