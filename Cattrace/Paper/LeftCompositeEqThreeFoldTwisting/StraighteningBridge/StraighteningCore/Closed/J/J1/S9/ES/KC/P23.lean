import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.J.J1.S9.ES.KC.P22

/-!
# lcj1s9NB25: the cast facts of the κ-runs, part 23 (G4 erase+sort emitter, es_fold.py)
`<run>Step<k>_isCast`, `<run>Brick<k>_isCast` for every cast step of every κ-run (kit_closure); the squares use them.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace Lcj1s9NB25

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR7` is a cast (kit). -/
theorem kR7Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step1 d M N P) := by
  unfold kR7Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR7` is a cast (kit). -/
theorem kR7Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step3 d M N P) := by
  unfold kR7Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR7` is a cast (kit). -/
theorem kR7Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step4 d M N P) := by
  unfold kR7Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR7` is a cast (kit). -/
theorem kR7Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step5 d M N P) := by
  unfold kR7Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR7` is a cast (kit). -/
theorem kR7Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step6 d M N P) := by
  unfold kR7Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR7` is a cast (kit). -/
theorem kR7Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step8 d M N P) := by
  unfold kR7Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR7Brick8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual)) (tlWhisk d.dual (topInsertUnnest d.dual A d.evDual) ≪≫ tlComp₁₂ d.dual (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual (d.dual ⊗ A) d.evDual) (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (d.dual ⊗ A))) (α_ _ _ _)) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual))) ((𝟙 (d.dual ⊗ (d.dual ⊗ A)) ⊗ₘ d.evDual) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A))))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (A ⊗ d.dual))) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual)) d.evDual).symm ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ d.evDual) (kR7Aux1 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (tlWhisk d.dual (topInsertUnnest A d.dual d.evDual) ≪≫ tlComp₁₂ d.dual (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual (A ⊗ d.dual) d.evDual) (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (A ⊗ d.dual))) (α_ _ _ _)).symm ((((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (d.dual ⊗ A) d.dual (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR7` is a cast (kit). -/
theorem kR7Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step9 d M N P) := by
  unfold kR7Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR7Brick9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)) (tlWhisk d.dual (topInsertUnnest A d.dual d.evDual) ≪≫ tlComp₁₂ d.dual (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual (A ⊗ d.dual) d.evDual) (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (A ⊗ d.dual))) (α_ _ _ _)) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) ((𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ d.evDual) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (A ⊗ (d.dual ⊗ d.dual))) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)) d.evDual).symm ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ (d.dual ⊗ d.dual)) ⊗ₘ d.evDual) (kR7Aux2 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (tlWhisk A (topInsertUnnest d.dual d.dual d.evDual) ≪≫ tlComp₁₂ A (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest A (d.dual ⊗ d.dual) d.evDual) (𝟙 A ⊗ₘ (assoc d.dual d.dual (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (A ⊗ (d.dual ⊗ d.dual))) (α_ _ _ _)).symm ((((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR7` is a cast (kit). -/
theorem kR7Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step10 d M N P) := by
  unfold kR7Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR7Brick10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR7Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR7` is a cast (kit). -/
theorem kR7Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step11 d M N P) := by
  unfold kR7Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR7Brick11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR7Aux4 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR7` is a cast (kit). -/
theorem kR7Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step12 d M N P) := by
  unfold kR7Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR7Brick12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR7Aux5 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR7` is a cast (kit). -/
theorem kR7Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step15 d M N P) := by
  unfold kR7Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR7Brick15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (braid d.dual A) (topInsertUnnest A d.dual d.evDual) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality (braid d.dual A)) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) ≫ (assoc A d.dual (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ A)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.evDual).symm (assoc A d.dual (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) (kR7Aux6 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual A d.evDual).symm (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR7` is a cast (kit). -/
theorem kR7Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step16 d M N P) := by
  unfold kR7Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR7Brick16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual)) (tlWhisk d.dual (topInsertUnnest d.dual A d.evDual) ≪≫ tlComp₁₂ d.dual (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual (d.dual ⊗ A) d.evDual) (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (d.dual ⊗ A))) (α_ _ _ _)) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual))) ((𝟙 (d.dual ⊗ (d.dual ⊗ A)) ⊗ₘ d.evDual) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A))))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (A ⊗ d.dual))) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual)) d.evDual).symm ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ d.evDual) (kR7Aux7 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (tlWhisk d.dual (topInsertUnnest A d.dual d.evDual) ≪≫ tlComp₁₂ d.dual (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual (A ⊗ d.dual) d.evDual) (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (A ⊗ d.dual))) (α_ _ _ _)).symm ((((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (d.dual ⊗ A) d.dual (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR7` is a cast (kit). -/
theorem kR7Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step17 d M N P) := by
  unfold kR7Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR7Brick17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR7Aux8 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR7` is a cast (kit). -/
theorem kR7Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step18 d M N P) := by
  unfold kR7Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR7Brick18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR7Aux9 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kR7` is a cast (kit). -/
theorem kR7Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step20 d M N P) := by
  unfold kR7Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR7` is a cast (kit). -/
theorem kR7Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step21 d M N P) := by
  unfold kR7Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kR7` is a cast (kit). -/
theorem kR7Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step22 d M N P) := by
  unfold kR7Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kR7` is a cast (kit). -/
theorem kR7Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step23 d M N P) := by
  unfold kR7Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kR7` is a cast (kit). -/
theorem kR7Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step25 d M N P) := by
  unfold kR7Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR7Brick25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR7Aux10 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR7` is a cast (kit). -/
theorem kR7Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step27 d M N P) := by
  unfold kR7Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR7Brick27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR7Aux11 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kR7` is a cast (kit). -/
theorem kR7Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step28 d M N P) := by
  unfold kR7Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR7Brick28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR7Aux12 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kR7` is a cast (kit). -/
theorem kR7Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step29 d M N P) := by
  unfold kR7Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR7Brick29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR7Aux13 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 30 of `kR7` is a cast (kit). -/
theorem kR7Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step30 d M N P) := by
  unfold kR7Step30
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR7Brick30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR7Aux14 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 31 of `kR7` is a cast (kit). -/
theorem kR7Step31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step31 d M N P) := by
  unfold kR7Step31
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR7Brick31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR7Aux15 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 33 of `kR7` is a cast (kit). -/
theorem kR7Step33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step33 d M N P) := by
  unfold kR7Step33
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR7Brick33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR7Aux16 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 34 of `kR7` is a cast (kit). -/
theorem kR7Step34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step34 d M N P) := by
  unfold kR7Step34
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR7Brick34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR7Aux17 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 35 of `kR7` is a cast (kit). -/
theorem kR7Step35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step35 d M N P) := by
  unfold kR7Step35
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR7Brick35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR7Aux18 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 36 of `kR7` is a cast (kit). -/
theorem kR7Step36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step36 d M N P) := by
  unfold kR7Step36
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR7Brick36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR7Aux19 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 37 of `kR7` is a cast (kit). -/
theorem kR7Step37_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step37 d M N P) := by
  unfold kR7Step37
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR7Brick37_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))) ≪≫ (kR7Aux20 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, A)).symm)))).symm (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 38 of `kR7` is a cast (kit). -/
theorem kR7Step38_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step38 d M N P) := by
  unfold kR7Step38
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR7Brick38_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (d.dual ⊗ A) d.dual (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A))))) (tlWhisk d.dual (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, A)).symm))))) ≪≫ (kR7Aux21 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))).symm ((((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (d.dual ⊗ A) d.dual (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 39 of `kR7` is a cast (kit). -/
theorem kR7Step39_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step39 d M N P) := by
  unfold kR7Step39
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR7Brick39_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assocInv (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A)))))))) (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))) ≪≫ (kR7Aux22 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))).symm ((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assocInv (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 40 of `kR7` is a cast (kit). -/
theorem kR7Step40_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step40 d M N P) := by
  unfold kR7Step40
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR7Brick40_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((assocInv (d.dual ⊗ A) d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) (tlWhisk d.dual (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))))) ≪≫ (kR7Aux23 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))))).symm ((assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((assocInv (d.dual ⊗ A) d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 41 of `kR7` is a cast (kit). -/
theorem kR7Step41_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step41 d M N P) := by
  unfold kR7Step41
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 42 of `kR7` is a cast (kit). -/
theorem kR7Step42_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step42 d M N P) := by
  unfold kR7Step42
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 44 of `kR7` is a cast (kit). -/
theorem kR7Step44_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step44 d M N P) := by
  unfold kR7Step44
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR7Brick44_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (kR7Aux24 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 46 of `kR7` is a cast (kit). -/
theorem kR7Step46_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step46 d M N P) := by
  unfold kR7Step46
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 47 of `kR7` is a cast (kit). -/
theorem kR7Step47_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step47 d M N P) := by
  unfold kR7Step47
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 48 of `kR7` is a cast (kit). -/
theorem kR7Step48_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step48 d M N P) := by
  unfold kR7Step48
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR7Brick48_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (tlWhisk d.dual (topPairUnnest d.dual A d.ev) ≪≫ tlComp₁₂ d.dual (Iso.refl ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) ≫ runit (d.dual ⊗ A)))) ≪≫ whiskerLeftIso (𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ A))) (topPairUnnest d.dual (d.dual ⊗ A) d.ev) ≪≫ (α_ _ _ _).symm) ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso ((𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ A))) ≫ (assocInv d.dual (d.dual ⊗ A) (d.dual ⊗ A))) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ (d.dual ⊗ A)) ⊗ₘ d.ev) (runitNat ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual)) d.ev) (runit (d.dual ⊗ (A ⊗ d.dual))) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (kR7Aux25 d M N P) ((𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ d.ev) ≫ runit (d.dual ⊗ (A ⊗ d.dual))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso ((((𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ A))) ≫ (assocInv d.dual (d.dual ⊗ A) (d.dual ⊗ A))) ≫ ((braid d.dual (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (d.dual ⊗ A) d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A))))) (tlWhisk d.dual (topPairUnnest A d.dual d.ev) ≪≫ tlComp₁₂ d.dual (Iso.refl ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)))) ≪≫ whiskerLeftIso (𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) (topPairUnnest d.dual (A ⊗ d.dual) d.ev) ≪≫ (α_ _ _ _).symm).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 49 of `kR7` is a cast (kit). -/
theorem kR7Step49_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step49 d M N P) := by
  unfold kR7Step49
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR7Brick49_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kR7Aux26 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 50 of `kR7` is a cast (kit). -/
theorem kR7Step50_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step50 d M N P) := by
  unfold kR7Step50
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR7Brick50_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (tlWhisk A (topPairUnnest d.dual d.dual d.ev) ≪≫ tlComp₁₂ A (Iso.refl ((assocInv d.dual d.dual (d.dual ⊗ A)) ≫ ((𝟙 (d.dual ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (d.dual ⊗ d.dual)))) ≪≫ whiskerLeftIso (𝟙 A ⊗ₘ (assocInv d.dual d.dual (d.dual ⊗ A))) (topPairUnnest A (d.dual ⊗ d.dual) d.ev) ≪≫ (α_ _ _ _).symm) ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso ((𝟙 A ⊗ₘ (assocInv d.dual d.dual (d.dual ⊗ A))) ≫ (assocInv A (d.dual ⊗ d.dual) (d.dual ⊗ A))) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ (d.dual ⊗ d.dual)) ⊗ₘ d.ev) (runitNat ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)) d.ev) (runit (d.dual ⊗ (A ⊗ d.dual))) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (kR7Aux27 d M N P) ((𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ d.ev) ≫ runit (d.dual ⊗ (A ⊗ d.dual))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso ((((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))) (tlWhisk d.dual (topPairUnnest A d.dual d.ev) ≪≫ tlComp₁₂ d.dual (Iso.refl ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)))) ≪≫ whiskerLeftIso (𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) (topPairUnnest d.dual (A ⊗ d.dual) d.ev) ≪≫ (α_ _ _ _).symm).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 52 of `kR7` is a cast (kit). -/
theorem kR7Step52_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step52 d M N P) := by
  unfold kR7Step52
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR7Brick52_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kR7Aux28 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 54 of `kR7` is a cast (kit). -/
theorem kR7Step54_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step54 d M N P) := by
  unfold kR7Step54
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 55 of `kR7` is a cast (kit). -/
theorem kR7Step55_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step55 d M N P) := by
  unfold kR7Step55
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 56 of `kR7` is a cast (kit). -/
theorem kR7Step56_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step56 d M N P) := by
  unfold kR7Step56
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 57 of `kR7` is a cast (kit). -/
theorem kR7Step57_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step57 d M N P) := by
  unfold kR7Step57
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 58 of `kR7` is a cast (kit). -/
theorem kR7Step58_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step58 d M N P) := by
  unfold kR7Step58
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 59 of `kR7` is a cast (kit). -/
theorem kR7Step59_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step59 d M N P) := by
  unfold kR7Step59
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR7Brick59_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kR7Aux29 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 61 of `kR7` is a cast (kit). -/
theorem kR7Step61_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step61 d M N P) := by
  unfold kR7Step61
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 62 of `kR7` is a cast (kit). -/
theorem kR7Step62_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step62 d M N P) := by
  unfold kR7Step62
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 63 of `kR7` is a cast (kit). -/
theorem kR7Step63_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step63 d M N P) := by
  unfold kR7Step63
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 64 of `kR7` is a cast (kit). -/
theorem kR7Step64_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step64 d M N P) := by
  unfold kR7Step64
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 65 of `kR7` is a cast (kit). -/
theorem kR7Step65_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step65 d M N P) := by
  unfold kR7Step65
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 66 of `kR7` is a cast (kit). -/
theorem kR7Step66_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR7Step66 d M N P) := by
  unfold kR7Step66
  kit_closure


end

end Lcj1s9NB25

end TwoDualizableData

end Cattrace
