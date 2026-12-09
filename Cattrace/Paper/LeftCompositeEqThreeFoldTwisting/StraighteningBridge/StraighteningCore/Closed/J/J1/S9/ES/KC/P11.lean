import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.J.J1.S9.ES.KC.P10

/-!
# lcj1s9NB25: the cast facts of the κ-runs, part 11 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 1 of `kL10` is a cast (kit). -/
theorem kL10Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step1 d M N P) := by
  unfold kL10Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL10` is a cast (kit). -/
theorem kL10Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step2 d M N P) := by
  unfold kL10Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL10` is a cast (kit). -/
theorem kL10Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step3 d M N P) := by
  unfold kL10Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL10` is a cast (kit). -/
theorem kL10Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step5 d M N P) := by
  unfold kL10Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL10` is a cast (kit). -/
theorem kL10Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step7 d M N P) := by
  unfold kL10Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL10Brick7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual)) (tlWhisk d.dual (topInsertUnnest d.dual A d.evDual) ≪≫ tlComp₁₂ d.dual (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual (d.dual ⊗ A) d.evDual) (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (d.dual ⊗ A))) (α_ _ _ _)) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual))) ((𝟙 (d.dual ⊗ (d.dual ⊗ A)) ⊗ₘ d.evDual) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A))))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (A ⊗ d.dual))) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual)) d.evDual).symm ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ d.evDual) (kL10Aux1 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (tlWhisk d.dual (topInsertUnnest A d.dual d.evDual) ≪≫ tlComp₁₂ d.dual (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual (A ⊗ d.dual) d.evDual) (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (A ⊗ d.dual))) (α_ _ _ _)).symm ((((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (d.dual ⊗ A) d.dual (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL10` is a cast (kit). -/
theorem kL10Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step8 d M N P) := by
  unfold kL10Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL10Brick8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)) (tlWhisk d.dual (topInsertUnnest A d.dual d.evDual) ≪≫ tlComp₁₂ d.dual (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual (A ⊗ d.dual) d.evDual) (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (A ⊗ d.dual))) (α_ _ _ _)) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) ((𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ d.evDual) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (A ⊗ (d.dual ⊗ d.dual))) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)) d.evDual).symm ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ (d.dual ⊗ d.dual)) ⊗ₘ d.evDual) (kL10Aux2 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (tlWhisk A (topInsertUnnest d.dual d.dual d.evDual) ≪≫ tlComp₁₂ A (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest A (d.dual ⊗ d.dual) d.evDual) (𝟙 A ⊗ₘ (assoc d.dual d.dual (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (A ⊗ (d.dual ⊗ d.dual))) (α_ _ _ _)).symm ((((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kL10` is a cast (kit). -/
theorem kL10Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step9 d M N P) := by
  unfold kL10Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL10Brick9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL10Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kL10` is a cast (kit). -/
theorem kL10Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step10 d M N P) := by
  unfold kL10Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL10Brick10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL10Aux4 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kL10` is a cast (kit). -/
theorem kL10Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step11 d M N P) := by
  unfold kL10Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL10Brick11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL10Aux5 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kL10` is a cast (kit). -/
theorem kL10Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step14 d M N P) := by
  unfold kL10Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL10Brick14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (braid d.dual A) (topInsertUnnest A d.dual d.evDual) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality (braid d.dual A)) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) ≫ (assoc A d.dual (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ A)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.evDual).symm (assoc A d.dual (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) (kL10Aux6 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual A d.evDual).symm (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kL10` is a cast (kit). -/
theorem kL10Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step15 d M N P) := by
  unfold kL10Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL10Brick15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual)) (tlWhisk d.dual (topInsertUnnest d.dual A d.evDual) ≪≫ tlComp₁₂ d.dual (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual (d.dual ⊗ A) d.evDual) (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (d.dual ⊗ A))) (α_ _ _ _)) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual))) ((𝟙 (d.dual ⊗ (d.dual ⊗ A)) ⊗ₘ d.evDual) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A))))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (A ⊗ d.dual))) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual)) d.evDual).symm ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ d.evDual) (kL10Aux7 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (tlWhisk d.dual (topInsertUnnest A d.dual d.evDual) ≪≫ tlComp₁₂ d.dual (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual (A ⊗ d.dual) d.evDual) (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (A ⊗ d.dual))) (α_ _ _ _)).symm ((((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (d.dual ⊗ A) d.dual (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kL10` is a cast (kit). -/
theorem kL10Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step16 d M N P) := by
  unfold kL10Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL10Brick16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL10Aux8 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kL10` is a cast (kit). -/
theorem kL10Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step17 d M N P) := by
  unfold kL10Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL10Brick17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL10Aux9 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kL10` is a cast (kit). -/
theorem kL10Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step19 d M N P) := by
  unfold kL10Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kL10` is a cast (kit). -/
theorem kL10Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step20 d M N P) := by
  unfold kL10Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kL10` is a cast (kit). -/
theorem kL10Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step21 d M N P) := by
  unfold kL10Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kL10` is a cast (kit). -/
theorem kL10Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step22 d M N P) := by
  unfold kL10Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kL10` is a cast (kit). -/
theorem kL10Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step24 d M N P) := by
  unfold kL10Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL10Brick24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL10Aux10 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kL10` is a cast (kit). -/
theorem kL10Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step26 d M N P) := by
  unfold kL10Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL10Brick26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL10Aux11 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kL10` is a cast (kit). -/
theorem kL10Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step27 d M N P) := by
  unfold kL10Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL10Brick27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL10Aux12 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kL10` is a cast (kit). -/
theorem kL10Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step28 d M N P) := by
  unfold kL10Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL10Brick28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL10Aux13 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kL10` is a cast (kit). -/
theorem kL10Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step29 d M N P) := by
  unfold kL10Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL10Brick29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL10Aux14 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 30 of `kL10` is a cast (kit). -/
theorem kL10Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step30 d M N P) := by
  unfold kL10Step30
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL10Brick30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL10Aux15 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 32 of `kL10` is a cast (kit). -/
theorem kL10Step32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step32 d M N P) := by
  unfold kL10Step32
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL10Brick32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL10Aux16 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 33 of `kL10` is a cast (kit). -/
theorem kL10Step33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step33 d M N P) := by
  unfold kL10Step33
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL10Brick33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL10Aux17 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 34 of `kL10` is a cast (kit). -/
theorem kL10Step34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step34 d M N P) := by
  unfold kL10Step34
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL10Brick34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL10Aux18 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 35 of `kL10` is a cast (kit). -/
theorem kL10Step35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step35 d M N P) := by
  unfold kL10Step35
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL10Brick35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL10Aux19 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 36 of `kL10` is a cast (kit). -/
theorem kL10Step36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step36 d M N P) := by
  unfold kL10Step36
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL10Brick36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))) ≪≫ (kL10Aux20 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, A)).symm)))).symm (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 37 of `kL10` is a cast (kit). -/
theorem kL10Step37_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step37 d M N P) := by
  unfold kL10Step37
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL10Brick37_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (d.dual ⊗ A) d.dual (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A))))) (tlWhisk d.dual (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, A)).symm))))) ≪≫ (kL10Aux21 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))).symm ((((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (d.dual ⊗ A) d.dual (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 38 of `kL10` is a cast (kit). -/
theorem kL10Step38_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step38 d M N P) := by
  unfold kL10Step38
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL10Brick38_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assocInv (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A)))))))) (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))) ≪≫ (kL10Aux22 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))).symm ((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assocInv (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 39 of `kL10` is a cast (kit). -/
theorem kL10Step39_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step39 d M N P) := by
  unfold kL10Step39
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL10Brick39_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((assocInv (d.dual ⊗ A) d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) (tlWhisk d.dual (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))))) ≪≫ (kL10Aux23 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))))).symm ((assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((assocInv (d.dual ⊗ A) d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 40 of `kL10` is a cast (kit). -/
theorem kL10Step40_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step40 d M N P) := by
  unfold kL10Step40
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 41 of `kL10` is a cast (kit). -/
theorem kL10Step41_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step41 d M N P) := by
  unfold kL10Step41
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 43 of `kL10` is a cast (kit). -/
theorem kL10Step43_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step43 d M N P) := by
  unfold kL10Step43
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL10Brick43_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (kL10Aux24 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 45 of `kL10` is a cast (kit). -/
theorem kL10Step45_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step45 d M N P) := by
  unfold kL10Step45
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 46 of `kL10` is a cast (kit). -/
theorem kL10Step46_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step46 d M N P) := by
  unfold kL10Step46
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 47 of `kL10` is a cast (kit). -/
theorem kL10Step47_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step47 d M N P) := by
  unfold kL10Step47
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL10Brick47_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (tlWhisk d.dual (topPairUnnest d.dual A d.ev) ≪≫ tlComp₁₂ d.dual (Iso.refl ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) ≫ runit (d.dual ⊗ A)))) ≪≫ whiskerLeftIso (𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ A))) (topPairUnnest d.dual (d.dual ⊗ A) d.ev) ≪≫ (α_ _ _ _).symm) ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso ((𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ A))) ≫ (assocInv d.dual (d.dual ⊗ A) (d.dual ⊗ A))) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ (d.dual ⊗ A)) ⊗ₘ d.ev) (runitNat ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual)) d.ev) (runit (d.dual ⊗ (A ⊗ d.dual))) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (kL10Aux25 d M N P) ((𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ d.ev) ≫ runit (d.dual ⊗ (A ⊗ d.dual))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso ((((𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ A))) ≫ (assocInv d.dual (d.dual ⊗ A) (d.dual ⊗ A))) ≫ ((braid d.dual (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (d.dual ⊗ A) d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A))))) (tlWhisk d.dual (topPairUnnest A d.dual d.ev) ≪≫ tlComp₁₂ d.dual (Iso.refl ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)))) ≪≫ whiskerLeftIso (𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) (topPairUnnest d.dual (A ⊗ d.dual) d.ev) ≪≫ (α_ _ _ _).symm).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 48 of `kL10` is a cast (kit). -/
theorem kL10Step48_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step48 d M N P) := by
  unfold kL10Step48
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL10Brick48_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kL10Aux26 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 49 of `kL10` is a cast (kit). -/
theorem kL10Step49_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step49 d M N P) := by
  unfold kL10Step49
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL10Brick49_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (tlWhisk A (topPairUnnest d.dual d.dual d.ev) ≪≫ tlComp₁₂ A (Iso.refl ((assocInv d.dual d.dual (d.dual ⊗ A)) ≫ ((𝟙 (d.dual ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (d.dual ⊗ d.dual)))) ≪≫ whiskerLeftIso (𝟙 A ⊗ₘ (assocInv d.dual d.dual (d.dual ⊗ A))) (topPairUnnest A (d.dual ⊗ d.dual) d.ev) ≪≫ (α_ _ _ _).symm) ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso ((𝟙 A ⊗ₘ (assocInv d.dual d.dual (d.dual ⊗ A))) ≫ (assocInv A (d.dual ⊗ d.dual) (d.dual ⊗ A))) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ (d.dual ⊗ d.dual)) ⊗ₘ d.ev) (runitNat ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)) d.ev) (runit (d.dual ⊗ (A ⊗ d.dual))) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (kL10Aux27 d M N P) ((𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ d.ev) ≫ runit (d.dual ⊗ (A ⊗ d.dual))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso ((((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))) (tlWhisk d.dual (topPairUnnest A d.dual d.ev) ≪≫ tlComp₁₂ d.dual (Iso.refl ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)))) ≪≫ whiskerLeftIso (𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) (topPairUnnest d.dual (A ⊗ d.dual) d.ev) ≪≫ (α_ _ _ _).symm).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 51 of `kL10` is a cast (kit). -/
theorem kL10Step51_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step51 d M N P) := by
  unfold kL10Step51
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL10Brick51_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kL10Aux28 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 53 of `kL10` is a cast (kit). -/
theorem kL10Step53_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step53 d M N P) := by
  unfold kL10Step53
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 54 of `kL10` is a cast (kit). -/
theorem kL10Step54_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step54 d M N P) := by
  unfold kL10Step54
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 55 of `kL10` is a cast (kit). -/
theorem kL10Step55_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step55 d M N P) := by
  unfold kL10Step55
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 56 of `kL10` is a cast (kit). -/
theorem kL10Step56_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step56 d M N P) := by
  unfold kL10Step56
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 57 of `kL10` is a cast (kit). -/
theorem kL10Step57_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step57 d M N P) := by
  unfold kL10Step57
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 58 of `kL10` is a cast (kit). -/
theorem kL10Step58_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step58 d M N P) := by
  unfold kL10Step58
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL10Brick58_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kL10Aux29 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 60 of `kL10` is a cast (kit). -/
theorem kL10Step60_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step60 d M N P) := by
  unfold kL10Step60
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 61 of `kL10` is a cast (kit). -/
theorem kL10Step61_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step61 d M N P) := by
  unfold kL10Step61
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 62 of `kL10` is a cast (kit). -/
theorem kL10Step62_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step62 d M N P) := by
  unfold kL10Step62
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 63 of `kL10` is a cast (kit). -/
theorem kL10Step63_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step63 d M N P) := by
  unfold kL10Step63
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 64 of `kL10` is a cast (kit). -/
theorem kL10Step64_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step64 d M N P) := by
  unfold kL10Step64
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 65 of `kL10` is a cast (kit). -/
theorem kL10Step65_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL10Step65 d M N P) := by
  unfold kL10Step65
  kit_closure


end

end Lcj1s9NB25

end TwoDualizableData

end Cattrace
