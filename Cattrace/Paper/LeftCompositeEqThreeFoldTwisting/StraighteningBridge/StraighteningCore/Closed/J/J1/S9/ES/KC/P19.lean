import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.J.J1.S9.ES.KC.P18

/-!
# lcj1s9NB25: the cast facts of the κ-runs, part 19 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 1 of `kR3` is a cast (kit). -/
theorem kR3Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step1 d M N P) := by
  unfold kR3Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))))) (tlWhisk A ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))) ≪≫ (kR3Aux1 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))).symm ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR3` is a cast (kit). -/
theorem kR3Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step2 d M N P) := by
  unfold kR3Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR3` is a cast (kit). -/
theorem kR3Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step5 d M N P) := by
  unfold kR3Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR3` is a cast (kit). -/
theorem kR3Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step7 d M N P) := by
  unfold kR3Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR3` is a cast (kit). -/
theorem kR3Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step8 d M N P) := by
  unfold kR3Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR3` is a cast (kit). -/
theorem kR3Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step9 d M N P) := by
  unfold kR3Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR3` is a cast (kit). -/
theorem kR3Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step10 d M N P) := by
  unfold kR3Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR3` is a cast (kit). -/
theorem kR3Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step12 d M N P) := by
  unfold kR3Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual)) (tlWhisk d.dual (topInsertUnnest d.dual A d.evDual) ≪≫ tlComp₁₂ d.dual (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual (d.dual ⊗ A) d.evDual) (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (d.dual ⊗ A))) (α_ _ _ _)) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual))) ((𝟙 (d.dual ⊗ (d.dual ⊗ A)) ⊗ₘ d.evDual) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A))))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (A ⊗ d.dual))) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual)) d.evDual).symm ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ d.evDual) (kR3Aux2 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (tlWhisk d.dual (topInsertUnnest A d.dual d.evDual) ≪≫ tlComp₁₂ d.dual (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual (A ⊗ d.dual) d.evDual) (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (A ⊗ d.dual))) (α_ _ _ _)).symm ((((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (d.dual ⊗ A) d.dual (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR3` is a cast (kit). -/
theorem kR3Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step13 d M N P) := by
  unfold kR3Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)) (tlWhisk d.dual (topInsertUnnest A d.dual d.evDual) ≪≫ tlComp₁₂ d.dual (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual (A ⊗ d.dual) d.evDual) (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (A ⊗ d.dual))) (α_ _ _ _)) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) ((𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ d.evDual) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (A ⊗ (d.dual ⊗ d.dual))) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)) d.evDual).symm ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ (d.dual ⊗ d.dual)) ⊗ₘ d.evDual) (kR3Aux3 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (tlWhisk A (topInsertUnnest d.dual d.dual d.evDual) ≪≫ tlComp₁₂ A (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest A (d.dual ⊗ d.dual) d.evDual) (𝟙 A ⊗ₘ (assoc d.dual d.dual (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (A ⊗ (d.dual ⊗ d.dual))) (α_ _ _ _)).symm ((((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR3` is a cast (kit). -/
theorem kR3Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step14 d M N P) := by
  unfold kR3Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Aux4 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR3` is a cast (kit). -/
theorem kR3Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step15 d M N P) := by
  unfold kR3Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Aux5 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR3` is a cast (kit). -/
theorem kR3Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step16 d M N P) := by
  unfold kR3Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kR3` is a cast (kit). -/
theorem kR3Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step19 d M N P) := by
  unfold kR3Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (braid d.dual A) (topInsertUnnest A d.dual d.evDual) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality (braid d.dual A)) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) ≫ (assoc A d.dual (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ A)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.evDual).symm (assoc A d.dual (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) (kR3Aux7 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual A d.evDual).symm (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kR3` is a cast (kit). -/
theorem kR3Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step20 d M N P) := by
  unfold kR3Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual)) (tlWhisk d.dual (topInsertUnnest d.dual A d.evDual) ≪≫ tlComp₁₂ d.dual (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual (d.dual ⊗ A) d.evDual) (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (d.dual ⊗ A))) (α_ _ _ _)) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual))) ((𝟙 (d.dual ⊗ (d.dual ⊗ A)) ⊗ₘ d.evDual) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A))))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (A ⊗ d.dual))) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual)) d.evDual).symm ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ d.evDual) (kR3Aux8 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (tlWhisk d.dual (topInsertUnnest A d.dual d.evDual) ≪≫ tlComp₁₂ d.dual (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual (A ⊗ d.dual) d.evDual) (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (A ⊗ d.dual))) (α_ _ _ _)).symm ((((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (d.dual ⊗ A) d.dual (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR3` is a cast (kit). -/
theorem kR3Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step21 d M N P) := by
  unfold kR3Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Aux9 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kR3` is a cast (kit). -/
theorem kR3Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step22 d M N P) := by
  unfold kR3Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Aux10 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kR3` is a cast (kit). -/
theorem kR3Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step24 d M N P) := by
  unfold kR3Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kR3` is a cast (kit). -/
theorem kR3Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step25 d M N P) := by
  unfold kR3Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kR3` is a cast (kit). -/
theorem kR3Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step26 d M N P) := by
  unfold kR3Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR3` is a cast (kit). -/
theorem kR3Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step27 d M N P) := by
  unfold kR3Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kR3` is a cast (kit). -/
theorem kR3Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step29 d M N P) := by
  unfold kR3Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Aux11 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 31 of `kR3` is a cast (kit). -/
theorem kR3Step31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step31 d M N P) := by
  unfold kR3Step31
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Aux12 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 32 of `kR3` is a cast (kit). -/
theorem kR3Step32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step32 d M N P) := by
  unfold kR3Step32
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Aux13 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 33 of `kR3` is a cast (kit). -/
theorem kR3Step33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step33 d M N P) := by
  unfold kR3Step33
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Aux14 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 34 of `kR3` is a cast (kit). -/
theorem kR3Step34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step34 d M N P) := by
  unfold kR3Step34
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Aux15 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 35 of `kR3` is a cast (kit). -/
theorem kR3Step35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step35 d M N P) := by
  unfold kR3Step35
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Aux16 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 37 of `kR3` is a cast (kit). -/
theorem kR3Step37_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step37 d M N P) := by
  unfold kR3Step37
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick37_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Aux17 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 38 of `kR3` is a cast (kit). -/
theorem kR3Step38_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step38 d M N P) := by
  unfold kR3Step38
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick38_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Aux18 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 39 of `kR3` is a cast (kit). -/
theorem kR3Step39_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step39 d M N P) := by
  unfold kR3Step39
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick39_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Aux19 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 40 of `kR3` is a cast (kit). -/
theorem kR3Step40_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step40 d M N P) := by
  unfold kR3Step40
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick40_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Aux20 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 41 of `kR3` is a cast (kit). -/
theorem kR3Step41_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step41 d M N P) := by
  unfold kR3Step41
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick41_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))) ≪≫ (kR3Aux21 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, A)).symm)))).symm (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 42 of `kR3` is a cast (kit). -/
theorem kR3Step42_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step42 d M N P) := by
  unfold kR3Step42
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick42_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (d.dual ⊗ A) d.dual (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A))))) (tlWhisk d.dual (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, A)).symm))))) ≪≫ (kR3Aux22 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))).symm ((((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (d.dual ⊗ A) d.dual (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 43 of `kR3` is a cast (kit). -/
theorem kR3Step43_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step43 d M N P) := by
  unfold kR3Step43
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick43_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assocInv (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A)))))))) (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))) ≪≫ (kR3Aux23 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))).symm ((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assocInv (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 44 of `kR3` is a cast (kit). -/
theorem kR3Step44_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step44 d M N P) := by
  unfold kR3Step44
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick44_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((assocInv (d.dual ⊗ A) d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) (tlWhisk d.dual (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))))) ≪≫ (kR3Aux24 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))))).symm ((assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((assocInv (d.dual ⊗ A) d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 45 of `kR3` is a cast (kit). -/
theorem kR3Step45_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step45 d M N P) := by
  unfold kR3Step45
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 46 of `kR3` is a cast (kit). -/
theorem kR3Step46_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step46 d M N P) := by
  unfold kR3Step46
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 48 of `kR3` is a cast (kit). -/
theorem kR3Step48_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step48 d M N P) := by
  unfold kR3Step48
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick48_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (kR3Aux25 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 50 of `kR3` is a cast (kit). -/
theorem kR3Step50_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step50 d M N P) := by
  unfold kR3Step50
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 51 of `kR3` is a cast (kit). -/
theorem kR3Step51_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step51 d M N P) := by
  unfold kR3Step51
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 52 of `kR3` is a cast (kit). -/
theorem kR3Step52_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step52 d M N P) := by
  unfold kR3Step52
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick52_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (tlWhisk d.dual (topPairUnnest d.dual A d.ev) ≪≫ tlComp₁₂ d.dual (Iso.refl ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) ≫ runit (d.dual ⊗ A)))) ≪≫ whiskerLeftIso (𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ A))) (topPairUnnest d.dual (d.dual ⊗ A) d.ev) ≪≫ (α_ _ _ _).symm) ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso ((𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ A))) ≫ (assocInv d.dual (d.dual ⊗ A) (d.dual ⊗ A))) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ (d.dual ⊗ A)) ⊗ₘ d.ev) (runitNat ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual)) d.ev) (runit (d.dual ⊗ (A ⊗ d.dual))) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (kR3Aux26 d M N P) ((𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ d.ev) ≫ runit (d.dual ⊗ (A ⊗ d.dual))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso ((((𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ A))) ≫ (assocInv d.dual (d.dual ⊗ A) (d.dual ⊗ A))) ≫ ((braid d.dual (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (d.dual ⊗ A) d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A))))) (tlWhisk d.dual (topPairUnnest A d.dual d.ev) ≪≫ tlComp₁₂ d.dual (Iso.refl ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)))) ≪≫ whiskerLeftIso (𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) (topPairUnnest d.dual (A ⊗ d.dual) d.ev) ≪≫ (α_ _ _ _).symm).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 53 of `kR3` is a cast (kit). -/
theorem kR3Step53_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step53 d M N P) := by
  unfold kR3Step53
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick53_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kR3Aux27 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 54 of `kR3` is a cast (kit). -/
theorem kR3Step54_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step54 d M N P) := by
  unfold kR3Step54
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick54_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (tlWhisk A (topPairUnnest d.dual d.dual d.ev) ≪≫ tlComp₁₂ A (Iso.refl ((assocInv d.dual d.dual (d.dual ⊗ A)) ≫ ((𝟙 (d.dual ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (d.dual ⊗ d.dual)))) ≪≫ whiskerLeftIso (𝟙 A ⊗ₘ (assocInv d.dual d.dual (d.dual ⊗ A))) (topPairUnnest A (d.dual ⊗ d.dual) d.ev) ≪≫ (α_ _ _ _).symm) ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso ((𝟙 A ⊗ₘ (assocInv d.dual d.dual (d.dual ⊗ A))) ≫ (assocInv A (d.dual ⊗ d.dual) (d.dual ⊗ A))) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ (d.dual ⊗ d.dual)) ⊗ₘ d.ev) (runitNat ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)) d.ev) (runit (d.dual ⊗ (A ⊗ d.dual))) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (kR3Aux28 d M N P) ((𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ d.ev) ≫ runit (d.dual ⊗ (A ⊗ d.dual))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso ((((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))) (tlWhisk d.dual (topPairUnnest A d.dual d.ev) ≪≫ tlComp₁₂ d.dual (Iso.refl ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)))) ≪≫ whiskerLeftIso (𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) (topPairUnnest d.dual (A ⊗ d.dual) d.ev) ≪≫ (α_ _ _ _).symm).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 56 of `kR3` is a cast (kit). -/
theorem kR3Step56_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step56 d M N P) := by
  unfold kR3Step56
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick56_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kR3Aux29 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 58 of `kR3` is a cast (kit). -/
theorem kR3Step58_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step58 d M N P) := by
  unfold kR3Step58
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 59 of `kR3` is a cast (kit). -/
theorem kR3Step59_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step59 d M N P) := by
  unfold kR3Step59
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 60 of `kR3` is a cast (kit). -/
theorem kR3Step60_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step60 d M N P) := by
  unfold kR3Step60
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 61 of `kR3` is a cast (kit). -/
theorem kR3Step61_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step61 d M N P) := by
  unfold kR3Step61
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 62 of `kR3` is a cast (kit). -/
theorem kR3Step62_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step62 d M N P) := by
  unfold kR3Step62
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 63 of `kR3` is a cast (kit). -/
theorem kR3Step63_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step63 d M N P) := by
  unfold kR3Step63
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick63_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kR3Aux30 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 65 of `kR3` is a cast (kit). -/
theorem kR3Step65_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step65 d M N P) := by
  unfold kR3Step65
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 66 of `kR3` is a cast (kit). -/
theorem kR3Step66_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step66 d M N P) := by
  unfold kR3Step66
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 67 of `kR3` is a cast (kit). -/
theorem kR3Step67_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step67 d M N P) := by
  unfold kR3Step67
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 68 of `kR3` is a cast (kit). -/
theorem kR3Step68_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step68 d M N P) := by
  unfold kR3Step68
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 69 of `kR3` is a cast (kit). -/
theorem kR3Step69_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step69 d M N P) := by
  unfold kR3Step69
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 70 of `kR3` is a cast (kit). -/
theorem kR3Step70_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kR3Step70 d M N P) := by
  unfold kR3Step70
  kit_closure


end

end Lcj1s9NB25

end TwoDualizableData

end Cattrace
