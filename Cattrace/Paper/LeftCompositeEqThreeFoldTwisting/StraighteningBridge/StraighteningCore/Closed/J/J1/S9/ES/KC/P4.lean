import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.J.J1.S9.ES.KC.P3

/-!
# lcj1s9NB25: the cast facts of the κ-runs, part 4 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 1 of `kL3` is a cast (kit). -/
theorem kL3Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step1 d M N P) := by
  unfold kL3Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL3` is a cast (kit). -/
theorem kL3Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step2 d M N P) := by
  unfold kL3Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL3` is a cast (kit). -/
theorem kL3Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step3 d M N P) := by
  unfold kL3Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL3` is a cast (kit). -/
theorem kL3Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step4 d M N P) := by
  unfold kL3Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual))))))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm))))) ≪≫ (kL3Aux3 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm))))).symm ((assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL3` is a cast (kit). -/
theorem kL3Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step5 d M N P) := by
  unfold kL3Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))))) (tlWhisk A ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))) ≪≫ (kL3Aux4 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))).symm ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL3` is a cast (kit). -/
theorem kL3Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step6 d M N P) := by
  unfold kL3Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL3` is a cast (kit). -/
theorem kL3Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step8 d M N P) := by
  unfold kL3Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kL3` is a cast (kit). -/
theorem kL3Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step9 d M N P) := by
  unfold kL3Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kL3` is a cast (kit). -/
theorem kL3Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step10 d M N P) := by
  unfold kL3Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kL3` is a cast (kit). -/
theorem kL3Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step12 d M N P) := by
  unfold kL3Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kL3` is a cast (kit). -/
theorem kL3Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step14 d M N P) := by
  unfold kL3Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual)) (tlWhisk d.dual (topInsertUnnest d.dual A d.evDual) ≪≫ tlComp₁₂ d.dual (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual (d.dual ⊗ A) d.evDual) (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (d.dual ⊗ A))) (α_ _ _ _)) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual))) ((𝟙 (d.dual ⊗ (d.dual ⊗ A)) ⊗ₘ d.evDual) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A))))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (A ⊗ d.dual))) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual)) d.evDual).symm ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ d.evDual) (kL3Aux5 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (tlWhisk d.dual (topInsertUnnest A d.dual d.evDual) ≪≫ tlComp₁₂ d.dual (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual (A ⊗ d.dual) d.evDual) (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (A ⊗ d.dual))) (α_ _ _ _)).symm ((((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (d.dual ⊗ A) d.dual (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kL3` is a cast (kit). -/
theorem kL3Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step15 d M N P) := by
  unfold kL3Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)) (tlWhisk d.dual (topInsertUnnest A d.dual d.evDual) ≪≫ tlComp₁₂ d.dual (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual (A ⊗ d.dual) d.evDual) (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (A ⊗ d.dual))) (α_ _ _ _)) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) ((𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ d.evDual) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (A ⊗ (d.dual ⊗ d.dual))) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)) d.evDual).symm ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ (d.dual ⊗ d.dual)) ⊗ₘ d.evDual) (kL3Aux6 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (tlWhisk A (topInsertUnnest d.dual d.dual d.evDual) ≪≫ tlComp₁₂ A (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest A (d.dual ⊗ d.dual) d.evDual) (𝟙 A ⊗ₘ (assoc d.dual d.dual (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (A ⊗ (d.dual ⊗ d.dual))) (α_ _ _ _)).symm ((((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kL3` is a cast (kit). -/
theorem kL3Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step16 d M N P) := by
  unfold kL3Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Aux7 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kL3` is a cast (kit). -/
theorem kL3Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step17 d M N P) := by
  unfold kL3Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Aux8 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kL3` is a cast (kit). -/
theorem kL3Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step18 d M N P) := by
  unfold kL3Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Aux9 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kL3` is a cast (kit). -/
theorem kL3Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step21 d M N P) := by
  unfold kL3Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (braid d.dual A) (topInsertUnnest A d.dual d.evDual) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality (braid d.dual A)) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) ≫ (assoc A d.dual (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ A)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.evDual).symm (assoc A d.dual (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) (kL3Aux10 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual A d.evDual).symm (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kL3` is a cast (kit). -/
theorem kL3Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step22 d M N P) := by
  unfold kL3Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual)) (tlWhisk d.dual (topInsertUnnest d.dual A d.evDual) ≪≫ tlComp₁₂ d.dual (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual (d.dual ⊗ A) d.evDual) (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (d.dual ⊗ A))) (α_ _ _ _)) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual))) ((𝟙 (d.dual ⊗ (d.dual ⊗ A)) ⊗ₘ d.evDual) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A))))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (A ⊗ d.dual))) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual)) d.evDual).symm ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ d.evDual) (kL3Aux11 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (tlWhisk d.dual (topInsertUnnest A d.dual d.evDual) ≪≫ tlComp₁₂ d.dual (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual (A ⊗ d.dual) d.evDual) (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (A ⊗ d.dual))) (α_ _ _ _)).symm ((((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (d.dual ⊗ A) d.dual (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kL3` is a cast (kit). -/
theorem kL3Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step23 d M N P) := by
  unfold kL3Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Aux12 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kL3` is a cast (kit). -/
theorem kL3Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step24 d M N P) := by
  unfold kL3Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Aux13 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kL3` is a cast (kit). -/
theorem kL3Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step26 d M N P) := by
  unfold kL3Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kL3` is a cast (kit). -/
theorem kL3Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step27 d M N P) := by
  unfold kL3Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kL3` is a cast (kit). -/
theorem kL3Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step28 d M N P) := by
  unfold kL3Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kL3` is a cast (kit). -/
theorem kL3Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step29 d M N P) := by
  unfold kL3Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 31 of `kL3` is a cast (kit). -/
theorem kL3Step31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step31 d M N P) := by
  unfold kL3Step31
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Aux14 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 33 of `kL3` is a cast (kit). -/
theorem kL3Step33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step33 d M N P) := by
  unfold kL3Step33
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Aux15 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 34 of `kL3` is a cast (kit). -/
theorem kL3Step34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step34 d M N P) := by
  unfold kL3Step34
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Aux16 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 35 of `kL3` is a cast (kit). -/
theorem kL3Step35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step35 d M N P) := by
  unfold kL3Step35
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Aux17 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 36 of `kL3` is a cast (kit). -/
theorem kL3Step36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step36 d M N P) := by
  unfold kL3Step36
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Aux18 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 37 of `kL3` is a cast (kit). -/
theorem kL3Step37_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step37 d M N P) := by
  unfold kL3Step37
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick37_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Aux19 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 39 of `kL3` is a cast (kit). -/
theorem kL3Step39_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step39 d M N P) := by
  unfold kL3Step39
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick39_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Aux20 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 40 of `kL3` is a cast (kit). -/
theorem kL3Step40_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step40 d M N P) := by
  unfold kL3Step40
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick40_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Aux21 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 41 of `kL3` is a cast (kit). -/
theorem kL3Step41_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step41 d M N P) := by
  unfold kL3Step41
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick41_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Aux22 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 42 of `kL3` is a cast (kit). -/
theorem kL3Step42_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step42 d M N P) := by
  unfold kL3Step42
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick42_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Aux23 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 43 of `kL3` is a cast (kit). -/
theorem kL3Step43_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step43 d M N P) := by
  unfold kL3Step43
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick43_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))) ≪≫ (kL3Aux24 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, A)).symm)))).symm (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 44 of `kL3` is a cast (kit). -/
theorem kL3Step44_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step44 d M N P) := by
  unfold kL3Step44
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick44_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (d.dual ⊗ A) d.dual (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A))))) (tlWhisk d.dual (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, A)).symm))))) ≪≫ (kL3Aux25 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))).symm ((((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (d.dual ⊗ A) d.dual (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 45 of `kL3` is a cast (kit). -/
theorem kL3Step45_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step45 d M N P) := by
  unfold kL3Step45
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick45_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assocInv (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A)))))))) (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))) ≪≫ (kL3Aux26 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))).symm ((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assocInv (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 46 of `kL3` is a cast (kit). -/
theorem kL3Step46_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step46 d M N P) := by
  unfold kL3Step46
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick46_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((assocInv (d.dual ⊗ A) d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) (tlWhisk d.dual (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))))) ≪≫ (kL3Aux27 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))))).symm ((assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((assocInv (d.dual ⊗ A) d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 47 of `kL3` is a cast (kit). -/
theorem kL3Step47_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step47 d M N P) := by
  unfold kL3Step47
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 48 of `kL3` is a cast (kit). -/
theorem kL3Step48_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step48 d M N P) := by
  unfold kL3Step48
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 50 of `kL3` is a cast (kit). -/
theorem kL3Step50_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step50 d M N P) := by
  unfold kL3Step50
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick50_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (kL3Aux28 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 52 of `kL3` is a cast (kit). -/
theorem kL3Step52_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step52 d M N P) := by
  unfold kL3Step52
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 53 of `kL3` is a cast (kit). -/
theorem kL3Step53_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step53 d M N P) := by
  unfold kL3Step53
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 54 of `kL3` is a cast (kit). -/
theorem kL3Step54_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step54 d M N P) := by
  unfold kL3Step54
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick54_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (tlWhisk d.dual (topPairUnnest d.dual A d.ev) ≪≫ tlComp₁₂ d.dual (Iso.refl ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) ≫ runit (d.dual ⊗ A)))) ≪≫ whiskerLeftIso (𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ A))) (topPairUnnest d.dual (d.dual ⊗ A) d.ev) ≪≫ (α_ _ _ _).symm) ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso ((𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ A))) ≫ (assocInv d.dual (d.dual ⊗ A) (d.dual ⊗ A))) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ (d.dual ⊗ A)) ⊗ₘ d.ev) (runitNat ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual)) d.ev) (runit (d.dual ⊗ (A ⊗ d.dual))) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (kL3Aux29 d M N P) ((𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ d.ev) ≫ runit (d.dual ⊗ (A ⊗ d.dual))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso ((((𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ A))) ≫ (assocInv d.dual (d.dual ⊗ A) (d.dual ⊗ A))) ≫ ((braid d.dual (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (d.dual ⊗ A) d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A))))) (tlWhisk d.dual (topPairUnnest A d.dual d.ev) ≪≫ tlComp₁₂ d.dual (Iso.refl ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)))) ≪≫ whiskerLeftIso (𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) (topPairUnnest d.dual (A ⊗ d.dual) d.ev) ≪≫ (α_ _ _ _).symm).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 55 of `kL3` is a cast (kit). -/
theorem kL3Step55_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step55 d M N P) := by
  unfold kL3Step55
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick55_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kL3Aux30 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 56 of `kL3` is a cast (kit). -/
theorem kL3Step56_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step56 d M N P) := by
  unfold kL3Step56
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick56_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (tlWhisk A (topPairUnnest d.dual d.dual d.ev) ≪≫ tlComp₁₂ A (Iso.refl ((assocInv d.dual d.dual (d.dual ⊗ A)) ≫ ((𝟙 (d.dual ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (d.dual ⊗ d.dual)))) ≪≫ whiskerLeftIso (𝟙 A ⊗ₘ (assocInv d.dual d.dual (d.dual ⊗ A))) (topPairUnnest A (d.dual ⊗ d.dual) d.ev) ≪≫ (α_ _ _ _).symm) ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso ((𝟙 A ⊗ₘ (assocInv d.dual d.dual (d.dual ⊗ A))) ≫ (assocInv A (d.dual ⊗ d.dual) (d.dual ⊗ A))) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ (d.dual ⊗ d.dual)) ⊗ₘ d.ev) (runitNat ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)) d.ev) (runit (d.dual ⊗ (A ⊗ d.dual))) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (kL3Aux31 d M N P) ((𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ d.ev) ≫ runit (d.dual ⊗ (A ⊗ d.dual))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso ((((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))) (tlWhisk d.dual (topPairUnnest A d.dual d.ev) ≪≫ tlComp₁₂ d.dual (Iso.refl ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)))) ≪≫ whiskerLeftIso (𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) (topPairUnnest d.dual (A ⊗ d.dual) d.ev) ≪≫ (α_ _ _ _).symm).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 58 of `kL3` is a cast (kit). -/
theorem kL3Step58_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step58 d M N P) := by
  unfold kL3Step58
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick58_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kL3Aux32 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 60 of `kL3` is a cast (kit). -/
theorem kL3Step60_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step60 d M N P) := by
  unfold kL3Step60
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 61 of `kL3` is a cast (kit). -/
theorem kL3Step61_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step61 d M N P) := by
  unfold kL3Step61
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 62 of `kL3` is a cast (kit). -/
theorem kL3Step62_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step62 d M N P) := by
  unfold kL3Step62
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 63 of `kL3` is a cast (kit). -/
theorem kL3Step63_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step63 d M N P) := by
  unfold kL3Step63
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 64 of `kL3` is a cast (kit). -/
theorem kL3Step64_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step64 d M N P) := by
  unfold kL3Step64
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 65 of `kL3` is a cast (kit). -/
theorem kL3Step65_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step65 d M N P) := by
  unfold kL3Step65
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick65_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kL3Aux33 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 67 of `kL3` is a cast (kit). -/
theorem kL3Step67_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step67 d M N P) := by
  unfold kL3Step67
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 68 of `kL3` is a cast (kit). -/
theorem kL3Step68_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step68 d M N P) := by
  unfold kL3Step68
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 69 of `kL3` is a cast (kit). -/
theorem kL3Step69_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step69 d M N P) := by
  unfold kL3Step69
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 70 of `kL3` is a cast (kit). -/
theorem kL3Step70_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step70 d M N P) := by
  unfold kL3Step70
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 71 of `kL3` is a cast (kit). -/
theorem kL3Step71_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step71 d M N P) := by
  unfold kL3Step71
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 72 of `kL3` is a cast (kit). -/
theorem kL3Step72_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL3Step72 d M N P) := by
  unfold kL3Step72
  kit_closure


end

end Lcj1s9NB25

end TwoDualizableData

end Cattrace
