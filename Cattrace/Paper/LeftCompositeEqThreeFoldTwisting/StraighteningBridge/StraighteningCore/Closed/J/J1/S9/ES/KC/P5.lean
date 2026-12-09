import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.J.J1.S9.ES.KC.P4

/-!
# lcj1s9NB25: the cast facts of the κ-runs, part 5 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 1 of `kL4` is a cast (kit). -/
theorem kL4Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step1 d M N P) := by
  unfold kL4Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kL4Aux1 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, d.dual)).symm))).symm ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL4` is a cast (kit). -/
theorem kL4Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step2 d M N P) := by
  unfold kL4Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))))) (tlWhisk A ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, d.dual)).symm)))) ≪≫ (kL4Aux2 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))).symm ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL4` is a cast (kit). -/
theorem kL4Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step3 d M N P) := by
  unfold kL4Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual))))))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm))))) ≪≫ (kL4Aux3 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm))))).symm ((assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL4` is a cast (kit). -/
theorem kL4Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step4 d M N P) := by
  unfold kL4Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))))) (tlWhisk A ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))) ≪≫ (kL4Aux4 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))).symm ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL4` is a cast (kit). -/
theorem kL4Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step5 d M N P) := by
  unfold kL4Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL4` is a cast (kit). -/
theorem kL4Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step7 d M N P) := by
  unfold kL4Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL4` is a cast (kit). -/
theorem kL4Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step8 d M N P) := by
  unfold kL4Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kL4` is a cast (kit). -/
theorem kL4Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step9 d M N P) := by
  unfold kL4Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kL4` is a cast (kit). -/
theorem kL4Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step11 d M N P) := by
  unfold kL4Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kL4` is a cast (kit). -/
theorem kL4Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step13 d M N P) := by
  unfold kL4Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual)) (tlWhisk d.dual (topInsertUnnest d.dual A d.evDual) ≪≫ tlComp₁₂ d.dual (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual (d.dual ⊗ A) d.evDual) (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (d.dual ⊗ A))) (α_ _ _ _)) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual))) ((𝟙 (d.dual ⊗ (d.dual ⊗ A)) ⊗ₘ d.evDual) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A))))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (A ⊗ d.dual))) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual)) d.evDual).symm ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ d.evDual) (kL4Aux5 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (tlWhisk d.dual (topInsertUnnest A d.dual d.evDual) ≪≫ tlComp₁₂ d.dual (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual (A ⊗ d.dual) d.evDual) (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (A ⊗ d.dual))) (α_ _ _ _)).symm ((((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (d.dual ⊗ A) d.dual (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kL4` is a cast (kit). -/
theorem kL4Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step14 d M N P) := by
  unfold kL4Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)) (tlWhisk d.dual (topInsertUnnest A d.dual d.evDual) ≪≫ tlComp₁₂ d.dual (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual (A ⊗ d.dual) d.evDual) (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (A ⊗ d.dual))) (α_ _ _ _)) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) ((𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ d.evDual) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (A ⊗ (d.dual ⊗ d.dual))) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)) d.evDual).symm ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ (d.dual ⊗ d.dual)) ⊗ₘ d.evDual) (kL4Aux6 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (tlWhisk A (topInsertUnnest d.dual d.dual d.evDual) ≪≫ tlComp₁₂ A (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest A (d.dual ⊗ d.dual) d.evDual) (𝟙 A ⊗ₘ (assoc d.dual d.dual (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (A ⊗ (d.dual ⊗ d.dual))) (α_ _ _ _)).symm ((((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kL4` is a cast (kit). -/
theorem kL4Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step15 d M N P) := by
  unfold kL4Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL4Aux7 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kL4` is a cast (kit). -/
theorem kL4Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step16 d M N P) := by
  unfold kL4Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL4Aux8 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kL4` is a cast (kit). -/
theorem kL4Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step17 d M N P) := by
  unfold kL4Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL4Aux9 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kL4` is a cast (kit). -/
theorem kL4Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step20 d M N P) := by
  unfold kL4Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (braid d.dual A) (topInsertUnnest A d.dual d.evDual) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality (braid d.dual A)) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) ≫ (assoc A d.dual (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ A)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.evDual).symm (assoc A d.dual (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) (kL4Aux10 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual A d.evDual).symm (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kL4` is a cast (kit). -/
theorem kL4Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step21 d M N P) := by
  unfold kL4Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual)) (tlWhisk d.dual (topInsertUnnest d.dual A d.evDual) ≪≫ tlComp₁₂ d.dual (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual (d.dual ⊗ A) d.evDual) (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (d.dual ⊗ A))) (α_ _ _ _)) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual))) ((𝟙 (d.dual ⊗ (d.dual ⊗ A)) ⊗ₘ d.evDual) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A))))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (A ⊗ d.dual))) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual)) d.evDual).symm ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ d.evDual) (kL4Aux11 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (tlWhisk d.dual (topInsertUnnest A d.dual d.evDual) ≪≫ tlComp₁₂ d.dual (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual (A ⊗ d.dual) d.evDual) (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (A ⊗ d.dual))) (α_ _ _ _)).symm ((((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (d.dual ⊗ A) d.dual (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kL4` is a cast (kit). -/
theorem kL4Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step22 d M N P) := by
  unfold kL4Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL4Aux12 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kL4` is a cast (kit). -/
theorem kL4Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step23 d M N P) := by
  unfold kL4Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL4Aux13 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kL4` is a cast (kit). -/
theorem kL4Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step25 d M N P) := by
  unfold kL4Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kL4` is a cast (kit). -/
theorem kL4Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step26 d M N P) := by
  unfold kL4Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kL4` is a cast (kit). -/
theorem kL4Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step27 d M N P) := by
  unfold kL4Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kL4` is a cast (kit). -/
theorem kL4Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step28 d M N P) := by
  unfold kL4Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 30 of `kL4` is a cast (kit). -/
theorem kL4Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step30 d M N P) := by
  unfold kL4Step30
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL4Aux14 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 32 of `kL4` is a cast (kit). -/
theorem kL4Step32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step32 d M N P) := by
  unfold kL4Step32
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL4Aux15 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 33 of `kL4` is a cast (kit). -/
theorem kL4Step33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step33 d M N P) := by
  unfold kL4Step33
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL4Aux16 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 34 of `kL4` is a cast (kit). -/
theorem kL4Step34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step34 d M N P) := by
  unfold kL4Step34
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL4Aux17 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 35 of `kL4` is a cast (kit). -/
theorem kL4Step35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step35 d M N P) := by
  unfold kL4Step35
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL4Aux18 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 36 of `kL4` is a cast (kit). -/
theorem kL4Step36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step36 d M N P) := by
  unfold kL4Step36
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL4Aux19 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 38 of `kL4` is a cast (kit). -/
theorem kL4Step38_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step38 d M N P) := by
  unfold kL4Step38
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick38_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL4Aux20 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 39 of `kL4` is a cast (kit). -/
theorem kL4Step39_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step39 d M N P) := by
  unfold kL4Step39
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick39_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL4Aux21 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 40 of `kL4` is a cast (kit). -/
theorem kL4Step40_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step40 d M N P) := by
  unfold kL4Step40
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick40_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL4Aux22 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 41 of `kL4` is a cast (kit). -/
theorem kL4Step41_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step41 d M N P) := by
  unfold kL4Step41
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick41_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL4Aux23 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 42 of `kL4` is a cast (kit). -/
theorem kL4Step42_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step42 d M N P) := by
  unfold kL4Step42
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick42_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))) ≪≫ (kL4Aux24 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, A)).symm)))).symm (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 43 of `kL4` is a cast (kit). -/
theorem kL4Step43_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step43 d M N P) := by
  unfold kL4Step43
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick43_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (d.dual ⊗ A) d.dual (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A))))) (tlWhisk d.dual (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, A)).symm))))) ≪≫ (kL4Aux25 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))).symm ((((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (d.dual ⊗ A) d.dual (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 44 of `kL4` is a cast (kit). -/
theorem kL4Step44_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step44 d M N P) := by
  unfold kL4Step44
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick44_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assocInv (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A)))))))) (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))) ≪≫ (kL4Aux26 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))).symm ((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assocInv (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 45 of `kL4` is a cast (kit). -/
theorem kL4Step45_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step45 d M N P) := by
  unfold kL4Step45
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick45_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((assocInv (d.dual ⊗ A) d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) (tlWhisk d.dual (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))))) ≪≫ (kL4Aux27 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))))).symm ((assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((assocInv (d.dual ⊗ A) d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 46 of `kL4` is a cast (kit). -/
theorem kL4Step46_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step46 d M N P) := by
  unfold kL4Step46
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 47 of `kL4` is a cast (kit). -/
theorem kL4Step47_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step47 d M N P) := by
  unfold kL4Step47
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 49 of `kL4` is a cast (kit). -/
theorem kL4Step49_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step49 d M N P) := by
  unfold kL4Step49
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick49_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (kL4Aux28 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 51 of `kL4` is a cast (kit). -/
theorem kL4Step51_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step51 d M N P) := by
  unfold kL4Step51
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 52 of `kL4` is a cast (kit). -/
theorem kL4Step52_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step52 d M N P) := by
  unfold kL4Step52
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 53 of `kL4` is a cast (kit). -/
theorem kL4Step53_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step53 d M N P) := by
  unfold kL4Step53
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick53_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (tlWhisk d.dual (topPairUnnest d.dual A d.ev) ≪≫ tlComp₁₂ d.dual (Iso.refl ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) ≫ runit (d.dual ⊗ A)))) ≪≫ whiskerLeftIso (𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ A))) (topPairUnnest d.dual (d.dual ⊗ A) d.ev) ≪≫ (α_ _ _ _).symm) ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso ((𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ A))) ≫ (assocInv d.dual (d.dual ⊗ A) (d.dual ⊗ A))) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ (d.dual ⊗ A)) ⊗ₘ d.ev) (runitNat ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual)) d.ev) (runit (d.dual ⊗ (A ⊗ d.dual))) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (kL4Aux29 d M N P) ((𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ d.ev) ≫ runit (d.dual ⊗ (A ⊗ d.dual))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso ((((𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ A))) ≫ (assocInv d.dual (d.dual ⊗ A) (d.dual ⊗ A))) ≫ ((braid d.dual (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (d.dual ⊗ A) d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A))))) (tlWhisk d.dual (topPairUnnest A d.dual d.ev) ≪≫ tlComp₁₂ d.dual (Iso.refl ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)))) ≪≫ whiskerLeftIso (𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) (topPairUnnest d.dual (A ⊗ d.dual) d.ev) ≪≫ (α_ _ _ _).symm).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 54 of `kL4` is a cast (kit). -/
theorem kL4Step54_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step54 d M N P) := by
  unfold kL4Step54
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick54_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kL4Aux30 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 55 of `kL4` is a cast (kit). -/
theorem kL4Step55_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step55 d M N P) := by
  unfold kL4Step55
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick55_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (tlWhisk A (topPairUnnest d.dual d.dual d.ev) ≪≫ tlComp₁₂ A (Iso.refl ((assocInv d.dual d.dual (d.dual ⊗ A)) ≫ ((𝟙 (d.dual ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (d.dual ⊗ d.dual)))) ≪≫ whiskerLeftIso (𝟙 A ⊗ₘ (assocInv d.dual d.dual (d.dual ⊗ A))) (topPairUnnest A (d.dual ⊗ d.dual) d.ev) ≪≫ (α_ _ _ _).symm) ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso ((𝟙 A ⊗ₘ (assocInv d.dual d.dual (d.dual ⊗ A))) ≫ (assocInv A (d.dual ⊗ d.dual) (d.dual ⊗ A))) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ (d.dual ⊗ d.dual)) ⊗ₘ d.ev) (runitNat ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)) d.ev) (runit (d.dual ⊗ (A ⊗ d.dual))) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (kL4Aux31 d M N P) ((𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ d.ev) ≫ runit (d.dual ⊗ (A ⊗ d.dual))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso ((((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))) (tlWhisk d.dual (topPairUnnest A d.dual d.ev) ≪≫ tlComp₁₂ d.dual (Iso.refl ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)))) ≪≫ whiskerLeftIso (𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) (topPairUnnest d.dual (A ⊗ d.dual) d.ev) ≪≫ (α_ _ _ _).symm).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 57 of `kL4` is a cast (kit). -/
theorem kL4Step57_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step57 d M N P) := by
  unfold kL4Step57
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick57_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kL4Aux32 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 59 of `kL4` is a cast (kit). -/
theorem kL4Step59_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step59 d M N P) := by
  unfold kL4Step59
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 60 of `kL4` is a cast (kit). -/
theorem kL4Step60_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step60 d M N P) := by
  unfold kL4Step60
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 61 of `kL4` is a cast (kit). -/
theorem kL4Step61_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step61 d M N P) := by
  unfold kL4Step61
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 62 of `kL4` is a cast (kit). -/
theorem kL4Step62_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step62 d M N P) := by
  unfold kL4Step62
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 63 of `kL4` is a cast (kit). -/
theorem kL4Step63_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step63 d M N P) := by
  unfold kL4Step63
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 64 of `kL4` is a cast (kit). -/
theorem kL4Step64_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step64 d M N P) := by
  unfold kL4Step64
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick64_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kL4Aux33 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 66 of `kL4` is a cast (kit). -/
theorem kL4Step66_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step66 d M N P) := by
  unfold kL4Step66
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 67 of `kL4` is a cast (kit). -/
theorem kL4Step67_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step67 d M N P) := by
  unfold kL4Step67
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 68 of `kL4` is a cast (kit). -/
theorem kL4Step68_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step68 d M N P) := by
  unfold kL4Step68
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 69 of `kL4` is a cast (kit). -/
theorem kL4Step69_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step69 d M N P) := by
  unfold kL4Step69
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 70 of `kL4` is a cast (kit). -/
theorem kL4Step70_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step70 d M N P) := by
  unfold kL4Step70
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 71 of `kL4` is a cast (kit). -/
theorem kL4Step71_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj1s9NB25.kL4Step71 d M N P) := by
  unfold kL4Step71
  kit_closure


end

end Lcj1s9NB25

end TwoDualizableData

end Cattrace
