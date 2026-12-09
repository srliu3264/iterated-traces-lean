import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.J.J2.S3.KC.P1

/-!
# lcj2s3NB1: the cast facts of the κ-runs, part 2 (G4 erase+sort emitter, es_fold.py)
`<run>Step<k>_isCast`, `<run>Brick<k>_isCast` for every cast step of every κ-run (kit_closure); the squares use them.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace Lcj2s3NB1

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kL1` is a cast (kit). -/
theorem kL1Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj2s3NB1.kL1Step1 d M N P) := by
  unfold kL1Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL1` is a cast (kit). -/
theorem kL1Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj2s3NB1.kL1Step2 d M N P) := by
  unfold kL1Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL1` is a cast (kit). -/
theorem kL1Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj2s3NB1.kL1Step3 d M N P) := by
  unfold kL1Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kL1` is a cast (kit). -/
theorem kL1Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj2s3NB1.kL1Step10 d M N P) := by
  unfold kL1Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL1Brick10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((assocInv (A ⊗ d.dual) d.dual A) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl d.T) (((tensorFun B).mapId (d.dual, A)).symm)))) ≪≫ (kL1Aux1 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl d.T) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))).symm ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((assocInv (A ⊗ d.dual) d.dual A) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kL1` is a cast (kit). -/
theorem kL1Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj2s3NB1.kL1Step11 d M N P) := by
  unfold kL1Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL1Brick11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv A d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) A (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))) (tlWhisk A ((tensorFun B).map₂Iso (Iso.prod (Iso.refl d.T) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))) ≪≫ (kL1Aux2 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl d.T) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ A))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, A)).symm))))).symm ((assocInv A d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) A (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kL1` is a cast (kit). -/
theorem kL1Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj2s3NB1.kL1Step12 d M N P) := by
  unfold kL1Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL1Brick12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ (d.dual ⊗ A))) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ (d.dual ⊗ A)))))))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl d.T) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ A))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, A)).symm)))))) ≪≫ (kL1Aux3 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl d.T) (((tensorFun B).mapId (d.dual, (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ A))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, A)).symm)))))).symm ((assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ (d.dual ⊗ A))) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ (d.dual ⊗ A))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kL1` is a cast (kit). -/
theorem kL1Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj2s3NB1.kL1Step17 d M N P) := by
  unfold kL1Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL1Brick17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((assocInv (A ⊗ d.dual) d.dual A) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, A)).symm)))) ≪≫ (kL1Aux4 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))).symm ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((assocInv (A ⊗ d.dual) d.dual A) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kL1` is a cast (kit). -/
theorem kL1Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj2s3NB1.kL1Step18 d M N P) := by
  unfold kL1Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL1Brick18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv A d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) A (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))) (tlWhisk A ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))) ≪≫ (kL1Aux5 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ A))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, A)).symm))))).symm ((assocInv A d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) A (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kL1` is a cast (kit). -/
theorem kL1Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj2s3NB1.kL1Step19 d M N P) := by
  unfold kL1Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL1Brick19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ (d.dual ⊗ A))) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ (d.dual ⊗ A)))))))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ A))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, A)).symm)))))) ≪≫ (kL1Aux6 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ A))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, A)).symm)))))).symm ((assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ (d.dual ⊗ A))) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ (d.dual ⊗ A))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kL1` is a cast (kit). -/
theorem kL1Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj2s3NB1.kL1Step21 d M N P) := by
  unfold kL1Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL1Brick21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (blockInterchange P ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((assocInv (A ⊗ d.dual) d.dual A) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kL1` is a cast (kit). -/
theorem kL1Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj2s3NB1.kL1Step22 d M N P) := by
  unfold kL1Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL1Brick22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv A d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) A (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))) ≪≫ (kL1Aux7 d M N P).symm ≪≫ whiskerRightIso (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, A)).symm))))).symm ((assocInv A d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) A (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kL1` is a cast (kit). -/
theorem kL1Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (Lcj2s3NB1.kL1Step23 d M N P) := by
  unfold kL1Step23
  kit_closure


end

end Lcj2s3NB1

end TwoDualizableData

end Cattrace
