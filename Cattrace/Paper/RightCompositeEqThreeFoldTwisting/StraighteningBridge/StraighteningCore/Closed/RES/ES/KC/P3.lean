import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.ES.KC.P2

/-!
# rcrRES: the cast facts of the κ-runs, part 3 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 3 of `kL8` is a cast (kit). -/
theorem kL8Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL8Step3 d M N P) := by
  unfold kL8Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL8Brick3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))) ≪≫ (RcrRES.kL8Aux1 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, A)).symm)))).symm ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL8` is a cast (kit). -/
theorem kL8Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL8Step4 d M N P) := by
  unfold kL8Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL8Brick4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcrRES.kL8Aux2 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL8` is a cast (kit). -/
theorem kL8Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL8Step7 d M N P) := by
  unfold kL8Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL8Brick7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, A)).symm)))) ≪≫ (RcrRES.kL8Aux3 d M N P).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL8` is a cast (kit). -/
theorem kL8Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL8Step8 d M N P) := by
  unfold kL8Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL8Brick8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcrRES.kL8Aux4 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, A)).symm)))).symm ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL9` is a cast (kit). -/
theorem kL9Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL9Step3 d M N P) := by
  unfold kL9Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL9Brick3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))) ≪≫ (RcrRES.kL9Aux1 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, A)).symm)))).symm ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL9` is a cast (kit). -/
theorem kL9Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL9Step4 d M N P) := by
  unfold kL9Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL9Brick4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcrRES.kL9Aux2 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL9` is a cast (kit). -/
theorem kL9Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL9Step7 d M N P) := by
  unfold kL9Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL9Brick7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, A)).symm)))) ≪≫ (RcrRES.kL9Aux3 d M N P).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kL9` is a cast (kit). -/
theorem kL9Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL9Step9 d M N P) := by
  unfold kL9Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL9Brick9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcrRES.kL9Aux4 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, A)).symm)))).symm ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL10` is a cast (kit). -/
theorem kL10Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL10Step3 d M N P) := by
  unfold kL10Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL10Brick3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))) ≪≫ (RcrRES.kL10Aux1 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, A)).symm)))).symm ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL10` is a cast (kit). -/
theorem kL10Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL10Step4 d M N P) := by
  unfold kL10Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL10Brick4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcrRES.kL10Aux2 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kL10` is a cast (kit). -/
theorem kL10Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL10Step9 d M N P) := by
  unfold kL10Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL10Brick9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, A)).symm)))) ≪≫ (RcrRES.kL10Aux3 d M N P).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kL10` is a cast (kit). -/
theorem kL10Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL10Step14 d M N P) := by
  unfold kL10Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL10Brick14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcrRES.kL10Aux4 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, A)).symm)))).symm ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL11` is a cast (kit). -/
theorem kL11Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL11Step3 d M N P) := by
  unfold kL11Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL11Brick3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))) ≪≫ (RcrRES.kL11Aux1 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, A)).symm)))).symm ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL11` is a cast (kit). -/
theorem kL11Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL11Step4 d M N P) := by
  unfold kL11Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL11Brick4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, A)).symm)))) ≪≫ (RcrRES.kL11Aux2 d M N P).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL11` is a cast (kit). -/
theorem kL11Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL11Step5 d M N P) := by
  unfold kL11Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL11Brick5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcrRES.kL11Aux3 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure


end

end RcrRES

end TwoDualizableData

end Cattrace
