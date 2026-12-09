import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.ES.KC.P6

/-!
# rcrRES: the cast facts of the κ-runs, part 7 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 3 of `kL22` is a cast (kit). -/
theorem kL22Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL22Step3 d M N P) := by
  unfold kL22Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL22` is a cast (kit). -/
theorem kL22Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL22Step4 d M N P) := by
  unfold kL22Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL22Brick4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (A, (d.dual ⊗ d.dual))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, d.dual)).symm)))) ≪≫ (RcrRES.kL22Aux1 d M N P).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL22` is a cast (kit). -/
theorem kL22Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL22Step5 d M N P) := by
  unfold kL22Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL22Brick5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL22Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL22` is a cast (kit). -/
theorem kL22Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL22Step6 d M N P) := by
  unfold kL22Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL22Brick6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcrRES.kL22Aux3 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL23` is a cast (kit). -/
theorem kL23Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL23Step3 d M N P) := by
  unfold kL23Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL23Brick3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (A, (d.dual ⊗ d.dual))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, d.dual)).symm)))) ≪≫ (RcrRES.kL23Aux1 d M N P).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL23` is a cast (kit). -/
theorem kL23Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL23Step4 d M N P) := by
  unfold kL23Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL23Brick4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL23Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL24` is a cast (kit). -/
theorem kL24Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL24Step3 d M N P) := by
  unfold kL24Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL24Brick3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL24Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL24` is a cast (kit). -/
theorem kL24Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL24Step4 d M N P) := by
  unfold kL24Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL25` is a cast (kit). -/
theorem kL25Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL25Step3 d M N P) := by
  unfold kL25Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL25Brick3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL25Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL25` is a cast (kit). -/
theorem kL25Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL25Step4 d M N P) := by
  unfold kL25Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL25Brick4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL25Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL25` is a cast (kit). -/
theorem kL25Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL25Step5 d M N P) := by
  unfold kL25Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kL25` is a cast (kit). -/
theorem kL25Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL25Step17 d M N P) := by
  unfold kL25Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL25Brick17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcrRES.kL25Aux3 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kL25` is a cast (kit). -/
theorem kL25Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL25Step18 d M N P) := by
  unfold kL25Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL25Brick18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcrRES.kL25Aux4 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL26` is a cast (kit). -/
theorem kL26Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL26Step2 d M N P) := by
  unfold kL26Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL26Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL26Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL26` is a cast (kit). -/
theorem kL26Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL26Step4 d M N P) := by
  unfold kL26Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL26Brick4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL26Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL26` is a cast (kit). -/
theorem kL26Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL26Step5 d M N P) := by
  unfold kL26Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL26Brick5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (sinkBottomPast d.coevDual (braid d.dual A)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL26` is a cast (kit). -/
theorem kL26Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL26Step6 d M N P) := by
  unfold kL26Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kL26` is a cast (kit). -/
theorem kL26Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL26Step18 d M N P) := by
  unfold kL26Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL26Brick18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcrRES.kL26Aux3 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kL26` is a cast (kit). -/
theorem kL26Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL26Step19 d M N P) := by
  unfold kL26Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL26Brick19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcrRES.kL26Aux4 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL27` is a cast (kit). -/
theorem kL27Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL27Step2 d M N P) := by
  unfold kL27Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL27Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL27Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL28` is a cast (kit). -/
theorem kL28Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL28Step2 d M N P) := by
  unfold kL28Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL28Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL28Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL29` is a cast (kit). -/
theorem kL29Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL29Step2 d M N P) := by
  unfold kL29Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL29Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL29Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL30` is a cast (kit). -/
theorem kL30Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL30Step2 d M N P) := by
  unfold kL30Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL30Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL30Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL31` is a cast (kit). -/
theorem kL31Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL31Step2 d M N P) := by
  unfold kL31Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL31Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL31Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL32` is a cast (kit). -/
theorem kL32Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL32Step2 d M N P) := by
  unfold kL32Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL32Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL32Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL33` is a cast (kit). -/
theorem kL33Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL33Step2 d M N P) := by
  unfold kL33Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL33Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL33Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL34` is a cast (kit). -/
theorem kL34Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL34Step2 d M N P) := by
  unfold kL34Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL34Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL34Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL35` is a cast (kit). -/
theorem kL35Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL35Step2 d M N P) := by
  unfold kL35Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL35Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL35Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL36` is a cast (kit). -/
theorem kL36Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL36Step2 d M N P) := by
  unfold kL36Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL36Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL36Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL37` is a cast (kit). -/
theorem kL37Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL37Step3 d M N P) := by
  unfold kL37Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL37Brick3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kL37Aux1 d M N P) := by
  kit_closure


end

end RcrRES

end TwoDualizableData

end Cattrace
