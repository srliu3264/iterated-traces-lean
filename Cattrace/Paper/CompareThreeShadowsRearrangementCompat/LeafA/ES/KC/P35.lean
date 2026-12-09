import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA.ES.KC.P34

/-!
# rcL_sideA_leaf: the cast facts of the κ-runs, part 35 (G4 erase+sort emitter, es_fold.py)
`<run>Step<k>_isCast`, `<run>Brick<k>_isCast` for every cast step of every κ-run (kit_closure); the squares use them.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcLSideALeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL73` is a cast (kit). -/
theorem kL73Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL73Step2 d M N P) := by
  unfold kL73Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL73Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideALeaf.kL73Aux1 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL73` is a cast (kit). -/
theorem kL73Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL73Step3 d M N P) := by
  unfold kL73Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL73Brick3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideALeaf.kL73Aux2 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kL74` is a cast (kit). -/
theorem kL74Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL74Step1 d M N P) := by
  unfold kL74Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL74Brick1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideALeaf.kL74Aux1 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL74` is a cast (kit). -/
theorem kL74Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL74Step2 d M N P) := by
  unfold kL74Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL74Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideALeaf.kL74Aux2 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL74` is a cast (kit). -/
theorem kL74Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL74Step4 d M N P) := by
  unfold kL74Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL74Brick4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideALeaf.kL74Aux3 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL74` is a cast (kit). -/
theorem kL74Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL74Step5 d M N P) := by
  unfold kL74Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL74Brick5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideALeaf.kL74Aux4 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kL75` is a cast (kit). -/
theorem kL75Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL75Step1 d M N P) := by
  unfold kL75Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL75Brick1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideALeaf.kL75Aux1 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL75` is a cast (kit). -/
theorem kL75Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL75Step3 d M N P) := by
  unfold kL75Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL75Brick3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideALeaf.kL75Aux2 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL75` is a cast (kit). -/
theorem kL75Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL75Step4 d M N P) := by
  unfold kL75Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL75Brick4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideALeaf.kL75Aux3 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kL76` is a cast (kit). -/
theorem kL76Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL76Step1 d M N P) := by
  unfold kL76Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL76Brick1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideALeaf.kL76Aux1 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL76` is a cast (kit). -/
theorem kL76Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL76Step3 d M N P) := by
  unfold kL76Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL76Brick3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideALeaf.kL76Aux2 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL76` is a cast (kit). -/
theorem kL76Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL76Step4 d M N P) := by
  unfold kL76Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL76Brick4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideALeaf.kL76Aux3 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kL77` is a cast (kit). -/
theorem kL77Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL77Step1 d M N P) := by
  unfold kL77Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL77` is a cast (kit). -/
theorem kL77Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL77Step2 d M N P) := by
  unfold kL77Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL77Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideALeaf.kL77Aux1 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL77` is a cast (kit). -/
theorem kL77Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL77Step3 d M N P) := by
  unfold kL77Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL77Brick3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideALeaf.kL77Aux2 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL77` is a cast (kit). -/
theorem kL77Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL77Step5 d M N P) := by
  unfold kL77Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL77Brick5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideALeaf.kL77Aux3 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL77` is a cast (kit). -/
theorem kL77Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL77Step6 d M N P) := by
  unfold kL77Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL77Brick6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideALeaf.kL77Aux4 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL77` is a cast (kit). -/
theorem kL77Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL77Step7 d M N P) := by
  unfold kL77Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL77Brick7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideALeaf.kL77Aux5 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kL78` is a cast (kit). -/
theorem kL78Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL78Step1 d M N P) := by
  unfold kL78Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL78Brick1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideALeaf.kL78Aux1 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL78` is a cast (kit). -/
theorem kL78Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL78Step2 d M N P) := by
  unfold kL78Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL78Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideALeaf.kL78Aux2 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL78` is a cast (kit). -/
theorem kL78Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL78Step4 d M N P) := by
  unfold kL78Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL78Brick4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideALeaf.kL78Aux3 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL78` is a cast (kit). -/
theorem kL78Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL78Step5 d M N P) := by
  unfold kL78Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL78Brick5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideALeaf.kL78Aux4 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL78` is a cast (kit). -/
theorem kL78Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL78Step6 d M N P) := by
  unfold kL78Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL78Brick6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideALeaf.kL78Aux5 d M N P)) := by
  kit_closure


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
