import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.KC.P42

/-!
# rcR_sideA_leaf: the cast facts of the κ-runs, part 43 (G4 erase+sort emitter, es_fold.py)
`<run>Step<k>_isCast`, `<run>Brick<k>_isCast` for every cast step of every κ-run (kit_closure); the squares use them.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcRSideALeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR70` is a cast (kit). -/
theorem kR70Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR70Step5 d M N P) := by
  unfold kR70Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR70` is a cast (kit). -/
theorem kR70Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR70Step6 d M N P) := by
  unfold kR70Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR70` is a cast (kit). -/
theorem kR70Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR70Step7 d M N P) := by
  unfold kR70Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR70` is a cast (kit). -/
theorem kR70Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR70Step14 d M N P) := by
  unfold kR70Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR70` is a cast (kit). -/
theorem kR70Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR70Step15 d M N P) := by
  unfold kR70Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR70` is a cast (kit). -/
theorem kR70Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR70Step16 d M N P) := by
  unfold kR70Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kR70` is a cast (kit). -/
theorem kR70Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR70Step19 d M N P) := by
  unfold kR70Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR70Brick19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR70Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kR70` is a cast (kit). -/
theorem kR70Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR70Step20 d M N P) := by
  unfold kR70Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR70Brick20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR70Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR70` is a cast (kit). -/
theorem kR70Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR70Step21 d M N P) := by
  unfold kR70Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR70Brick21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR70Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kR70` is a cast (kit). -/
theorem kR70Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR70Step25 d M N P) := by
  unfold kR70Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kR70` is a cast (kit). -/
theorem kR70Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR70Step26 d M N P) := by
  unfold kR70Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR70` is a cast (kit). -/
theorem kR70Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR70Step27 d M N P) := by
  unfold kR70Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kR70` is a cast (kit). -/
theorem kR70Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR70Step29 d M N P) := by
  unfold kR70Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR70Brick29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcRSideALeaf.kR70Aux4 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 31 of `kR70` is a cast (kit). -/
theorem kR70Step31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR70Step31 d M N P) := by
  unfold kR70Step31
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR70Brick31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR70Aux5 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 33 of `kR70` is a cast (kit). -/
theorem kR70Step33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR70Step33 d M N P) := by
  unfold kR70Step33
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 34 of `kR70` is a cast (kit). -/
theorem kR70Step34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR70Step34 d M N P) := by
  unfold kR70Step34
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 35 of `kR70` is a cast (kit). -/
theorem kR70Step35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR70Step35 d M N P) := by
  unfold kR70Step35
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 36 of `kR70` is a cast (kit). -/
theorem kR70Step36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR70Step36 d M N P) := by
  unfold kR70Step36
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR70Brick36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR70Aux6 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 38 of `kR70` is a cast (kit). -/
theorem kR70Step38_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR70Step38 d M N P) := by
  unfold kR70Step38
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR70Brick38_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR70Aux7 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR71` is a cast (kit). -/
theorem kR71Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR71Step4 d M N P) := by
  unfold kR71Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR71` is a cast (kit). -/
theorem kR71Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR71Step5 d M N P) := by
  unfold kR71Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR71` is a cast (kit). -/
theorem kR71Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR71Step6 d M N P) := by
  unfold kR71Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR71` is a cast (kit). -/
theorem kR71Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR71Step13 d M N P) := by
  unfold kR71Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR71` is a cast (kit). -/
theorem kR71Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR71Step14 d M N P) := by
  unfold kR71Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR71` is a cast (kit). -/
theorem kR71Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR71Step15 d M N P) := by
  unfold kR71Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR71` is a cast (kit). -/
theorem kR71Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR71Step18 d M N P) := by
  unfold kR71Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR71Brick18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR71Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kR71` is a cast (kit). -/
theorem kR71Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR71Step19 d M N P) := by
  unfold kR71Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR71Brick19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR71Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kR71` is a cast (kit). -/
theorem kR71Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR71Step20 d M N P) := by
  unfold kR71Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR71Brick20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR71Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kR71` is a cast (kit). -/
theorem kR71Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR71Step24 d M N P) := by
  unfold kR71Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kR71` is a cast (kit). -/
theorem kR71Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR71Step25 d M N P) := by
  unfold kR71Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kR71` is a cast (kit). -/
theorem kR71Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR71Step26 d M N P) := by
  unfold kR71Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kR71` is a cast (kit). -/
theorem kR71Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR71Step28 d M N P) := by
  unfold kR71Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR71Brick28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcRSideALeaf.kR71Aux4 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 30 of `kR71` is a cast (kit). -/
theorem kR71Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR71Step30 d M N P) := by
  unfold kR71Step30
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR71Brick30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR71Aux5 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 32 of `kR71` is a cast (kit). -/
theorem kR71Step32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR71Step32 d M N P) := by
  unfold kR71Step32
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 33 of `kR71` is a cast (kit). -/
theorem kR71Step33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR71Step33 d M N P) := by
  unfold kR71Step33
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 34 of `kR71` is a cast (kit). -/
theorem kR71Step34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR71Step34 d M N P) := by
  unfold kR71Step34
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 35 of `kR71` is a cast (kit). -/
theorem kR71Step35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR71Step35 d M N P) := by
  unfold kR71Step35
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR71Brick35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR71Aux6 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 37 of `kR71` is a cast (kit). -/
theorem kR71Step37_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR71Step37 d M N P) := by
  unfold kR71Step37
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR71Brick37_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR71Aux7 d M N P)) := by
  kit_closure


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
