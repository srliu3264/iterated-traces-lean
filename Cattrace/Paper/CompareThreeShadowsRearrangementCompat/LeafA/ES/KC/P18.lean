import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA.ES.KC.P17

/-!
# rcL_sideA_leaf: the cast facts of the κ-runs, part 18 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 1 of `kL36` is a cast (kit). -/
theorem kL36Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL36Step1 d M N P) := by
  unfold kL36Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL36` is a cast (kit). -/
theorem kL36Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL36Step5 d M N P) := by
  unfold kL36Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL36` is a cast (kit). -/
theorem kL36Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL36Step6 d M N P) := by
  unfold kL36Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL36` is a cast (kit). -/
theorem kL36Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL36Step7 d M N P) := by
  unfold kL36Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL36` is a cast (kit). -/
theorem kL36Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL36Step8 d M N P) := by
  unfold kL36Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kL36` is a cast (kit). -/
theorem kL36Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL36Step13 d M N P) := by
  unfold kL36Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL36Brick13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL36Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kL36` is a cast (kit). -/
theorem kL36Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL36Step15 d M N P) := by
  unfold kL36Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kL36` is a cast (kit). -/
theorem kL36Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL36Step19 d M N P) := by
  unfold kL36Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kL36` is a cast (kit). -/
theorem kL36Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL36Step20 d M N P) := by
  unfold kL36Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kL36` is a cast (kit). -/
theorem kL36Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL36Step21 d M N P) := by
  unfold kL36Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kL36` is a cast (kit). -/
theorem kL36Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL36Step22 d M N P) := by
  unfold kL36Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kL36` is a cast (kit). -/
theorem kL36Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL36Step23 d M N P) := by
  unfold kL36Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL36Brick23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideALeaf.kL36Aux2 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL37` is a cast (kit). -/
theorem kL37Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL37Step4 d M N P) := by
  unfold kL37Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL37` is a cast (kit). -/
theorem kL37Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL37Step5 d M N P) := by
  unfold kL37Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL37` is a cast (kit). -/
theorem kL37Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL37Step6 d M N P) := by
  unfold kL37Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL37` is a cast (kit). -/
theorem kL37Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL37Step7 d M N P) := by
  unfold kL37Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kL37` is a cast (kit). -/
theorem kL37Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL37Step12 d M N P) := by
  unfold kL37Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL37Brick12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL37Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kL37` is a cast (kit). -/
theorem kL37Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL37Step14 d M N P) := by
  unfold kL37Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kL37` is a cast (kit). -/
theorem kL37Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL37Step18 d M N P) := by
  unfold kL37Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kL37` is a cast (kit). -/
theorem kL37Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL37Step19 d M N P) := by
  unfold kL37Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kL37` is a cast (kit). -/
theorem kL37Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL37Step20 d M N P) := by
  unfold kL37Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kL37` is a cast (kit). -/
theorem kL37Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL37Step21 d M N P) := by
  unfold kL37Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kL37` is a cast (kit). -/
theorem kL37Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL37Step22 d M N P) := by
  unfold kL37Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL37Brick22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideALeaf.kL37Aux2 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL38` is a cast (kit). -/
theorem kL38Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL38Step3 d M N P) := by
  unfold kL38Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL38` is a cast (kit). -/
theorem kL38Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL38Step4 d M N P) := by
  unfold kL38Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL38` is a cast (kit). -/
theorem kL38Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL38Step5 d M N P) := by
  unfold kL38Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL38` is a cast (kit). -/
theorem kL38Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL38Step6 d M N P) := by
  unfold kL38Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kL38` is a cast (kit). -/
theorem kL38Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL38Step11 d M N P) := by
  unfold kL38Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL38Brick11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL38Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kL38` is a cast (kit). -/
theorem kL38Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL38Step13 d M N P) := by
  unfold kL38Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kL38` is a cast (kit). -/
theorem kL38Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL38Step17 d M N P) := by
  unfold kL38Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kL38` is a cast (kit). -/
theorem kL38Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL38Step18 d M N P) := by
  unfold kL38Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kL38` is a cast (kit). -/
theorem kL38Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL38Step19 d M N P) := by
  unfold kL38Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kL38` is a cast (kit). -/
theorem kL38Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL38Step20 d M N P) := by
  unfold kL38Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kL38` is a cast (kit). -/
theorem kL38Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL38Step21 d M N P) := by
  unfold kL38Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL38Brick21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideALeaf.kL38Aux2 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
