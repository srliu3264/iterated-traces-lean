import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.KC.P52

/-!
# rcR_sideA_leaf: the cast facts of the κ-runs, part 53 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 4 of `kR92` is a cast (kit). -/
theorem kR92Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR92Step4 d M N P) := by
  unfold kR92Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR92` is a cast (kit). -/
theorem kR92Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR92Step5 d M N P) := by
  unfold kR92Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR92` is a cast (kit). -/
theorem kR92Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR92Step7 d M N P) := by
  unfold kR92Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR92Brick7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcRSideALeaf.kR92Aux1 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR92` is a cast (kit). -/
theorem kR92Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR92Step9 d M N P) := by
  unfold kR92Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR92Brick9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR92Aux2 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR92` is a cast (kit). -/
theorem kR92Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR92Step11 d M N P) := by
  unfold kR92Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR92` is a cast (kit). -/
theorem kR92Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR92Step12 d M N P) := by
  unfold kR92Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR92` is a cast (kit). -/
theorem kR92Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR92Step13 d M N P) := by
  unfold kR92Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR92` is a cast (kit). -/
theorem kR92Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR92Step14 d M N P) := by
  unfold kR92Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR92Brick14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR92Aux3 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR92` is a cast (kit). -/
theorem kR92Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR92Step16 d M N P) := by
  unfold kR92Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR92Brick16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR92Aux4 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR93` is a cast (kit). -/
theorem kR93Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR93Step4 d M N P) := by
  unfold kR93Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR93` is a cast (kit). -/
theorem kR93Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR93Step6 d M N P) := by
  unfold kR93Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR93Brick6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcRSideALeaf.kR93Aux1 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR93` is a cast (kit). -/
theorem kR93Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR93Step8 d M N P) := by
  unfold kR93Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR93Brick8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR93Aux2 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR93` is a cast (kit). -/
theorem kR93Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR93Step10 d M N P) := by
  unfold kR93Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR93` is a cast (kit). -/
theorem kR93Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR93Step11 d M N P) := by
  unfold kR93Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR93` is a cast (kit). -/
theorem kR93Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR93Step12 d M N P) := by
  unfold kR93Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR93` is a cast (kit). -/
theorem kR93Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR93Step13 d M N P) := by
  unfold kR93Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR93Brick13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR93Aux3 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR93` is a cast (kit). -/
theorem kR93Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR93Step15 d M N P) := by
  unfold kR93Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR93Brick15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR93Aux4 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR94` is a cast (kit). -/
theorem kR94Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR94Step5 d M N P) := by
  unfold kR94Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR94Brick5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcRSideALeaf.kR94Aux1 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR94` is a cast (kit). -/
theorem kR94Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR94Step7 d M N P) := by
  unfold kR94Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR94Brick7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR94Aux2 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR94` is a cast (kit). -/
theorem kR94Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR94Step9 d M N P) := by
  unfold kR94Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR94` is a cast (kit). -/
theorem kR94Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR94Step10 d M N P) := by
  unfold kR94Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR94` is a cast (kit). -/
theorem kR94Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR94Step11 d M N P) := by
  unfold kR94Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR94` is a cast (kit). -/
theorem kR94Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR94Step12 d M N P) := by
  unfold kR94Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR94Brick12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR94Aux3 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR94` is a cast (kit). -/
theorem kR94Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR94Step14 d M N P) := by
  unfold kR94Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR94Brick14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR94Aux4 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR95` is a cast (kit). -/
theorem kR95Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR95Step6 d M N P) := by
  unfold kR95Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR95Brick6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR95Aux1 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR95` is a cast (kit). -/
theorem kR95Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR95Step8 d M N P) := by
  unfold kR95Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR95` is a cast (kit). -/
theorem kR95Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR95Step9 d M N P) := by
  unfold kR95Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR95` is a cast (kit). -/
theorem kR95Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR95Step10 d M N P) := by
  unfold kR95Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR95` is a cast (kit). -/
theorem kR95Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR95Step11 d M N P) := by
  unfold kR95Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR95Brick11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR95Aux2 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR95` is a cast (kit). -/
theorem kR95Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR95Step13 d M N P) := by
  unfold kR95Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR95Brick13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR95Aux3 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR96` is a cast (kit). -/
theorem kR96Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR96Step5 d M N P) := by
  unfold kR96Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR96Brick5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR96Aux1 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR96` is a cast (kit). -/
theorem kR96Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR96Step8 d M N P) := by
  unfold kR96Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR96` is a cast (kit). -/
theorem kR96Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR96Step9 d M N P) := by
  unfold kR96Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR96` is a cast (kit). -/
theorem kR96Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR96Step10 d M N P) := by
  unfold kR96Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR96` is a cast (kit). -/
theorem kR96Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR96Step11 d M N P) := by
  unfold kR96Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR96Brick11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR96Aux2 d M N P)) := by
  kit_closure


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
