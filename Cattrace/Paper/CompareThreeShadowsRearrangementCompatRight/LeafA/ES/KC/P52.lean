import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.KC.P51

/-!
# rcR_sideA_leaf: the cast facts of the κ-runs, part 52 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 6 of `kR89` is a cast (kit). -/
theorem kR89Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR89Step6 d M N P) := by
  unfold kR89Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR89` is a cast (kit). -/
theorem kR89Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR89Step7 d M N P) := by
  unfold kR89Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR89` is a cast (kit). -/
theorem kR89Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR89Step8 d M N P) := by
  unfold kR89Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR89` is a cast (kit). -/
theorem kR89Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR89Step10 d M N P) := by
  unfold kR89Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR89Brick10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcRSideALeaf.kR89Aux1 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR89` is a cast (kit). -/
theorem kR89Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR89Step12 d M N P) := by
  unfold kR89Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR89Brick12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR89Aux2 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR89` is a cast (kit). -/
theorem kR89Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR89Step14 d M N P) := by
  unfold kR89Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR89` is a cast (kit). -/
theorem kR89Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR89Step15 d M N P) := by
  unfold kR89Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR89` is a cast (kit). -/
theorem kR89Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR89Step16 d M N P) := by
  unfold kR89Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR89` is a cast (kit). -/
theorem kR89Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR89Step17 d M N P) := by
  unfold kR89Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR89Brick17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR89Aux3 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kR89` is a cast (kit). -/
theorem kR89Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR89Step19 d M N P) := by
  unfold kR89Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR89Brick19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR89Aux4 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR90` is a cast (kit). -/
theorem kR90Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR90Step5 d M N P) := by
  unfold kR90Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR90` is a cast (kit). -/
theorem kR90Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR90Step6 d M N P) := by
  unfold kR90Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR90` is a cast (kit). -/
theorem kR90Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR90Step7 d M N P) := by
  unfold kR90Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR90` is a cast (kit). -/
theorem kR90Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR90Step9 d M N P) := by
  unfold kR90Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR90Brick9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcRSideALeaf.kR90Aux1 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR90` is a cast (kit). -/
theorem kR90Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR90Step11 d M N P) := by
  unfold kR90Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR90Brick11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR90Aux2 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR90` is a cast (kit). -/
theorem kR90Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR90Step13 d M N P) := by
  unfold kR90Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR90` is a cast (kit). -/
theorem kR90Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR90Step14 d M N P) := by
  unfold kR90Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR90` is a cast (kit). -/
theorem kR90Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR90Step15 d M N P) := by
  unfold kR90Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR90` is a cast (kit). -/
theorem kR90Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR90Step16 d M N P) := by
  unfold kR90Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR90Brick16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR90Aux3 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR90` is a cast (kit). -/
theorem kR90Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR90Step18 d M N P) := by
  unfold kR90Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR90Brick18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR90Aux4 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR91` is a cast (kit). -/
theorem kR91Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR91Step4 d M N P) := by
  unfold kR91Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR91` is a cast (kit). -/
theorem kR91Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR91Step5 d M N P) := by
  unfold kR91Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR91` is a cast (kit). -/
theorem kR91Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR91Step6 d M N P) := by
  unfold kR91Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR91` is a cast (kit). -/
theorem kR91Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR91Step8 d M N P) := by
  unfold kR91Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR91Brick8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcRSideALeaf.kR91Aux1 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR91` is a cast (kit). -/
theorem kR91Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR91Step10 d M N P) := by
  unfold kR91Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR91Brick10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR91Aux2 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR91` is a cast (kit). -/
theorem kR91Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR91Step12 d M N P) := by
  unfold kR91Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR91` is a cast (kit). -/
theorem kR91Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR91Step13 d M N P) := by
  unfold kR91Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR91` is a cast (kit). -/
theorem kR91Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR91Step14 d M N P) := by
  unfold kR91Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR91` is a cast (kit). -/
theorem kR91Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR91Step15 d M N P) := by
  unfold kR91Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR91Brick15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR91Aux3 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR91` is a cast (kit). -/
theorem kR91Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR91Step17 d M N P) := by
  unfold kR91Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR91Brick17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR91Aux4 d M N P)) := by
  kit_closure


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
