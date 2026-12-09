import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA.ES.KC.P18

/-!
# rcL_sideA_leaf: the cast facts of the κ-runs, part 19 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 2 of `kL39` is a cast (kit). -/
theorem kL39Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL39Step2 d M N P) := by
  unfold kL39Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL39` is a cast (kit). -/
theorem kL39Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL39Step3 d M N P) := by
  unfold kL39Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL39` is a cast (kit). -/
theorem kL39Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL39Step4 d M N P) := by
  unfold kL39Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL39` is a cast (kit). -/
theorem kL39Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL39Step5 d M N P) := by
  unfold kL39Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kL39` is a cast (kit). -/
theorem kL39Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL39Step10 d M N P) := by
  unfold kL39Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL39Brick10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL39Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kL39` is a cast (kit). -/
theorem kL39Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL39Step12 d M N P) := by
  unfold kL39Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kL39` is a cast (kit). -/
theorem kL39Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL39Step16 d M N P) := by
  unfold kL39Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kL39` is a cast (kit). -/
theorem kL39Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL39Step17 d M N P) := by
  unfold kL39Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kL39` is a cast (kit). -/
theorem kL39Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL39Step18 d M N P) := by
  unfold kL39Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kL39` is a cast (kit). -/
theorem kL39Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL39Step19 d M N P) := by
  unfold kL39Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kL39` is a cast (kit). -/
theorem kL39Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL39Step20 d M N P) := by
  unfold kL39Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL39Brick20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideALeaf.kL39Aux2 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kL40` is a cast (kit). -/
theorem kL40Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL40Step1 d M N P) := by
  unfold kL40Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL40` is a cast (kit). -/
theorem kL40Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL40Step2 d M N P) := by
  unfold kL40Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL40` is a cast (kit). -/
theorem kL40Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL40Step3 d M N P) := by
  unfold kL40Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL40` is a cast (kit). -/
theorem kL40Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL40Step4 d M N P) := by
  unfold kL40Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kL40` is a cast (kit). -/
theorem kL40Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL40Step9 d M N P) := by
  unfold kL40Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL40Brick9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL40Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kL40` is a cast (kit). -/
theorem kL40Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL40Step11 d M N P) := by
  unfold kL40Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kL40` is a cast (kit). -/
theorem kL40Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL40Step15 d M N P) := by
  unfold kL40Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kL40` is a cast (kit). -/
theorem kL40Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL40Step16 d M N P) := by
  unfold kL40Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kL40` is a cast (kit). -/
theorem kL40Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL40Step17 d M N P) := by
  unfold kL40Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kL40` is a cast (kit). -/
theorem kL40Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL40Step18 d M N P) := by
  unfold kL40Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kL40` is a cast (kit). -/
theorem kL40Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL40Step19 d M N P) := by
  unfold kL40Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL40Brick19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideALeaf.kL40Aux2 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kL41` is a cast (kit). -/
theorem kL41Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL41Step1 d M N P) := by
  unfold kL41Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL41` is a cast (kit). -/
theorem kL41Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL41Step2 d M N P) := by
  unfold kL41Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL41` is a cast (kit). -/
theorem kL41Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL41Step3 d M N P) := by
  unfold kL41Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL41` is a cast (kit). -/
theorem kL41Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL41Step8 d M N P) := by
  unfold kL41Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL41Brick8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL41Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kL41` is a cast (kit). -/
theorem kL41Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL41Step10 d M N P) := by
  unfold kL41Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kL41` is a cast (kit). -/
theorem kL41Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL41Step14 d M N P) := by
  unfold kL41Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kL41` is a cast (kit). -/
theorem kL41Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL41Step15 d M N P) := by
  unfold kL41Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kL41` is a cast (kit). -/
theorem kL41Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL41Step16 d M N P) := by
  unfold kL41Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kL41` is a cast (kit). -/
theorem kL41Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL41Step17 d M N P) := by
  unfold kL41Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kL41` is a cast (kit). -/
theorem kL41Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL41Step18 d M N P) := by
  unfold kL41Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL41Brick18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideALeaf.kL41Aux2 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kL42` is a cast (kit). -/
theorem kL42Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL42Step1 d M N P) := by
  unfold kL42Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL42` is a cast (kit). -/
theorem kL42Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL42Step2 d M N P) := by
  unfold kL42Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL42` is a cast (kit). -/
theorem kL42Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL42Step7 d M N P) := by
  unfold kL42Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL42Brick7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL42Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kL42` is a cast (kit). -/
theorem kL42Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL42Step9 d M N P) := by
  unfold kL42Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kL42` is a cast (kit). -/
theorem kL42Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL42Step13 d M N P) := by
  unfold kL42Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kL42` is a cast (kit). -/
theorem kL42Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL42Step14 d M N P) := by
  unfold kL42Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kL42` is a cast (kit). -/
theorem kL42Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL42Step15 d M N P) := by
  unfold kL42Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kL42` is a cast (kit). -/
theorem kL42Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL42Step16 d M N P) := by
  unfold kL42Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kL42` is a cast (kit). -/
theorem kL42Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL42Step17 d M N P) := by
  unfold kL42Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL42Brick17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideALeaf.kL42Aux2 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
