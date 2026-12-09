import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafB.ES.KC.P50

/-!
# rcL_sideB_leaf: the cast facts of the κ-runs, part 51 (G4 erase+sort emitter, es_fold.py)
`<run>Step<k>_isCast`, `<run>Brick<k>_isCast` for every cast step of every κ-run (kit_closure); the squares use them.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcLSideBLeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR83` is a cast (kit). -/
theorem kR83Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR83Step1 d M N P) := by
  unfold kR83Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR83` is a cast (kit). -/
theorem kR83Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR83Step2 d M N P) := by
  unfold kR83Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR83` is a cast (kit). -/
theorem kR83Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR83Step3 d M N P) := by
  unfold kR83Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR83` is a cast (kit). -/
theorem kR83Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR83Step4 d M N P) := by
  unfold kR83Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR83` is a cast (kit). -/
theorem kR83Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR83Step9 d M N P) := by
  unfold kR83Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR83Brick9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR83Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR83` is a cast (kit). -/
theorem kR83Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR83Step11 d M N P) := by
  unfold kR83Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR83` is a cast (kit). -/
theorem kR83Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR83Step15 d M N P) := by
  unfold kR83Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR83` is a cast (kit). -/
theorem kR83Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR83Step16 d M N P) := by
  unfold kR83Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR83` is a cast (kit). -/
theorem kR83Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR83Step17 d M N P) := by
  unfold kR83Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR83` is a cast (kit). -/
theorem kR83Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR83Step18 d M N P) := by
  unfold kR83Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kR83` is a cast (kit). -/
theorem kR83Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR83Step19 d M N P) := by
  unfold kR83Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kR83` is a cast (kit). -/
theorem kR83Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR83Step20 d M N P) := by
  unfold kR83Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR83` is a cast (kit). -/
theorem kR83Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR83Step21 d M N P) := by
  unfold kR83Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kR83` is a cast (kit). -/
theorem kR83Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR83Step22 d M N P) := by
  unfold kR83Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kR83` is a cast (kit). -/
theorem kR83Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR83Step23 d M N P) := by
  unfold kR83Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kR83` is a cast (kit). -/
theorem kR83Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR83Step24 d M N P) := by
  unfold kR83Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kR83` is a cast (kit). -/
theorem kR83Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR83Step25 d M N P) := by
  unfold kR83Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR83Brick25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideBLeaf.kR83Aux2 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR84` is a cast (kit). -/
theorem kR84Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR84Step1 d M N P) := by
  unfold kR84Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR84` is a cast (kit). -/
theorem kR84Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR84Step2 d M N P) := by
  unfold kR84Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR84` is a cast (kit). -/
theorem kR84Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR84Step3 d M N P) := by
  unfold kR84Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR84` is a cast (kit). -/
theorem kR84Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR84Step8 d M N P) := by
  unfold kR84Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR84Brick8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR84Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR84` is a cast (kit). -/
theorem kR84Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR84Step10 d M N P) := by
  unfold kR84Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR84` is a cast (kit). -/
theorem kR84Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR84Step14 d M N P) := by
  unfold kR84Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR84` is a cast (kit). -/
theorem kR84Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR84Step15 d M N P) := by
  unfold kR84Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR84` is a cast (kit). -/
theorem kR84Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR84Step16 d M N P) := by
  unfold kR84Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR84` is a cast (kit). -/
theorem kR84Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR84Step17 d M N P) := by
  unfold kR84Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR84` is a cast (kit). -/
theorem kR84Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR84Step18 d M N P) := by
  unfold kR84Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kR84` is a cast (kit). -/
theorem kR84Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR84Step19 d M N P) := by
  unfold kR84Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kR84` is a cast (kit). -/
theorem kR84Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR84Step20 d M N P) := by
  unfold kR84Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR84` is a cast (kit). -/
theorem kR84Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR84Step21 d M N P) := by
  unfold kR84Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kR84` is a cast (kit). -/
theorem kR84Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR84Step22 d M N P) := by
  unfold kR84Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kR84` is a cast (kit). -/
theorem kR84Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR84Step23 d M N P) := by
  unfold kR84Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kR84` is a cast (kit). -/
theorem kR84Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR84Step24 d M N P) := by
  unfold kR84Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR84Brick24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideBLeaf.kR84Aux2 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR85` is a cast (kit). -/
theorem kR85Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR85Step1 d M N P) := by
  unfold kR85Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR85` is a cast (kit). -/
theorem kR85Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR85Step2 d M N P) := by
  unfold kR85Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR85` is a cast (kit). -/
theorem kR85Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR85Step7 d M N P) := by
  unfold kR85Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR85Brick7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR85Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR85` is a cast (kit). -/
theorem kR85Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR85Step9 d M N P) := by
  unfold kR85Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR85` is a cast (kit). -/
theorem kR85Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR85Step13 d M N P) := by
  unfold kR85Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR85` is a cast (kit). -/
theorem kR85Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR85Step14 d M N P) := by
  unfold kR85Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR85` is a cast (kit). -/
theorem kR85Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR85Step15 d M N P) := by
  unfold kR85Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR85` is a cast (kit). -/
theorem kR85Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR85Step16 d M N P) := by
  unfold kR85Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR85` is a cast (kit). -/
theorem kR85Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR85Step17 d M N P) := by
  unfold kR85Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR85` is a cast (kit). -/
theorem kR85Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR85Step18 d M N P) := by
  unfold kR85Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kR85` is a cast (kit). -/
theorem kR85Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR85Step19 d M N P) := by
  unfold kR85Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kR85` is a cast (kit). -/
theorem kR85Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR85Step20 d M N P) := by
  unfold kR85Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR85` is a cast (kit). -/
theorem kR85Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR85Step21 d M N P) := by
  unfold kR85Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kR85` is a cast (kit). -/
theorem kR85Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR85Step22 d M N P) := by
  unfold kR85Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kR85` is a cast (kit). -/
theorem kR85Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR85Step23 d M N P) := by
  unfold kR85Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR85Brick23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideBLeaf.kR85Aux2 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
