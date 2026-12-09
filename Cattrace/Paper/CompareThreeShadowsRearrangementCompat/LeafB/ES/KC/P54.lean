import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafB.ES.KC.P53

/-!
# rcL_sideB_leaf: the cast facts of the κ-runs, part 54 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 1 of `kR92` is a cast (kit). -/
theorem kR92Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR92Step1 d M N P) := by
  unfold kR92Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR92Brick1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR92Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR92` is a cast (kit). -/
theorem kR92Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR92Step2 d M N P) := by
  unfold kR92Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR92Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR92Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR92` is a cast (kit). -/
theorem kR92Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR92Step4 d M N P) := by
  unfold kR92Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR92` is a cast (kit). -/
theorem kR92Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR92Step8 d M N P) := by
  unfold kR92Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR92` is a cast (kit). -/
theorem kR92Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR92Step9 d M N P) := by
  unfold kR92Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR92` is a cast (kit). -/
theorem kR92Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR92Step10 d M N P) := by
  unfold kR92Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR92` is a cast (kit). -/
theorem kR92Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR92Step11 d M N P) := by
  unfold kR92Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR92` is a cast (kit). -/
theorem kR92Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR92Step12 d M N P) := by
  unfold kR92Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR92` is a cast (kit). -/
theorem kR92Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR92Step13 d M N P) := by
  unfold kR92Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR92` is a cast (kit). -/
theorem kR92Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR92Step14 d M N P) := by
  unfold kR92Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR92` is a cast (kit). -/
theorem kR92Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR92Step15 d M N P) := by
  unfold kR92Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR92` is a cast (kit). -/
theorem kR92Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR92Step16 d M N P) := by
  unfold kR92Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR92` is a cast (kit). -/
theorem kR92Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR92Step17 d M N P) := by
  unfold kR92Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR92` is a cast (kit). -/
theorem kR92Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR92Step18 d M N P) := by
  unfold kR92Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR92Brick18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideBLeaf.kR92Aux3 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR93` is a cast (kit). -/
theorem kR93Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR93Step1 d M N P) := by
  unfold kR93Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR93Brick1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR93Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR93` is a cast (kit). -/
theorem kR93Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR93Step3 d M N P) := by
  unfold kR93Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR93` is a cast (kit). -/
theorem kR93Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR93Step7 d M N P) := by
  unfold kR93Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR93` is a cast (kit). -/
theorem kR93Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR93Step8 d M N P) := by
  unfold kR93Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR93` is a cast (kit). -/
theorem kR93Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR93Step9 d M N P) := by
  unfold kR93Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR93` is a cast (kit). -/
theorem kR93Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR93Step10 d M N P) := by
  unfold kR93Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR93` is a cast (kit). -/
theorem kR93Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR93Step11 d M N P) := by
  unfold kR93Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR93` is a cast (kit). -/
theorem kR93Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR93Step12 d M N P) := by
  unfold kR93Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR93` is a cast (kit). -/
theorem kR93Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR93Step13 d M N P) := by
  unfold kR93Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR93` is a cast (kit). -/
theorem kR93Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR93Step14 d M N P) := by
  unfold kR93Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR93` is a cast (kit). -/
theorem kR93Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR93Step15 d M N P) := by
  unfold kR93Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR93` is a cast (kit). -/
theorem kR93Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR93Step16 d M N P) := by
  unfold kR93Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR93` is a cast (kit). -/
theorem kR93Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR93Step17 d M N P) := by
  unfold kR93Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR93Brick17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideBLeaf.kR93Aux2 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
