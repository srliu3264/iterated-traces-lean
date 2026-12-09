import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafB.ES.KC.P52

/-!
# rcL_sideB_leaf: the cast facts of the κ-runs, part 53 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 3 of `kR89` is a cast (kit). -/
theorem kR89Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR89Step3 d M N P) := by
  unfold kR89Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR89Brick3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR89Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR89` is a cast (kit). -/
theorem kR89Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR89Step5 d M N P) := by
  unfold kR89Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR89` is a cast (kit). -/
theorem kR89Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR89Step9 d M N P) := by
  unfold kR89Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR89` is a cast (kit). -/
theorem kR89Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR89Step10 d M N P) := by
  unfold kR89Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR89` is a cast (kit). -/
theorem kR89Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR89Step11 d M N P) := by
  unfold kR89Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR89` is a cast (kit). -/
theorem kR89Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR89Step12 d M N P) := by
  unfold kR89Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR89` is a cast (kit). -/
theorem kR89Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR89Step13 d M N P) := by
  unfold kR89Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR89` is a cast (kit). -/
theorem kR89Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR89Step14 d M N P) := by
  unfold kR89Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR89` is a cast (kit). -/
theorem kR89Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR89Step15 d M N P) := by
  unfold kR89Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR89` is a cast (kit). -/
theorem kR89Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR89Step16 d M N P) := by
  unfold kR89Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR89` is a cast (kit). -/
theorem kR89Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR89Step17 d M N P) := by
  unfold kR89Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR89` is a cast (kit). -/
theorem kR89Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR89Step18 d M N P) := by
  unfold kR89Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kR89` is a cast (kit). -/
theorem kR89Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR89Step19 d M N P) := by
  unfold kR89Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR89Brick19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideBLeaf.kR89Aux2 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR90` is a cast (kit). -/
theorem kR90Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR90Step2 d M N P) := by
  unfold kR90Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR90Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR90Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR90` is a cast (kit). -/
theorem kR90Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR90Step4 d M N P) := by
  unfold kR90Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR90` is a cast (kit). -/
theorem kR90Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR90Step8 d M N P) := by
  unfold kR90Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR90` is a cast (kit). -/
theorem kR90Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR90Step9 d M N P) := by
  unfold kR90Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR90` is a cast (kit). -/
theorem kR90Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR90Step10 d M N P) := by
  unfold kR90Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR90` is a cast (kit). -/
theorem kR90Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR90Step11 d M N P) := by
  unfold kR90Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR90` is a cast (kit). -/
theorem kR90Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR90Step12 d M N P) := by
  unfold kR90Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR90` is a cast (kit). -/
theorem kR90Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR90Step13 d M N P) := by
  unfold kR90Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR90` is a cast (kit). -/
theorem kR90Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR90Step14 d M N P) := by
  unfold kR90Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR90` is a cast (kit). -/
theorem kR90Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR90Step15 d M N P) := by
  unfold kR90Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR90` is a cast (kit). -/
theorem kR90Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR90Step16 d M N P) := by
  unfold kR90Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR90` is a cast (kit). -/
theorem kR90Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR90Step17 d M N P) := by
  unfold kR90Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR90` is a cast (kit). -/
theorem kR90Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR90Step18 d M N P) := by
  unfold kR90Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR90Brick18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideBLeaf.kR90Aux2 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR91` is a cast (kit). -/
theorem kR91Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR91Step1 d M N P) := by
  unfold kR91Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR91Brick1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR91Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR91` is a cast (kit). -/
theorem kR91Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR91Step3 d M N P) := by
  unfold kR91Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR91` is a cast (kit). -/
theorem kR91Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR91Step7 d M N P) := by
  unfold kR91Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR91` is a cast (kit). -/
theorem kR91Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR91Step8 d M N P) := by
  unfold kR91Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR91` is a cast (kit). -/
theorem kR91Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR91Step9 d M N P) := by
  unfold kR91Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR91` is a cast (kit). -/
theorem kR91Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR91Step10 d M N P) := by
  unfold kR91Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR91` is a cast (kit). -/
theorem kR91Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR91Step11 d M N P) := by
  unfold kR91Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR91` is a cast (kit). -/
theorem kR91Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR91Step12 d M N P) := by
  unfold kR91Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR91` is a cast (kit). -/
theorem kR91Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR91Step13 d M N P) := by
  unfold kR91Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR91` is a cast (kit). -/
theorem kR91Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR91Step14 d M N P) := by
  unfold kR91Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR91` is a cast (kit). -/
theorem kR91Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR91Step15 d M N P) := by
  unfold kR91Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR91` is a cast (kit). -/
theorem kR91Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR91Step16 d M N P) := by
  unfold kR91Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR91` is a cast (kit). -/
theorem kR91Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR91Step17 d M N P) := by
  unfold kR91Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR91Brick17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideBLeaf.kR91Aux2 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
