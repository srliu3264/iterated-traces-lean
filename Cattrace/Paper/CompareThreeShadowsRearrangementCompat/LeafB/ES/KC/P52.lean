import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafB.ES.KC.P51

/-!
# rcL_sideB_leaf: the cast facts of the κ-runs, part 52 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 1 of `kR86` is a cast (kit). -/
theorem kR86Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR86Step1 d M N P) := by
  unfold kR86Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR86` is a cast (kit). -/
theorem kR86Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR86Step6 d M N P) := by
  unfold kR86Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR86Brick6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR86Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR86` is a cast (kit). -/
theorem kR86Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR86Step8 d M N P) := by
  unfold kR86Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR86` is a cast (kit). -/
theorem kR86Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR86Step12 d M N P) := by
  unfold kR86Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR86` is a cast (kit). -/
theorem kR86Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR86Step13 d M N P) := by
  unfold kR86Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR86` is a cast (kit). -/
theorem kR86Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR86Step14 d M N P) := by
  unfold kR86Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR86` is a cast (kit). -/
theorem kR86Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR86Step15 d M N P) := by
  unfold kR86Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR86` is a cast (kit). -/
theorem kR86Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR86Step16 d M N P) := by
  unfold kR86Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR86` is a cast (kit). -/
theorem kR86Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR86Step17 d M N P) := by
  unfold kR86Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR86` is a cast (kit). -/
theorem kR86Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR86Step18 d M N P) := by
  unfold kR86Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kR86` is a cast (kit). -/
theorem kR86Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR86Step19 d M N P) := by
  unfold kR86Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kR86` is a cast (kit). -/
theorem kR86Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR86Step20 d M N P) := by
  unfold kR86Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR86` is a cast (kit). -/
theorem kR86Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR86Step21 d M N P) := by
  unfold kR86Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kR86` is a cast (kit). -/
theorem kR86Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR86Step22 d M N P) := by
  unfold kR86Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR86Brick22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideBLeaf.kR86Aux2 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR87` is a cast (kit). -/
theorem kR87Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR87Step5 d M N P) := by
  unfold kR87Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR87Brick5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR87Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR87` is a cast (kit). -/
theorem kR87Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR87Step7 d M N P) := by
  unfold kR87Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR87` is a cast (kit). -/
theorem kR87Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR87Step11 d M N P) := by
  unfold kR87Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR87` is a cast (kit). -/
theorem kR87Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR87Step12 d M N P) := by
  unfold kR87Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR87` is a cast (kit). -/
theorem kR87Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR87Step13 d M N P) := by
  unfold kR87Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR87` is a cast (kit). -/
theorem kR87Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR87Step14 d M N P) := by
  unfold kR87Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR87` is a cast (kit). -/
theorem kR87Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR87Step15 d M N P) := by
  unfold kR87Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR87` is a cast (kit). -/
theorem kR87Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR87Step16 d M N P) := by
  unfold kR87Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR87` is a cast (kit). -/
theorem kR87Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR87Step17 d M N P) := by
  unfold kR87Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR87` is a cast (kit). -/
theorem kR87Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR87Step18 d M N P) := by
  unfold kR87Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kR87` is a cast (kit). -/
theorem kR87Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR87Step19 d M N P) := by
  unfold kR87Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kR87` is a cast (kit). -/
theorem kR87Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR87Step20 d M N P) := by
  unfold kR87Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR87` is a cast (kit). -/
theorem kR87Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR87Step21 d M N P) := by
  unfold kR87Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR87Brick21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideBLeaf.kR87Aux2 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR88` is a cast (kit). -/
theorem kR88Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR88Step4 d M N P) := by
  unfold kR88Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR88Brick4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR88Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR88` is a cast (kit). -/
theorem kR88Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR88Step6 d M N P) := by
  unfold kR88Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR88` is a cast (kit). -/
theorem kR88Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR88Step10 d M N P) := by
  unfold kR88Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR88` is a cast (kit). -/
theorem kR88Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR88Step11 d M N P) := by
  unfold kR88Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR88` is a cast (kit). -/
theorem kR88Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR88Step12 d M N P) := by
  unfold kR88Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR88` is a cast (kit). -/
theorem kR88Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR88Step13 d M N P) := by
  unfold kR88Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR88` is a cast (kit). -/
theorem kR88Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR88Step14 d M N P) := by
  unfold kR88Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR88` is a cast (kit). -/
theorem kR88Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR88Step15 d M N P) := by
  unfold kR88Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR88` is a cast (kit). -/
theorem kR88Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR88Step16 d M N P) := by
  unfold kR88Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR88` is a cast (kit). -/
theorem kR88Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR88Step17 d M N P) := by
  unfold kR88Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR88` is a cast (kit). -/
theorem kR88Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR88Step18 d M N P) := by
  unfold kR88Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kR88` is a cast (kit). -/
theorem kR88Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR88Step19 d M N P) := by
  unfold kR88Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kR88` is a cast (kit). -/
theorem kR88Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR88Step20 d M N P) := by
  unfold kR88Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR88Brick20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideBLeaf.kR88Aux2 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
