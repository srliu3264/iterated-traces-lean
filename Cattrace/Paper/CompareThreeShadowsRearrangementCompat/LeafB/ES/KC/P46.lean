import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafB.ES.KC.P45

/-!
# rcL_sideB_leaf: the cast facts of the κ-runs, part 46 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 1 of `kR73` is a cast (kit). -/
theorem kR73Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR73Step1 d M N P) := by
  unfold kR73Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR73` is a cast (kit). -/
theorem kR73Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR73Step5 d M N P) := by
  unfold kR73Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR73` is a cast (kit). -/
theorem kR73Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR73Step6 d M N P) := by
  unfold kR73Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR73` is a cast (kit). -/
theorem kR73Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR73Step7 d M N P) := by
  unfold kR73Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR73` is a cast (kit). -/
theorem kR73Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR73Step8 d M N P) := by
  unfold kR73Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR73` is a cast (kit). -/
theorem kR73Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR73Step9 d M N P) := by
  unfold kR73Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR73` is a cast (kit). -/
theorem kR73Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR73Step10 d M N P) := by
  unfold kR73Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR73` is a cast (kit). -/
theorem kR73Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR73Step11 d M N P) := by
  unfold kR73Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR73` is a cast (kit). -/
theorem kR73Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR73Step12 d M N P) := by
  unfold kR73Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR73` is a cast (kit). -/
theorem kR73Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR73Step13 d M N P) := by
  unfold kR73Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR73` is a cast (kit). -/
theorem kR73Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR73Step14 d M N P) := by
  unfold kR73Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kR73` is a cast (kit). -/
theorem kR73Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR73Step19 d M N P) := by
  unfold kR73Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR73Brick19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR73Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR73` is a cast (kit). -/
theorem kR73Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR73Step21 d M N P) := by
  unfold kR73Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kR73` is a cast (kit). -/
theorem kR73Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR73Step25 d M N P) := by
  unfold kR73Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kR73` is a cast (kit). -/
theorem kR73Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR73Step26 d M N P) := by
  unfold kR73Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR73` is a cast (kit). -/
theorem kR73Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR73Step27 d M N P) := by
  unfold kR73Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kR73` is a cast (kit). -/
theorem kR73Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR73Step28 d M N P) := by
  unfold kR73Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kR73` is a cast (kit). -/
theorem kR73Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR73Step29 d M N P) := by
  unfold kR73Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 30 of `kR73` is a cast (kit). -/
theorem kR73Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR73Step30 d M N P) := by
  unfold kR73Step30
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 31 of `kR73` is a cast (kit). -/
theorem kR73Step31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR73Step31 d M N P) := by
  unfold kR73Step31
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 32 of `kR73` is a cast (kit). -/
theorem kR73Step32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR73Step32 d M N P) := by
  unfold kR73Step32
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 33 of `kR73` is a cast (kit). -/
theorem kR73Step33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR73Step33 d M N P) := by
  unfold kR73Step33
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 34 of `kR73` is a cast (kit). -/
theorem kR73Step34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR73Step34 d M N P) := by
  unfold kR73Step34
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 35 of `kR73` is a cast (kit). -/
theorem kR73Step35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR73Step35 d M N P) := by
  unfold kR73Step35
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR73Brick35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideBLeaf.kR73Aux2 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR74` is a cast (kit). -/
theorem kR74Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR74Step4 d M N P) := by
  unfold kR74Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR74` is a cast (kit). -/
theorem kR74Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR74Step5 d M N P) := by
  unfold kR74Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR74` is a cast (kit). -/
theorem kR74Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR74Step6 d M N P) := by
  unfold kR74Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR74` is a cast (kit). -/
theorem kR74Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR74Step7 d M N P) := by
  unfold kR74Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR74` is a cast (kit). -/
theorem kR74Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR74Step8 d M N P) := by
  unfold kR74Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR74` is a cast (kit). -/
theorem kR74Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR74Step9 d M N P) := by
  unfold kR74Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR74` is a cast (kit). -/
theorem kR74Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR74Step10 d M N P) := by
  unfold kR74Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR74` is a cast (kit). -/
theorem kR74Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR74Step11 d M N P) := by
  unfold kR74Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR74` is a cast (kit). -/
theorem kR74Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR74Step12 d M N P) := by
  unfold kR74Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR74` is a cast (kit). -/
theorem kR74Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR74Step13 d M N P) := by
  unfold kR74Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR74` is a cast (kit). -/
theorem kR74Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR74Step18 d M N P) := by
  unfold kR74Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR74Brick18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR74Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kR74` is a cast (kit). -/
theorem kR74Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR74Step20 d M N P) := by
  unfold kR74Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kR74` is a cast (kit). -/
theorem kR74Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR74Step24 d M N P) := by
  unfold kR74Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kR74` is a cast (kit). -/
theorem kR74Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR74Step25 d M N P) := by
  unfold kR74Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kR74` is a cast (kit). -/
theorem kR74Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR74Step26 d M N P) := by
  unfold kR74Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR74` is a cast (kit). -/
theorem kR74Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR74Step27 d M N P) := by
  unfold kR74Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kR74` is a cast (kit). -/
theorem kR74Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR74Step28 d M N P) := by
  unfold kR74Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kR74` is a cast (kit). -/
theorem kR74Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR74Step29 d M N P) := by
  unfold kR74Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 30 of `kR74` is a cast (kit). -/
theorem kR74Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR74Step30 d M N P) := by
  unfold kR74Step30
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 31 of `kR74` is a cast (kit). -/
theorem kR74Step31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR74Step31 d M N P) := by
  unfold kR74Step31
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 32 of `kR74` is a cast (kit). -/
theorem kR74Step32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR74Step32 d M N P) := by
  unfold kR74Step32
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 33 of `kR74` is a cast (kit). -/
theorem kR74Step33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR74Step33 d M N P) := by
  unfold kR74Step33
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 34 of `kR74` is a cast (kit). -/
theorem kR74Step34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR74Step34 d M N P) := by
  unfold kR74Step34
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR74Brick34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideBLeaf.kR74Aux2 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
