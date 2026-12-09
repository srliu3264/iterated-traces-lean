import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafB.ES.KC.P46

/-!
# rcL_sideB_leaf: the cast facts of the κ-runs, part 47 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 3 of `kR75` is a cast (kit). -/
theorem kR75Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR75Step3 d M N P) := by
  unfold kR75Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR75` is a cast (kit). -/
theorem kR75Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR75Step4 d M N P) := by
  unfold kR75Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR75` is a cast (kit). -/
theorem kR75Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR75Step5 d M N P) := by
  unfold kR75Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR75` is a cast (kit). -/
theorem kR75Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR75Step6 d M N P) := by
  unfold kR75Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR75` is a cast (kit). -/
theorem kR75Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR75Step7 d M N P) := by
  unfold kR75Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR75` is a cast (kit). -/
theorem kR75Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR75Step8 d M N P) := by
  unfold kR75Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR75` is a cast (kit). -/
theorem kR75Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR75Step9 d M N P) := by
  unfold kR75Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR75` is a cast (kit). -/
theorem kR75Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR75Step10 d M N P) := by
  unfold kR75Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR75` is a cast (kit). -/
theorem kR75Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR75Step11 d M N P) := by
  unfold kR75Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR75` is a cast (kit). -/
theorem kR75Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR75Step12 d M N P) := by
  unfold kR75Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR75` is a cast (kit). -/
theorem kR75Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR75Step17 d M N P) := by
  unfold kR75Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR75Brick17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR75Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kR75` is a cast (kit). -/
theorem kR75Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR75Step19 d M N P) := by
  unfold kR75Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kR75` is a cast (kit). -/
theorem kR75Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR75Step23 d M N P) := by
  unfold kR75Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kR75` is a cast (kit). -/
theorem kR75Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR75Step24 d M N P) := by
  unfold kR75Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kR75` is a cast (kit). -/
theorem kR75Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR75Step25 d M N P) := by
  unfold kR75Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kR75` is a cast (kit). -/
theorem kR75Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR75Step26 d M N P) := by
  unfold kR75Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR75` is a cast (kit). -/
theorem kR75Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR75Step27 d M N P) := by
  unfold kR75Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kR75` is a cast (kit). -/
theorem kR75Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR75Step28 d M N P) := by
  unfold kR75Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kR75` is a cast (kit). -/
theorem kR75Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR75Step29 d M N P) := by
  unfold kR75Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 30 of `kR75` is a cast (kit). -/
theorem kR75Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR75Step30 d M N P) := by
  unfold kR75Step30
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 31 of `kR75` is a cast (kit). -/
theorem kR75Step31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR75Step31 d M N P) := by
  unfold kR75Step31
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 32 of `kR75` is a cast (kit). -/
theorem kR75Step32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR75Step32 d M N P) := by
  unfold kR75Step32
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 33 of `kR75` is a cast (kit). -/
theorem kR75Step33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR75Step33 d M N P) := by
  unfold kR75Step33
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR75Brick33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideBLeaf.kR75Aux2 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR76` is a cast (kit). -/
theorem kR76Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR76Step2 d M N P) := by
  unfold kR76Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR76` is a cast (kit). -/
theorem kR76Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR76Step3 d M N P) := by
  unfold kR76Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR76` is a cast (kit). -/
theorem kR76Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR76Step4 d M N P) := by
  unfold kR76Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR76` is a cast (kit). -/
theorem kR76Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR76Step5 d M N P) := by
  unfold kR76Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR76` is a cast (kit). -/
theorem kR76Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR76Step6 d M N P) := by
  unfold kR76Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR76` is a cast (kit). -/
theorem kR76Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR76Step7 d M N P) := by
  unfold kR76Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR76` is a cast (kit). -/
theorem kR76Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR76Step8 d M N P) := by
  unfold kR76Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR76` is a cast (kit). -/
theorem kR76Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR76Step9 d M N P) := by
  unfold kR76Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR76` is a cast (kit). -/
theorem kR76Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR76Step10 d M N P) := by
  unfold kR76Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR76` is a cast (kit). -/
theorem kR76Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR76Step11 d M N P) := by
  unfold kR76Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR76` is a cast (kit). -/
theorem kR76Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR76Step16 d M N P) := by
  unfold kR76Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR76Brick16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR76Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR76` is a cast (kit). -/
theorem kR76Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR76Step18 d M N P) := by
  unfold kR76Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kR76` is a cast (kit). -/
theorem kR76Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR76Step22 d M N P) := by
  unfold kR76Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kR76` is a cast (kit). -/
theorem kR76Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR76Step23 d M N P) := by
  unfold kR76Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kR76` is a cast (kit). -/
theorem kR76Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR76Step24 d M N P) := by
  unfold kR76Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kR76` is a cast (kit). -/
theorem kR76Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR76Step25 d M N P) := by
  unfold kR76Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kR76` is a cast (kit). -/
theorem kR76Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR76Step26 d M N P) := by
  unfold kR76Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR76` is a cast (kit). -/
theorem kR76Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR76Step27 d M N P) := by
  unfold kR76Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kR76` is a cast (kit). -/
theorem kR76Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR76Step28 d M N P) := by
  unfold kR76Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kR76` is a cast (kit). -/
theorem kR76Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR76Step29 d M N P) := by
  unfold kR76Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 30 of `kR76` is a cast (kit). -/
theorem kR76Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR76Step30 d M N P) := by
  unfold kR76Step30
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 31 of `kR76` is a cast (kit). -/
theorem kR76Step31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR76Step31 d M N P) := by
  unfold kR76Step31
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 32 of `kR76` is a cast (kit). -/
theorem kR76Step32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR76Step32 d M N P) := by
  unfold kR76Step32
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR76Brick32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideBLeaf.kR76Aux2 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
