import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafB.ES.KC.P48

/-!
# rcL_sideB_leaf: the cast facts of the κ-runs, part 49 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 1 of `kR79` is a cast (kit). -/
theorem kR79Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR79Step1 d M N P) := by
  unfold kR79Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR79` is a cast (kit). -/
theorem kR79Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR79Step2 d M N P) := by
  unfold kR79Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR79` is a cast (kit). -/
theorem kR79Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR79Step3 d M N P) := by
  unfold kR79Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR79` is a cast (kit). -/
theorem kR79Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR79Step4 d M N P) := by
  unfold kR79Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR79` is a cast (kit). -/
theorem kR79Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR79Step5 d M N P) := by
  unfold kR79Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR79` is a cast (kit). -/
theorem kR79Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR79Step6 d M N P) := by
  unfold kR79Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR79` is a cast (kit). -/
theorem kR79Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR79Step7 d M N P) := by
  unfold kR79Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR79` is a cast (kit). -/
theorem kR79Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR79Step8 d M N P) := by
  unfold kR79Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR79` is a cast (kit). -/
theorem kR79Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR79Step13 d M N P) := by
  unfold kR79Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR79Brick13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR79Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR79` is a cast (kit). -/
theorem kR79Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR79Step15 d M N P) := by
  unfold kR79Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kR79` is a cast (kit). -/
theorem kR79Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR79Step19 d M N P) := by
  unfold kR79Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kR79` is a cast (kit). -/
theorem kR79Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR79Step20 d M N P) := by
  unfold kR79Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR79` is a cast (kit). -/
theorem kR79Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR79Step21 d M N P) := by
  unfold kR79Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kR79` is a cast (kit). -/
theorem kR79Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR79Step22 d M N P) := by
  unfold kR79Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kR79` is a cast (kit). -/
theorem kR79Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR79Step23 d M N P) := by
  unfold kR79Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kR79` is a cast (kit). -/
theorem kR79Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR79Step24 d M N P) := by
  unfold kR79Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kR79` is a cast (kit). -/
theorem kR79Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR79Step25 d M N P) := by
  unfold kR79Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kR79` is a cast (kit). -/
theorem kR79Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR79Step26 d M N P) := by
  unfold kR79Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR79` is a cast (kit). -/
theorem kR79Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR79Step27 d M N P) := by
  unfold kR79Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kR79` is a cast (kit). -/
theorem kR79Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR79Step28 d M N P) := by
  unfold kR79Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kR79` is a cast (kit). -/
theorem kR79Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR79Step29 d M N P) := by
  unfold kR79Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR79Brick29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideBLeaf.kR79Aux2 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR80` is a cast (kit). -/
theorem kR80Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR80Step1 d M N P) := by
  unfold kR80Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR80` is a cast (kit). -/
theorem kR80Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR80Step2 d M N P) := by
  unfold kR80Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR80` is a cast (kit). -/
theorem kR80Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR80Step3 d M N P) := by
  unfold kR80Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR80` is a cast (kit). -/
theorem kR80Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR80Step4 d M N P) := by
  unfold kR80Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR80` is a cast (kit). -/
theorem kR80Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR80Step5 d M N P) := by
  unfold kR80Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR80` is a cast (kit). -/
theorem kR80Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR80Step6 d M N P) := by
  unfold kR80Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR80` is a cast (kit). -/
theorem kR80Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR80Step7 d M N P) := by
  unfold kR80Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR80` is a cast (kit). -/
theorem kR80Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR80Step12 d M N P) := by
  unfold kR80Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR80Brick12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR80Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR80` is a cast (kit). -/
theorem kR80Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR80Step14 d M N P) := by
  unfold kR80Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR80` is a cast (kit). -/
theorem kR80Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR80Step18 d M N P) := by
  unfold kR80Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kR80` is a cast (kit). -/
theorem kR80Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR80Step19 d M N P) := by
  unfold kR80Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kR80` is a cast (kit). -/
theorem kR80Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR80Step20 d M N P) := by
  unfold kR80Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR80` is a cast (kit). -/
theorem kR80Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR80Step21 d M N P) := by
  unfold kR80Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kR80` is a cast (kit). -/
theorem kR80Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR80Step22 d M N P) := by
  unfold kR80Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kR80` is a cast (kit). -/
theorem kR80Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR80Step23 d M N P) := by
  unfold kR80Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kR80` is a cast (kit). -/
theorem kR80Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR80Step24 d M N P) := by
  unfold kR80Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kR80` is a cast (kit). -/
theorem kR80Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR80Step25 d M N P) := by
  unfold kR80Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kR80` is a cast (kit). -/
theorem kR80Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR80Step26 d M N P) := by
  unfold kR80Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR80` is a cast (kit). -/
theorem kR80Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR80Step27 d M N P) := by
  unfold kR80Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kR80` is a cast (kit). -/
theorem kR80Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR80Step28 d M N P) := by
  unfold kR80Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR80Brick28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideBLeaf.kR80Aux2 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
