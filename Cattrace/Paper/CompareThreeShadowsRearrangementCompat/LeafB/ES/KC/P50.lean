import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafB.ES.KC.P49

/-!
# rcL_sideB_leaf: the cast facts of the κ-runs, part 50 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 1 of `kR81` is a cast (kit). -/
theorem kR81Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR81Step1 d M N P) := by
  unfold kR81Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR81` is a cast (kit). -/
theorem kR81Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR81Step2 d M N P) := by
  unfold kR81Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR81` is a cast (kit). -/
theorem kR81Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR81Step3 d M N P) := by
  unfold kR81Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR81` is a cast (kit). -/
theorem kR81Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR81Step4 d M N P) := by
  unfold kR81Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR81` is a cast (kit). -/
theorem kR81Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR81Step5 d M N P) := by
  unfold kR81Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR81` is a cast (kit). -/
theorem kR81Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR81Step6 d M N P) := by
  unfold kR81Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR81` is a cast (kit). -/
theorem kR81Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR81Step11 d M N P) := by
  unfold kR81Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR81Brick11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR81Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR81` is a cast (kit). -/
theorem kR81Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR81Step13 d M N P) := by
  unfold kR81Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR81` is a cast (kit). -/
theorem kR81Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR81Step17 d M N P) := by
  unfold kR81Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR81` is a cast (kit). -/
theorem kR81Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR81Step18 d M N P) := by
  unfold kR81Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kR81` is a cast (kit). -/
theorem kR81Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR81Step19 d M N P) := by
  unfold kR81Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kR81` is a cast (kit). -/
theorem kR81Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR81Step20 d M N P) := by
  unfold kR81Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR81` is a cast (kit). -/
theorem kR81Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR81Step21 d M N P) := by
  unfold kR81Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kR81` is a cast (kit). -/
theorem kR81Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR81Step22 d M N P) := by
  unfold kR81Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kR81` is a cast (kit). -/
theorem kR81Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR81Step23 d M N P) := by
  unfold kR81Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kR81` is a cast (kit). -/
theorem kR81Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR81Step24 d M N P) := by
  unfold kR81Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kR81` is a cast (kit). -/
theorem kR81Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR81Step25 d M N P) := by
  unfold kR81Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kR81` is a cast (kit). -/
theorem kR81Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR81Step26 d M N P) := by
  unfold kR81Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR81` is a cast (kit). -/
theorem kR81Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR81Step27 d M N P) := by
  unfold kR81Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR81Brick27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideBLeaf.kR81Aux2 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR82` is a cast (kit). -/
theorem kR82Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR82Step1 d M N P) := by
  unfold kR82Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR82` is a cast (kit). -/
theorem kR82Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR82Step2 d M N P) := by
  unfold kR82Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR82` is a cast (kit). -/
theorem kR82Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR82Step3 d M N P) := by
  unfold kR82Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR82` is a cast (kit). -/
theorem kR82Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR82Step4 d M N P) := by
  unfold kR82Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR82` is a cast (kit). -/
theorem kR82Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR82Step5 d M N P) := by
  unfold kR82Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR82` is a cast (kit). -/
theorem kR82Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR82Step10 d M N P) := by
  unfold kR82Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR82Brick10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR82Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR82` is a cast (kit). -/
theorem kR82Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR82Step12 d M N P) := by
  unfold kR82Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR82` is a cast (kit). -/
theorem kR82Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR82Step16 d M N P) := by
  unfold kR82Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR82` is a cast (kit). -/
theorem kR82Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR82Step17 d M N P) := by
  unfold kR82Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR82` is a cast (kit). -/
theorem kR82Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR82Step18 d M N P) := by
  unfold kR82Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kR82` is a cast (kit). -/
theorem kR82Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR82Step19 d M N P) := by
  unfold kR82Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kR82` is a cast (kit). -/
theorem kR82Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR82Step20 d M N P) := by
  unfold kR82Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR82` is a cast (kit). -/
theorem kR82Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR82Step21 d M N P) := by
  unfold kR82Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kR82` is a cast (kit). -/
theorem kR82Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR82Step22 d M N P) := by
  unfold kR82Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kR82` is a cast (kit). -/
theorem kR82Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR82Step23 d M N P) := by
  unfold kR82Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kR82` is a cast (kit). -/
theorem kR82Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR82Step24 d M N P) := by
  unfold kR82Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kR82` is a cast (kit). -/
theorem kR82Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR82Step25 d M N P) := by
  unfold kR82Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kR82` is a cast (kit). -/
theorem kR82Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR82Step26 d M N P) := by
  unfold kR82Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR82Brick26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideBLeaf.kR82Aux2 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
