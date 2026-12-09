import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafB.ES.KC.P47

/-!
# rcL_sideB_leaf: the cast facts of the κ-runs, part 48 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 1 of `kR77` is a cast (kit). -/
theorem kR77Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR77Step1 d M N P) := by
  unfold kR77Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR77` is a cast (kit). -/
theorem kR77Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR77Step2 d M N P) := by
  unfold kR77Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR77` is a cast (kit). -/
theorem kR77Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR77Step3 d M N P) := by
  unfold kR77Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR77` is a cast (kit). -/
theorem kR77Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR77Step4 d M N P) := by
  unfold kR77Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR77` is a cast (kit). -/
theorem kR77Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR77Step5 d M N P) := by
  unfold kR77Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR77` is a cast (kit). -/
theorem kR77Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR77Step6 d M N P) := by
  unfold kR77Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR77` is a cast (kit). -/
theorem kR77Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR77Step7 d M N P) := by
  unfold kR77Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR77` is a cast (kit). -/
theorem kR77Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR77Step8 d M N P) := by
  unfold kR77Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR77` is a cast (kit). -/
theorem kR77Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR77Step9 d M N P) := by
  unfold kR77Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR77` is a cast (kit). -/
theorem kR77Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR77Step10 d M N P) := by
  unfold kR77Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR77` is a cast (kit). -/
theorem kR77Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR77Step15 d M N P) := by
  unfold kR77Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR77Brick15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR77Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR77` is a cast (kit). -/
theorem kR77Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR77Step17 d M N P) := by
  unfold kR77Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR77` is a cast (kit). -/
theorem kR77Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR77Step21 d M N P) := by
  unfold kR77Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kR77` is a cast (kit). -/
theorem kR77Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR77Step22 d M N P) := by
  unfold kR77Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kR77` is a cast (kit). -/
theorem kR77Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR77Step23 d M N P) := by
  unfold kR77Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kR77` is a cast (kit). -/
theorem kR77Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR77Step24 d M N P) := by
  unfold kR77Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kR77` is a cast (kit). -/
theorem kR77Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR77Step25 d M N P) := by
  unfold kR77Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kR77` is a cast (kit). -/
theorem kR77Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR77Step26 d M N P) := by
  unfold kR77Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR77` is a cast (kit). -/
theorem kR77Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR77Step27 d M N P) := by
  unfold kR77Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kR77` is a cast (kit). -/
theorem kR77Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR77Step28 d M N P) := by
  unfold kR77Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kR77` is a cast (kit). -/
theorem kR77Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR77Step29 d M N P) := by
  unfold kR77Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 30 of `kR77` is a cast (kit). -/
theorem kR77Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR77Step30 d M N P) := by
  unfold kR77Step30
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 31 of `kR77` is a cast (kit). -/
theorem kR77Step31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR77Step31 d M N P) := by
  unfold kR77Step31
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR77Brick31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideBLeaf.kR77Aux2 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR78` is a cast (kit). -/
theorem kR78Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR78Step1 d M N P) := by
  unfold kR78Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR78` is a cast (kit). -/
theorem kR78Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR78Step2 d M N P) := by
  unfold kR78Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR78` is a cast (kit). -/
theorem kR78Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR78Step3 d M N P) := by
  unfold kR78Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR78` is a cast (kit). -/
theorem kR78Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR78Step4 d M N P) := by
  unfold kR78Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR78` is a cast (kit). -/
theorem kR78Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR78Step5 d M N P) := by
  unfold kR78Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR78` is a cast (kit). -/
theorem kR78Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR78Step6 d M N P) := by
  unfold kR78Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR78` is a cast (kit). -/
theorem kR78Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR78Step7 d M N P) := by
  unfold kR78Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR78` is a cast (kit). -/
theorem kR78Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR78Step8 d M N P) := by
  unfold kR78Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR78` is a cast (kit). -/
theorem kR78Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR78Step9 d M N P) := by
  unfold kR78Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR78` is a cast (kit). -/
theorem kR78Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR78Step14 d M N P) := by
  unfold kR78Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR78Brick14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR78Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR78` is a cast (kit). -/
theorem kR78Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR78Step16 d M N P) := by
  unfold kR78Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kR78` is a cast (kit). -/
theorem kR78Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR78Step20 d M N P) := by
  unfold kR78Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR78` is a cast (kit). -/
theorem kR78Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR78Step21 d M N P) := by
  unfold kR78Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kR78` is a cast (kit). -/
theorem kR78Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR78Step22 d M N P) := by
  unfold kR78Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kR78` is a cast (kit). -/
theorem kR78Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR78Step23 d M N P) := by
  unfold kR78Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kR78` is a cast (kit). -/
theorem kR78Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR78Step24 d M N P) := by
  unfold kR78Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kR78` is a cast (kit). -/
theorem kR78Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR78Step25 d M N P) := by
  unfold kR78Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kR78` is a cast (kit). -/
theorem kR78Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR78Step26 d M N P) := by
  unfold kR78Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR78` is a cast (kit). -/
theorem kR78Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR78Step27 d M N P) := by
  unfold kR78Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kR78` is a cast (kit). -/
theorem kR78Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR78Step28 d M N P) := by
  unfold kR78Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kR78` is a cast (kit). -/
theorem kR78Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR78Step29 d M N P) := by
  unfold kR78Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 30 of `kR78` is a cast (kit). -/
theorem kR78Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR78Step30 d M N P) := by
  unfold kR78Step30
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR78Brick30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideBLeaf.kR78Aux2 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
