import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.KC.P47

/-!
# rcR_sideA_leaf: the cast facts of the κ-runs, part 48 (G4 erase+sort emitter, es_fold.py)
`<run>Step<k>_isCast`, `<run>Brick<k>_isCast` for every cast step of every κ-run (kit_closure); the squares use them.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcRSideALeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR80` is a cast (kit). -/
theorem kR80Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR80Step4 d M N P) := by
  unfold kR80Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR80` is a cast (kit). -/
theorem kR80Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR80Step5 d M N P) := by
  unfold kR80Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR80` is a cast (kit). -/
theorem kR80Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR80Step6 d M N P) := by
  unfold kR80Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR80` is a cast (kit). -/
theorem kR80Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR80Step9 d M N P) := by
  unfold kR80Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR80Brick9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR80Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR80` is a cast (kit). -/
theorem kR80Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR80Step10 d M N P) := by
  unfold kR80Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR80Brick10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR80Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR80` is a cast (kit). -/
theorem kR80Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR80Step11 d M N P) := by
  unfold kR80Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR80Brick11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR80Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR80` is a cast (kit). -/
theorem kR80Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR80Step15 d M N P) := by
  unfold kR80Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR80` is a cast (kit). -/
theorem kR80Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR80Step16 d M N P) := by
  unfold kR80Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR80` is a cast (kit). -/
theorem kR80Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR80Step17 d M N P) := by
  unfold kR80Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kR80` is a cast (kit). -/
theorem kR80Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR80Step19 d M N P) := by
  unfold kR80Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR80Brick19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcRSideALeaf.kR80Aux4 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR80` is a cast (kit). -/
theorem kR80Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR80Step21 d M N P) := by
  unfold kR80Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR80Brick21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR80Aux5 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kR80` is a cast (kit). -/
theorem kR80Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR80Step23 d M N P) := by
  unfold kR80Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kR80` is a cast (kit). -/
theorem kR80Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR80Step24 d M N P) := by
  unfold kR80Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kR80` is a cast (kit). -/
theorem kR80Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR80Step25 d M N P) := by
  unfold kR80Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kR80` is a cast (kit). -/
theorem kR80Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR80Step26 d M N P) := by
  unfold kR80Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR80Brick26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR80Aux6 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kR80` is a cast (kit). -/
theorem kR80Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR80Step28 d M N P) := by
  unfold kR80Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR80Brick28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR80Aux7 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR81` is a cast (kit). -/
theorem kR81Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR81Step3 d M N P) := by
  unfold kR81Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR81` is a cast (kit). -/
theorem kR81Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR81Step4 d M N P) := by
  unfold kR81Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR81` is a cast (kit). -/
theorem kR81Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR81Step5 d M N P) := by
  unfold kR81Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR81` is a cast (kit). -/
theorem kR81Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR81Step8 d M N P) := by
  unfold kR81Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR81Brick8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR81Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR81` is a cast (kit). -/
theorem kR81Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR81Step9 d M N P) := by
  unfold kR81Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR81Brick9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR81Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR81` is a cast (kit). -/
theorem kR81Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR81Step10 d M N P) := by
  unfold kR81Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR81Brick10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR81Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR81` is a cast (kit). -/
theorem kR81Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR81Step14 d M N P) := by
  unfold kR81Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR81` is a cast (kit). -/
theorem kR81Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR81Step15 d M N P) := by
  unfold kR81Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR81` is a cast (kit). -/
theorem kR81Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR81Step16 d M N P) := by
  unfold kR81Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR81` is a cast (kit). -/
theorem kR81Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR81Step18 d M N P) := by
  unfold kR81Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR81Brick18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcRSideALeaf.kR81Aux4 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kR81` is a cast (kit). -/
theorem kR81Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR81Step20 d M N P) := by
  unfold kR81Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR81Brick20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR81Aux5 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kR81` is a cast (kit). -/
theorem kR81Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR81Step22 d M N P) := by
  unfold kR81Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kR81` is a cast (kit). -/
theorem kR81Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR81Step23 d M N P) := by
  unfold kR81Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kR81` is a cast (kit). -/
theorem kR81Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR81Step24 d M N P) := by
  unfold kR81Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kR81` is a cast (kit). -/
theorem kR81Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR81Step25 d M N P) := by
  unfold kR81Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR81Brick25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR81Aux6 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR81` is a cast (kit). -/
theorem kR81Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR81Step27 d M N P) := by
  unfold kR81Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR81Brick27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR81Aux7 d M N P)) := by
  kit_closure


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
