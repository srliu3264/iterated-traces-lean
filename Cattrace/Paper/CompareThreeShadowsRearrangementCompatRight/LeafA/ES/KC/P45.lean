import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.KC.P44

/-!
# rcR_sideA_leaf: the cast facts of the κ-runs, part 45 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 1 of `kR74` is a cast (kit). -/
theorem kR74Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR74Step1 d M N P) := by
  unfold kR74Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR74` is a cast (kit). -/
theorem kR74Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR74Step2 d M N P) := by
  unfold kR74Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR74` is a cast (kit). -/
theorem kR74Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR74Step3 d M N P) := by
  unfold kR74Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR74` is a cast (kit). -/
theorem kR74Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR74Step10 d M N P) := by
  unfold kR74Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR74` is a cast (kit). -/
theorem kR74Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR74Step11 d M N P) := by
  unfold kR74Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR74` is a cast (kit). -/
theorem kR74Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR74Step12 d M N P) := by
  unfold kR74Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR74` is a cast (kit). -/
theorem kR74Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR74Step15 d M N P) := by
  unfold kR74Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR74Brick15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR74Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR74` is a cast (kit). -/
theorem kR74Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR74Step16 d M N P) := by
  unfold kR74Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR74Brick16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR74Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR74` is a cast (kit). -/
theorem kR74Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR74Step17 d M N P) := by
  unfold kR74Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR74Brick17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR74Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR74` is a cast (kit). -/
theorem kR74Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR74Step21 d M N P) := by
  unfold kR74Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kR74` is a cast (kit). -/
theorem kR74Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR74Step22 d M N P) := by
  unfold kR74Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kR74` is a cast (kit). -/
theorem kR74Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR74Step23 d M N P) := by
  unfold kR74Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kR74` is a cast (kit). -/
theorem kR74Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR74Step25 d M N P) := by
  unfold kR74Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR74Brick25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcRSideALeaf.kR74Aux4 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR74` is a cast (kit). -/
theorem kR74Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR74Step27 d M N P) := by
  unfold kR74Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR74Brick27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR74Aux5 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kR74` is a cast (kit). -/
theorem kR74Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR74Step29 d M N P) := by
  unfold kR74Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 30 of `kR74` is a cast (kit). -/
theorem kR74Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR74Step30 d M N P) := by
  unfold kR74Step30
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 31 of `kR74` is a cast (kit). -/
theorem kR74Step31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR74Step31 d M N P) := by
  unfold kR74Step31
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 32 of `kR74` is a cast (kit). -/
theorem kR74Step32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR74Step32 d M N P) := by
  unfold kR74Step32
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR74Brick32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR74Aux6 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 34 of `kR74` is a cast (kit). -/
theorem kR74Step34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR74Step34 d M N P) := by
  unfold kR74Step34
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR74Brick34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR74Aux7 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR75` is a cast (kit). -/
theorem kR75Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR75Step1 d M N P) := by
  unfold kR75Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR75` is a cast (kit). -/
theorem kR75Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR75Step2 d M N P) := by
  unfold kR75Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR75` is a cast (kit). -/
theorem kR75Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR75Step9 d M N P) := by
  unfold kR75Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR75` is a cast (kit). -/
theorem kR75Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR75Step10 d M N P) := by
  unfold kR75Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR75` is a cast (kit). -/
theorem kR75Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR75Step11 d M N P) := by
  unfold kR75Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR75` is a cast (kit). -/
theorem kR75Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR75Step14 d M N P) := by
  unfold kR75Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR75Brick14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR75Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR75` is a cast (kit). -/
theorem kR75Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR75Step15 d M N P) := by
  unfold kR75Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR75Brick15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR75Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR75` is a cast (kit). -/
theorem kR75Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR75Step16 d M N P) := by
  unfold kR75Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR75Brick16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR75Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kR75` is a cast (kit). -/
theorem kR75Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR75Step20 d M N P) := by
  unfold kR75Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR75` is a cast (kit). -/
theorem kR75Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR75Step21 d M N P) := by
  unfold kR75Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kR75` is a cast (kit). -/
theorem kR75Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR75Step22 d M N P) := by
  unfold kR75Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kR75` is a cast (kit). -/
theorem kR75Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR75Step24 d M N P) := by
  unfold kR75Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR75Brick24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcRSideALeaf.kR75Aux4 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kR75` is a cast (kit). -/
theorem kR75Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR75Step26 d M N P) := by
  unfold kR75Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR75Brick26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR75Aux5 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kR75` is a cast (kit). -/
theorem kR75Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR75Step28 d M N P) := by
  unfold kR75Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kR75` is a cast (kit). -/
theorem kR75Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR75Step29 d M N P) := by
  unfold kR75Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 30 of `kR75` is a cast (kit). -/
theorem kR75Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR75Step30 d M N P) := by
  unfold kR75Step30
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 31 of `kR75` is a cast (kit). -/
theorem kR75Step31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR75Step31 d M N P) := by
  unfold kR75Step31
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR75Brick31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR75Aux6 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 33 of `kR75` is a cast (kit). -/
theorem kR75Step33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR75Step33 d M N P) := by
  unfold kR75Step33
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR75Brick33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR75Aux7 d M N P)) := by
  kit_closure


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
