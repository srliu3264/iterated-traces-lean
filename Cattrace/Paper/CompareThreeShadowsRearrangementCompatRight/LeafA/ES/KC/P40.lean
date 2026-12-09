import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.KC.P39

/-!
# rcR_sideA_leaf: the cast facts of the κ-runs, part 40 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 7 of `kR66` is a cast (kit). -/
theorem kR66Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR66Step7 d M N P) := by
  unfold kR66Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR66` is a cast (kit). -/
theorem kR66Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR66Step8 d M N P) := by
  unfold kR66Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR66` is a cast (kit). -/
theorem kR66Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR66Step9 d M N P) := by
  unfold kR66Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR66` is a cast (kit). -/
theorem kR66Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR66Step16 d M N P) := by
  unfold kR66Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR66` is a cast (kit). -/
theorem kR66Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR66Step17 d M N P) := by
  unfold kR66Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR66` is a cast (kit). -/
theorem kR66Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR66Step18 d M N P) := by
  unfold kR66Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR66` is a cast (kit). -/
theorem kR66Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR66Step21 d M N P) := by
  unfold kR66Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR66Brick21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR66Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kR66` is a cast (kit). -/
theorem kR66Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR66Step22 d M N P) := by
  unfold kR66Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR66Brick22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR66Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kR66` is a cast (kit). -/
theorem kR66Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR66Step23 d M N P) := by
  unfold kR66Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR66Brick23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR66Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR66` is a cast (kit). -/
theorem kR66Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR66Step27 d M N P) := by
  unfold kR66Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kR66` is a cast (kit). -/
theorem kR66Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR66Step28 d M N P) := by
  unfold kR66Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kR66` is a cast (kit). -/
theorem kR66Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR66Step29 d M N P) := by
  unfold kR66Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 30 of `kR66` is a cast (kit). -/
theorem kR66Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR66Step30 d M N P) := by
  unfold kR66Step30
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR66Brick30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcRSideALeaf.kR66Aux4 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 32 of `kR66` is a cast (kit). -/
theorem kR66Step32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR66Step32 d M N P) := by
  unfold kR66Step32
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR66Brick32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR66Aux5 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 34 of `kR66` is a cast (kit). -/
theorem kR66Step34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR66Step34 d M N P) := by
  unfold kR66Step34
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR66Brick34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR66Aux6 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 36 of `kR66` is a cast (kit). -/
theorem kR66Step36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR66Step36 d M N P) := by
  unfold kR66Step36
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR66Brick36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR66Aux7 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR67` is a cast (kit). -/
theorem kR67Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR67Step6 d M N P) := by
  unfold kR67Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR67` is a cast (kit). -/
theorem kR67Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR67Step8 d M N P) := by
  unfold kR67Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR67` is a cast (kit). -/
theorem kR67Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR67Step9 d M N P) := by
  unfold kR67Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR67` is a cast (kit). -/
theorem kR67Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR67Step15 d M N P) := by
  unfold kR67Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR67` is a cast (kit). -/
theorem kR67Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR67Step17 d M N P) := by
  unfold kR67Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR67` is a cast (kit). -/
theorem kR67Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR67Step18 d M N P) := by
  unfold kR67Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kR67` is a cast (kit). -/
theorem kR67Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR67Step20 d M N P) := by
  unfold kR67Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR67Brick20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR67Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kR67` is a cast (kit). -/
theorem kR67Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR67Step22 d M N P) := by
  unfold kR67Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR67Brick22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR67Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kR67` is a cast (kit). -/
theorem kR67Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR67Step23 d M N P) := by
  unfold kR67Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR67Brick23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR67Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kR67` is a cast (kit). -/
theorem kR67Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR67Step26 d M N P) := by
  unfold kR67Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kR67` is a cast (kit). -/
theorem kR67Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR67Step28 d M N P) := by
  unfold kR67Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kR67` is a cast (kit). -/
theorem kR67Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR67Step29 d M N P) := by
  unfold kR67Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 30 of `kR67` is a cast (kit). -/
theorem kR67Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR67Step30 d M N P) := by
  unfold kR67Step30
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR67Brick30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcRSideALeaf.kR67Aux4 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 32 of `kR67` is a cast (kit). -/
theorem kR67Step32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR67Step32 d M N P) := by
  unfold kR67Step32
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR67Brick32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR67Aux5 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 34 of `kR67` is a cast (kit). -/
theorem kR67Step34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR67Step34 d M N P) := by
  unfold kR67Step34
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 35 of `kR67` is a cast (kit). -/
theorem kR67Step35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR67Step35 d M N P) := by
  unfold kR67Step35
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR67Brick35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR67Aux6 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 37 of `kR67` is a cast (kit). -/
theorem kR67Step37_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR67Step37 d M N P) := by
  unfold kR67Step37
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR67Brick37_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR67Aux7 d M N P)) := by
  kit_closure


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
