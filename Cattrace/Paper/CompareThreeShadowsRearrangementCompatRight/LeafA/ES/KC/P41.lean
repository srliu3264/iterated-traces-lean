import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.KC.P40

/-!
# rcR_sideA_leaf: the cast facts of the κ-runs, part 41 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 6 of `kR68` is a cast (kit). -/
theorem kR68Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR68Step6 d M N P) := by
  unfold kR68Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR68` is a cast (kit). -/
theorem kR68Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR68Step7 d M N P) := by
  unfold kR68Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR68Brick7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.coev (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A)))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR68` is a cast (kit). -/
theorem kR68Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR68Step9 d M N P) := by
  unfold kR68Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR68` is a cast (kit). -/
theorem kR68Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR68Step15 d M N P) := by
  unfold kR68Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR68` is a cast (kit). -/
theorem kR68Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR68Step16 d M N P) := by
  unfold kR68Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR68` is a cast (kit). -/
theorem kR68Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR68Step18 d M N P) := by
  unfold kR68Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kR68` is a cast (kit). -/
theorem kR68Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR68Step20 d M N P) := by
  unfold kR68Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR68Brick20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR68Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR68` is a cast (kit). -/
theorem kR68Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR68Step21 d M N P) := by
  unfold kR68Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR68Brick21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR68Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kR68` is a cast (kit). -/
theorem kR68Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR68Step23 d M N P) := by
  unfold kR68Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR68Brick23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR68Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kR68` is a cast (kit). -/
theorem kR68Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR68Step26 d M N P) := by
  unfold kR68Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR68` is a cast (kit). -/
theorem kR68Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR68Step27 d M N P) := by
  unfold kR68Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kR68` is a cast (kit). -/
theorem kR68Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR68Step29 d M N P) := by
  unfold kR68Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 30 of `kR68` is a cast (kit). -/
theorem kR68Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR68Step30 d M N P) := by
  unfold kR68Step30
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR68Brick30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcRSideALeaf.kR68Aux4 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 32 of `kR68` is a cast (kit). -/
theorem kR68Step32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR68Step32 d M N P) := by
  unfold kR68Step32
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR68Brick32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR68Aux5 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 34 of `kR68` is a cast (kit). -/
theorem kR68Step34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR68Step34 d M N P) := by
  unfold kR68Step34
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR68Brick34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A)))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 35 of `kR68` is a cast (kit). -/
theorem kR68Step35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR68Step35 d M N P) := by
  unfold kR68Step35
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 36 of `kR68` is a cast (kit). -/
theorem kR68Step36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR68Step36 d M N P) := by
  unfold kR68Step36
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR68Brick36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR68Aux6 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 38 of `kR68` is a cast (kit). -/
theorem kR68Step38_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR68Step38 d M N P) := by
  unfold kR68Step38
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR68Brick38_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR68Aux7 d M N P)) := by
  kit_closure


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
