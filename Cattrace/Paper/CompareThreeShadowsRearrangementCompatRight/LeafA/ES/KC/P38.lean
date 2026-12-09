import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.KC.P37

/-!
# rcR_sideA_leaf: the cast facts of the κ-runs, part 38 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 7 of `kR62` is a cast (kit). -/
theorem kR62Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR62Step7 d M N P) := by
  unfold kR62Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR62` is a cast (kit). -/
theorem kR62Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR62Step8 d M N P) := by
  unfold kR62Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR62` is a cast (kit). -/
theorem kR62Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR62Step9 d M N P) := by
  unfold kR62Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR62` is a cast (kit). -/
theorem kR62Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR62Step16 d M N P) := by
  unfold kR62Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR62` is a cast (kit). -/
theorem kR62Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR62Step17 d M N P) := by
  unfold kR62Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR62` is a cast (kit). -/
theorem kR62Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR62Step18 d M N P) := by
  unfold kR62Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kR62` is a cast (kit). -/
theorem kR62Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR62Step20 d M N P) := by
  unfold kR62Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR62Brick20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR62Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR62` is a cast (kit). -/
theorem kR62Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR62Step21 d M N P) := by
  unfold kR62Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR62Brick21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR62Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kR62` is a cast (kit). -/
theorem kR62Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR62Step22 d M N P) := by
  unfold kR62Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR62Brick22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR62Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kR62` is a cast (kit). -/
theorem kR62Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR62Step25 d M N P) := by
  unfold kR62Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kR62` is a cast (kit). -/
theorem kR62Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR62Step26 d M N P) := by
  unfold kR62Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR62` is a cast (kit). -/
theorem kR62Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR62Step27 d M N P) := by
  unfold kR62Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kR62` is a cast (kit). -/
theorem kR62Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR62Step28 d M N P) := by
  unfold kR62Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR62Brick28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcRSideALeaf.kR62Aux4 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 31 of `kR62` is a cast (kit). -/
theorem kR62Step31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR62Step31 d M N P) := by
  unfold kR62Step31
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR62Brick31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR62Aux5 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 33 of `kR62` is a cast (kit). -/
theorem kR62Step33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR62Step33 d M N P) := by
  unfold kR62Step33
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR62Brick33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR62Aux6 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 35 of `kR62` is a cast (kit). -/
theorem kR62Step35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR62Step35 d M N P) := by
  unfold kR62Step35
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR62Brick35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR62Aux7 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR63` is a cast (kit). -/
theorem kR63Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR63Step7 d M N P) := by
  unfold kR63Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR63` is a cast (kit). -/
theorem kR63Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR63Step8 d M N P) := by
  unfold kR63Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR63` is a cast (kit). -/
theorem kR63Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR63Step9 d M N P) := by
  unfold kR63Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR63` is a cast (kit). -/
theorem kR63Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR63Step16 d M N P) := by
  unfold kR63Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR63` is a cast (kit). -/
theorem kR63Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR63Step17 d M N P) := by
  unfold kR63Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR63` is a cast (kit). -/
theorem kR63Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR63Step18 d M N P) := by
  unfold kR63Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kR63` is a cast (kit). -/
theorem kR63Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR63Step20 d M N P) := by
  unfold kR63Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR63Brick20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR63Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR63` is a cast (kit). -/
theorem kR63Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR63Step21 d M N P) := by
  unfold kR63Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR63Brick21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR63Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kR63` is a cast (kit). -/
theorem kR63Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR63Step22 d M N P) := by
  unfold kR63Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR63Brick22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR63Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kR63` is a cast (kit). -/
theorem kR63Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR63Step26 d M N P) := by
  unfold kR63Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR63` is a cast (kit). -/
theorem kR63Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR63Step27 d M N P) := by
  unfold kR63Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kR63` is a cast (kit). -/
theorem kR63Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR63Step28 d M N P) := by
  unfold kR63Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kR63` is a cast (kit). -/
theorem kR63Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR63Step29 d M N P) := by
  unfold kR63Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR63Brick29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcRSideALeaf.kR63Aux4 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 32 of `kR63` is a cast (kit). -/
theorem kR63Step32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR63Step32 d M N P) := by
  unfold kR63Step32
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR63Brick32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR63Aux5 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 34 of `kR63` is a cast (kit). -/
theorem kR63Step34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR63Step34 d M N P) := by
  unfold kR63Step34
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR63Brick34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR63Aux6 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 36 of `kR63` is a cast (kit). -/
theorem kR63Step36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR63Step36 d M N P) := by
  unfold kR63Step36
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR63Brick36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR63Aux7 d M N P)) := by
  kit_closure


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
