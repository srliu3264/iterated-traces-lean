import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA.ES.KC.P2

/-!
# rcL_sideA_leaf: the cast facts of the κ-runs, part 3 (G4 erase+sort emitter, es_fold.py)
`<run>Step<k>_isCast`, `<run>Brick<k>_isCast` for every cast step of every κ-run (kit_closure); the squares use them.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcLSideALeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL13` is a cast (kit). -/
theorem kL13Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL13Step2 d M N P) := by
  unfold kL13Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kL13` is a cast (kit). -/
theorem kL13Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL13Step10 d M N P) := by
  unfold kL13Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kL13` is a cast (kit). -/
theorem kL13Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL13Step11 d M N P) := by
  unfold kL13Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL13Brick11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL13Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kL13` is a cast (kit). -/
theorem kL13Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL13Step13 d M N P) := by
  unfold kL13Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kL13` is a cast (kit). -/
theorem kL13Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL13Step17 d M N P) := by
  unfold kL13Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL13Brick17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideALeaf.kL13Aux2 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL14` is a cast (kit). -/
theorem kL14Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL14Step2 d M N P) := by
  unfold kL14Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kL14` is a cast (kit). -/
theorem kL14Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL14Step10 d M N P) := by
  unfold kL14Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kL14` is a cast (kit). -/
theorem kL14Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL14Step11 d M N P) := by
  unfold kL14Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kL14` is a cast (kit). -/
theorem kL14Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL14Step12 d M N P) := by
  unfold kL14Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL14Brick12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL14Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kL14` is a cast (kit). -/
theorem kL14Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL14Step14 d M N P) := by
  unfold kL14Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kL14` is a cast (kit). -/
theorem kL14Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL14Step18 d M N P) := by
  unfold kL14Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL14Brick18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideALeaf.kL14Aux2 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL15` is a cast (kit). -/
theorem kL15Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL15Step2 d M N P) := by
  unfold kL15Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kL15` is a cast (kit). -/
theorem kL15Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL15Step10 d M N P) := by
  unfold kL15Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL15Brick10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.evDual ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kL15` is a cast (kit). -/
theorem kL15Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL15Step11 d M N P) := by
  unfold kL15Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL15Brick11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL15Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kL15` is a cast (kit). -/
theorem kL15Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL15Step13 d M N P) := by
  unfold kL15Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kL15` is a cast (kit). -/
theorem kL15Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL15Step17 d M N P) := by
  unfold kL15Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL15Brick17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideALeaf.kL15Aux2 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL16` is a cast (kit). -/
theorem kL16Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL16Step2 d M N P) := by
  unfold kL16Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kL16` is a cast (kit). -/
theorem kL16Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL16Step9 d M N P) := by
  unfold kL16Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL16Brick9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.evDual (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kL16` is a cast (kit). -/
theorem kL16Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL16Step11 d M N P) := by
  unfold kL16Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kL16` is a cast (kit). -/
theorem kL16Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL16Step12 d M N P) := by
  unfold kL16Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL16Brick12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL16Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kL16` is a cast (kit). -/
theorem kL16Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL16Step14 d M N P) := by
  unfold kL16Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kL16` is a cast (kit). -/
theorem kL16Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL16Step18 d M N P) := by
  unfold kL16Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL16Brick18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideALeaf.kL16Aux2 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
