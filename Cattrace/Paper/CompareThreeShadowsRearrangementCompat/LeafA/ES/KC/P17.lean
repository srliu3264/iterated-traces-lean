import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA.ES.KC.P16

/-!
# rcL_sideA_leaf: the cast facts of the κ-runs, part 17 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 2 of `kL33` is a cast (kit). -/
theorem kL33Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL33Step2 d M N P) := by
  unfold kL33Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL33` is a cast (kit). -/
theorem kL33Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL33Step6 d M N P) := by
  unfold kL33Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL33` is a cast (kit). -/
theorem kL33Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL33Step7 d M N P) := by
  unfold kL33Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kL33` is a cast (kit). -/
theorem kL33Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL33Step9 d M N P) := by
  unfold kL33Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kL33` is a cast (kit). -/
theorem kL33Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL33Step10 d M N P) := by
  unfold kL33Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kL33` is a cast (kit). -/
theorem kL33Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL33Step14 d M N P) := by
  unfold kL33Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL33Brick14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (assoc d.dual A (A ⊗ d.dual)))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, d.dual)).symm)))) ≪≫ (RcLSideALeaf.kL33Aux1 d M N P).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kL33` is a cast (kit). -/
theorem kL33Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL33Step15 d M N P) := by
  unfold kL33Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL33Brick15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL33Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kL33` is a cast (kit). -/
theorem kL33Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL33Step16 d M N P) := by
  unfold kL33Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL33Brick16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL33Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kL33` is a cast (kit). -/
theorem kL33Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL33Step18 d M N P) := by
  unfold kL33Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kL33` is a cast (kit). -/
theorem kL33Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL33Step22 d M N P) := by
  unfold kL33Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kL33` is a cast (kit). -/
theorem kL33Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL33Step23 d M N P) := by
  unfold kL33Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kL33` is a cast (kit). -/
theorem kL33Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL33Step24 d M N P) := by
  unfold kL33Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kL33` is a cast (kit). -/
theorem kL33Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL33Step25 d M N P) := by
  unfold kL33Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kL33` is a cast (kit). -/
theorem kL33Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL33Step26 d M N P) := by
  unfold kL33Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL33Brick26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideALeaf.kL33Aux4 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL34` is a cast (kit). -/
theorem kL34Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL34Step2 d M N P) := by
  unfold kL34Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL34` is a cast (kit). -/
theorem kL34Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL34Step6 d M N P) := by
  unfold kL34Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL34` is a cast (kit). -/
theorem kL34Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL34Step7 d M N P) := by
  unfold kL34Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL34` is a cast (kit). -/
theorem kL34Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL34Step8 d M N P) := by
  unfold kL34Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kL34` is a cast (kit). -/
theorem kL34Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL34Step10 d M N P) := by
  unfold kL34Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kL34` is a cast (kit). -/
theorem kL34Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL34Step14 d M N P) := by
  unfold kL34Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL34Brick14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL34Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kL34` is a cast (kit). -/
theorem kL34Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL34Step15 d M N P) := by
  unfold kL34Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL34Brick15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL34Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kL34` is a cast (kit). -/
theorem kL34Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL34Step17 d M N P) := by
  unfold kL34Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kL34` is a cast (kit). -/
theorem kL34Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL34Step21 d M N P) := by
  unfold kL34Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kL34` is a cast (kit). -/
theorem kL34Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL34Step22 d M N P) := by
  unfold kL34Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kL34` is a cast (kit). -/
theorem kL34Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL34Step23 d M N P) := by
  unfold kL34Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kL34` is a cast (kit). -/
theorem kL34Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL34Step24 d M N P) := by
  unfold kL34Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kL34` is a cast (kit). -/
theorem kL34Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL34Step25 d M N P) := by
  unfold kL34Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL34Brick25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideALeaf.kL34Aux3 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL35` is a cast (kit). -/
theorem kL35Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL35Step2 d M N P) := by
  unfold kL35Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL35` is a cast (kit). -/
theorem kL35Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL35Step6 d M N P) := by
  unfold kL35Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL35` is a cast (kit). -/
theorem kL35Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL35Step7 d M N P) := by
  unfold kL35Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL35` is a cast (kit). -/
theorem kL35Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL35Step8 d M N P) := by
  unfold kL35Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kL35` is a cast (kit). -/
theorem kL35Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL35Step9 d M N P) := by
  unfold kL35Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kL35` is a cast (kit). -/
theorem kL35Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL35Step14 d M N P) := by
  unfold kL35Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL35Brick14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL35Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kL35` is a cast (kit). -/
theorem kL35Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL35Step16 d M N P) := by
  unfold kL35Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kL35` is a cast (kit). -/
theorem kL35Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL35Step20 d M N P) := by
  unfold kL35Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kL35` is a cast (kit). -/
theorem kL35Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL35Step21 d M N P) := by
  unfold kL35Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kL35` is a cast (kit). -/
theorem kL35Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL35Step22 d M N P) := by
  unfold kL35Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kL35` is a cast (kit). -/
theorem kL35Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL35Step23 d M N P) := by
  unfold kL35Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kL35` is a cast (kit). -/
theorem kL35Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL35Step24 d M N P) := by
  unfold kL35Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL35Brick24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideALeaf.kL35Aux2 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
