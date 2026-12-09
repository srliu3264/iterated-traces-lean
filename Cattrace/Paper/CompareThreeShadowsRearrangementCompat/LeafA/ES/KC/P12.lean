import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA.ES.KC.P11

/-!
# rcL_sideA_leaf: the cast facts of the κ-runs, part 12 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 2 of `kL27` is a cast (kit). -/
theorem kL27Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL27Step2 d M N P) := by
  unfold kL27Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL27` is a cast (kit). -/
theorem kL27Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL27Step8 d M N P) := by
  unfold kL27Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kL27` is a cast (kit). -/
theorem kL27Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL27Step9 d M N P) := by
  unfold kL27Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL27Brick9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.evDual ((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ (A ⊗ (A ⊗ d.dual)))))) ≫ (assocInv A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (A ⊗ d.dual)))))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (A ⊗ d.dual))))) ≫ (((braid (A ⊗ d.dual) (A ⊗ d.dual)) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (A ⊗ d.dual)))) ≫ ((assoc (A ⊗ d.dual) (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (A ⊗ d.dual)))) ≫ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (A ⊗ d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ (A ⊗ d.dual))))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kL27` is a cast (kit). -/
theorem kL27Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL27Step10 d M N P) := by
  unfold kL27Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kL27` is a cast (kit). -/
theorem kL27Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL27Step11 d M N P) := by
  unfold kL27Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kL27` is a cast (kit). -/
theorem kL27Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL27Step14 d M N P) := by
  unfold kL27Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL27Brick14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL27Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kL27` is a cast (kit). -/
theorem kL27Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL27Step15 d M N P) := by
  unfold kL27Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL27Brick15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL27Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kL27` is a cast (kit). -/
theorem kL27Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL27Step16 d M N P) := by
  unfold kL27Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL27Brick16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideALeaf.kL27Aux3 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))).symm ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (assoc d.dual A (A ⊗ d.dual))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kL27` is a cast (kit). -/
theorem kL27Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL27Step17 d M N P) := by
  unfold kL27Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL27Brick17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A)))) ≫ (assocInv A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ d.dual) (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (A ⊗ d.dual) (A ⊗ d.dual) (d.dual ⊗ A)) ≫ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))) (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))) ≪≫ (RcLSideALeaf.kL27Aux4 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))).symm (((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A)))) ≫ (assocInv A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ d.dual) (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (A ⊗ d.dual) (A ⊗ d.dual) (d.dual ⊗ A)) ≫ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kL27` is a cast (kit). -/
theorem kL27Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL27Step18 d M N P) := by
  unfold kL27Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL27Brick18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((𝟙 d.dual ⊗ₘ (assocInv d.dual A (A ⊗ d.dual))) ≫ ((assocInv d.dual (d.dual ⊗ A) (A ⊗ d.dual)) ≫ (((braid d.dual (d.dual ⊗ A)) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc (d.dual ⊗ A) d.dual (A ⊗ d.dual)) ≫ (assoc d.dual A (d.dual ⊗ (A ⊗ d.dual))))))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm))))) ≪≫ (RcLSideALeaf.kL27Aux5 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, d.dual)).symm))))).symm ((𝟙 d.dual ⊗ₘ (assocInv d.dual A (A ⊗ d.dual))) ≫ ((assocInv d.dual (d.dual ⊗ A) (A ⊗ d.dual)) ≫ (((braid d.dual (d.dual ⊗ A)) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc (d.dual ⊗ A) d.dual (A ⊗ d.dual)) ≫ (assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kL27` is a cast (kit). -/
theorem kL27Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL27Step19 d M N P) := by
  unfold kL27Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL27Brick19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL27Aux6 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kL27` is a cast (kit). -/
theorem kL27Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL27Step20 d M N P) := by
  unfold kL27Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL27Brick20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (assoc d.dual A (A ⊗ d.dual)))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, d.dual)).symm)))) ≪≫ (RcLSideALeaf.kL27Aux7 d M N P).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kL27` is a cast (kit). -/
theorem kL27Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL27Step21 d M N P) := by
  unfold kL27Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL27Brick21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL27Aux8 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kL27` is a cast (kit). -/
theorem kL27Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL27Step22 d M N P) := by
  unfold kL27Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL27Brick22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL27Aux9 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kL27` is a cast (kit). -/
theorem kL27Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL27Step24 d M N P) := by
  unfold kL27Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kL27` is a cast (kit). -/
theorem kL27Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL27Step28 d M N P) := by
  unfold kL27Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kL27` is a cast (kit). -/
theorem kL27Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL27Step29 d M N P) := by
  unfold kL27Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 30 of `kL27` is a cast (kit). -/
theorem kL27Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL27Step30 d M N P) := by
  unfold kL27Step30
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 31 of `kL27` is a cast (kit). -/
theorem kL27Step31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL27Step31 d M N P) := by
  unfold kL27Step31
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 32 of `kL27` is a cast (kit). -/
theorem kL27Step32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL27Step32 d M N P) := by
  unfold kL27Step32
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL27Brick32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideALeaf.kL27Aux10 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
