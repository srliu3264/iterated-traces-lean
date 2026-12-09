import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA.ES.KC.P12

/-!
# rcL_sideA_leaf: the cast facts of the κ-runs, part 13 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 2 of `kL28` is a cast (kit). -/
theorem kL28Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL28Step2 d M N P) := by
  unfold kL28Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL28` is a cast (kit). -/
theorem kL28Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL28Step7 d M N P) := by
  unfold kL28Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kL28` is a cast (kit). -/
theorem kL28Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL28Step9 d M N P) := by
  unfold kL28Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kL28` is a cast (kit). -/
theorem kL28Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL28Step10 d M N P) := by
  unfold kL28Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kL28` is a cast (kit). -/
theorem kL28Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL28Step11 d M N P) := by
  unfold kL28Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kL28` is a cast (kit). -/
theorem kL28Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL28Step14 d M N P) := by
  unfold kL28Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL28Brick14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL28Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kL28` is a cast (kit). -/
theorem kL28Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL28Step15 d M N P) := by
  unfold kL28Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL28Brick15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideALeaf.kL28Aux2 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))).symm ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (assoc d.dual A (A ⊗ d.dual))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kL28` is a cast (kit). -/
theorem kL28Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL28Step16 d M N P) := by
  unfold kL28Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL28Brick16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A)))) ≫ (assocInv A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ d.dual) (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (A ⊗ d.dual) (A ⊗ d.dual) (d.dual ⊗ A)) ≫ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))) (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))) ≪≫ (RcLSideALeaf.kL28Aux3 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))).symm (((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A)))) ≫ (assocInv A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ d.dual) (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (A ⊗ d.dual) (A ⊗ d.dual) (d.dual ⊗ A)) ≫ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kL28` is a cast (kit). -/
theorem kL28Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL28Step17 d M N P) := by
  unfold kL28Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL28Brick17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((𝟙 d.dual ⊗ₘ (assocInv d.dual A (A ⊗ d.dual))) ≫ ((assocInv d.dual (d.dual ⊗ A) (A ⊗ d.dual)) ≫ (((braid d.dual (d.dual ⊗ A)) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc (d.dual ⊗ A) d.dual (A ⊗ d.dual)) ≫ (assoc d.dual A (d.dual ⊗ (A ⊗ d.dual))))))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm))))) ≪≫ (RcLSideALeaf.kL28Aux4 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, d.dual)).symm))))).symm ((𝟙 d.dual ⊗ₘ (assocInv d.dual A (A ⊗ d.dual))) ≫ ((assocInv d.dual (d.dual ⊗ A) (A ⊗ d.dual)) ≫ (((braid d.dual (d.dual ⊗ A)) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc (d.dual ⊗ A) d.dual (A ⊗ d.dual)) ≫ (assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kL28` is a cast (kit). -/
theorem kL28Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL28Step18 d M N P) := by
  unfold kL28Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL28Brick18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL28Aux5 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kL28` is a cast (kit). -/
theorem kL28Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL28Step19 d M N P) := by
  unfold kL28Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL28Brick19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (assoc d.dual A (A ⊗ d.dual)))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, d.dual)).symm)))) ≪≫ (RcLSideALeaf.kL28Aux6 d M N P).symm) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kL28` is a cast (kit). -/
theorem kL28Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL28Step20 d M N P) := by
  unfold kL28Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL28Brick20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL28Aux7 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kL28` is a cast (kit). -/
theorem kL28Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL28Step21 d M N P) := by
  unfold kL28Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL28Brick21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL28Aux8 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kL28` is a cast (kit). -/
theorem kL28Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL28Step23 d M N P) := by
  unfold kL28Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kL28` is a cast (kit). -/
theorem kL28Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL28Step27 d M N P) := by
  unfold kL28Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kL28` is a cast (kit). -/
theorem kL28Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL28Step28 d M N P) := by
  unfold kL28Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kL28` is a cast (kit). -/
theorem kL28Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL28Step29 d M N P) := by
  unfold kL28Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 30 of `kL28` is a cast (kit). -/
theorem kL28Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL28Step30 d M N P) := by
  unfold kL28Step30
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 31 of `kL28` is a cast (kit). -/
theorem kL28Step31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL28Step31 d M N P) := by
  unfold kL28Step31
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL28Brick31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideALeaf.kL28Aux9 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
