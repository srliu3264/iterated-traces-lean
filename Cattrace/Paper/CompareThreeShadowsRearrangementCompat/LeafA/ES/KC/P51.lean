import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA.ES.KC.P50

/-!
# rcL_sideA_leaf: the cast facts of the κ-runs, part 51 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 10 of `kR37` is a cast (kit). -/
theorem kR37Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR37Step10 d M N P) := by
  unfold kR37Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR37` is a cast (kit). -/
theorem kR37Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR37Step13 d M N P) := by
  unfold kR37Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR37Brick13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (braid d.dual A) (topInsertUnnest A d.dual d.coev) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality (braid d.dual A)) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (assoc A d.dual (A ⊗ d.dual))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ A)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.coev).symm (assoc A d.dual (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.coev) (RcLSideALeaf.kR37Aux1 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual A d.coev).symm (((assocInv d.dual A (A ⊗ d.dual)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR37` is a cast (kit). -/
theorem kR37Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR37Step18 d M N P) := by
  unfold kR37Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR37Brick18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR37Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kR37` is a cast (kit). -/
theorem kR37Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR37Step20 d M N P) := by
  unfold kR37Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR37Brick20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR37Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kR37` is a cast (kit). -/
theorem kR37Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR37Step23 d M N P) := by
  unfold kR37Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR37Brick23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))) ≪≫ (RcLSideALeaf.kR37Aux4 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))).symm (((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kR37` is a cast (kit). -/
theorem kR37Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR37Step26 d M N P) := by
  unfold kR37Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR37Brick26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR37Aux5 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kR37` is a cast (kit). -/
theorem kR37Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR37Step29 d M N P) := by
  unfold kR37Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR37Brick29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR37Aux6 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR38` is a cast (kit). -/
theorem kR38Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR38Step10 d M N P) := by
  unfold kR38Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR38` is a cast (kit). -/
theorem kR38Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR38Step13 d M N P) := by
  unfold kR38Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR38Brick13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (braid d.dual A) (topInsertUnnest A d.dual d.coev) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality (braid d.dual A)) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (assoc A d.dual (A ⊗ d.dual))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ A)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.coev).symm (assoc A d.dual (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.coev) (RcLSideALeaf.kR38Aux1 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual A d.coev).symm (((assocInv d.dual A (A ⊗ d.dual)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR38` is a cast (kit). -/
theorem kR38Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR38Step18 d M N P) := by
  unfold kR38Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR38Brick18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR38Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kR38` is a cast (kit). -/
theorem kR38Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR38Step20 d M N P) := by
  unfold kR38Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR38Brick20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR38Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kR38` is a cast (kit). -/
theorem kR38Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR38Step24 d M N P) := by
  unfold kR38Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR38Brick24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))) ≪≫ (RcLSideALeaf.kR38Aux4 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))).symm (((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR38` is a cast (kit). -/
theorem kR38Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR38Step27 d M N P) := by
  unfold kR38Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR38Brick27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR38Aux5 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 30 of `kR38` is a cast (kit). -/
theorem kR38Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR38Step30 d M N P) := by
  unfold kR38Step30
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR38Brick30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR38Aux6 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR39` is a cast (kit). -/
theorem kR39Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR39Step10 d M N P) := by
  unfold kR39Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR39` is a cast (kit). -/
theorem kR39Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR39Step13 d M N P) := by
  unfold kR39Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR39Brick13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (braid d.dual A) (topInsertUnnest A d.dual d.coev) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality (braid d.dual A)) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (assoc A d.dual (A ⊗ d.dual))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ A)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.coev).symm (assoc A d.dual (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.coev) (RcLSideALeaf.kR39Aux1 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual A d.coev).symm (((assocInv d.dual A (A ⊗ d.dual)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR39` is a cast (kit). -/
theorem kR39Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR39Step18 d M N P) := by
  unfold kR39Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR39Brick18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR39Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kR39` is a cast (kit). -/
theorem kR39Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR39Step20 d M N P) := by
  unfold kR39Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR39Brick20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR39Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kR39` is a cast (kit). -/
theorem kR39Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR39Step24 d M N P) := by
  unfold kR39Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR39Brick24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))) ≪≫ (RcLSideALeaf.kR39Aux4 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))).symm (((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kR39` is a cast (kit). -/
theorem kR39Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR39Step26 d M N P) := by
  unfold kR39Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR39Brick26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR39Aux5 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kR39` is a cast (kit). -/
theorem kR39Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR39Step29 d M N P) := by
  unfold kR39Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR39Brick29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR39Aux6 d M N P) := by
  kit_closure


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
