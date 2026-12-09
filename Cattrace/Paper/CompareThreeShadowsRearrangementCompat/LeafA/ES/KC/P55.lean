import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA.ES.KC.P54

/-!
# rcL_sideA_leaf: the cast facts of the κ-runs, part 55 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 7 of `kR49` is a cast (kit). -/
theorem kR49Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR49Step7 d M N P) := by
  unfold kR49Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR49` is a cast (kit). -/
theorem kR49Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR49Step12 d M N P) := by
  unfold kR49Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR49Brick12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (braid d.dual A) (topInsertUnnest A d.dual d.coev) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality (braid d.dual A)) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (assoc A d.dual (A ⊗ d.dual))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ A)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.coev).symm (assoc A d.dual (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.coev) (RcLSideALeaf.kR49Aux1 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual A d.coev).symm (((assocInv d.dual A (A ⊗ d.dual)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR49` is a cast (kit). -/
theorem kR49Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR49Step18 d M N P) := by
  unfold kR49Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR49Brick18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR49Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR49` is a cast (kit). -/
theorem kR49Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR49Step21 d M N P) := by
  unfold kR49Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR49Brick21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))) ≪≫ (RcLSideALeaf.kR49Aux3 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))).symm (((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kR49` is a cast (kit). -/
theorem kR49Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR49Step25 d M N P) := by
  unfold kR49Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR49Brick25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR49Aux4 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR49` is a cast (kit). -/
theorem kR49Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR49Step27 d M N P) := by
  unfold kR49Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR49Brick27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR49Aux5 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kR49` is a cast (kit). -/
theorem kR49Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR49Step29 d M N P) := by
  unfold kR49Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR49Brick29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR49Aux6 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR50` is a cast (kit). -/
theorem kR50Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR50Step6 d M N P) := by
  unfold kR50Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR50` is a cast (kit). -/
theorem kR50Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR50Step11 d M N P) := by
  unfold kR50Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR50Brick11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (braid d.dual A) (topInsertUnnest A d.dual d.coev) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality (braid d.dual A)) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (assoc A d.dual (A ⊗ d.dual))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ A)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.coev).symm (assoc A d.dual (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.coev) (RcLSideALeaf.kR50Aux1 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual A d.coev).symm (((assocInv d.dual A (A ⊗ d.dual)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR50` is a cast (kit). -/
theorem kR50Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR50Step17 d M N P) := by
  unfold kR50Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR50Brick17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR50Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kR50` is a cast (kit). -/
theorem kR50Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR50Step20 d M N P) := by
  unfold kR50Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR50Brick20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))) ≪≫ (RcLSideALeaf.kR50Aux3 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))).symm (((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kR50` is a cast (kit). -/
theorem kR50Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR50Step24 d M N P) := by
  unfold kR50Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR50Brick24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR50Aux4 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kR50` is a cast (kit). -/
theorem kR50Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR50Step26 d M N P) := by
  unfold kR50Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR50Brick26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR50Aux5 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kR50` is a cast (kit). -/
theorem kR50Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR50Step28 d M N P) := by
  unfold kR50Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR50Brick28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR50Aux6 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR51` is a cast (kit). -/
theorem kR51Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR51Step5 d M N P) := by
  unfold kR51Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR51` is a cast (kit). -/
theorem kR51Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR51Step10 d M N P) := by
  unfold kR51Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR51Brick10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (braid d.dual A) (topInsertUnnest A d.dual d.coev) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality (braid d.dual A)) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (assoc A d.dual (A ⊗ d.dual))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ A)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.coev).symm (assoc A d.dual (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.coev) (RcLSideALeaf.kR51Aux1 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual A d.coev).symm (((assocInv d.dual A (A ⊗ d.dual)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR51` is a cast (kit). -/
theorem kR51Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR51Step16 d M N P) := by
  unfold kR51Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR51Brick16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR51Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kR51` is a cast (kit). -/
theorem kR51Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR51Step19 d M N P) := by
  unfold kR51Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR51Brick19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))) ≪≫ (RcLSideALeaf.kR51Aux3 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))).symm (((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kR51` is a cast (kit). -/
theorem kR51Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR51Step23 d M N P) := by
  unfold kR51Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR51Brick23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR51Aux4 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kR51` is a cast (kit). -/
theorem kR51Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR51Step25 d M N P) := by
  unfold kR51Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR51Brick25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR51Aux5 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR51` is a cast (kit). -/
theorem kR51Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR51Step27 d M N P) := by
  unfold kR51Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR51Brick27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR51Aux6 d M N P) := by
  kit_closure


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
