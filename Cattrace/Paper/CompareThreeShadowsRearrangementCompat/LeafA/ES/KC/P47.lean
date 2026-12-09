import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA.ES.KC.P46

/-!
# rcL_sideA_leaf: the cast facts of the κ-runs, part 47 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 9 of `kR29` is a cast (kit). -/
theorem kR29Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR29Step9 d M N P) := by
  unfold kR29Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR29Brick9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (braid d.dual A) (topInsertUnnest A d.dual d.coev) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality (braid d.dual A)) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (assoc A d.dual (A ⊗ d.dual))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ A)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.coev).symm (assoc A d.dual (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.coev) (RcLSideALeaf.kR29Aux1 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual A d.coev).symm (((assocInv d.dual A (A ⊗ d.dual)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR29` is a cast (kit). -/
theorem kR29Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR29Step11 d M N P) := by
  unfold kR29Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR29Brick11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR29Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR29` is a cast (kit). -/
theorem kR29Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR29Step16 d M N P) := by
  unfold kR29Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR29Brick16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR29Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR29` is a cast (kit). -/
theorem kR29Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR29Step17 d M N P) := by
  unfold kR29Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR29Brick17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR29Aux4 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kR29` is a cast (kit). -/
theorem kR29Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR29Step22 d M N P) := by
  unfold kR29Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR29Brick22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR29Aux5 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kR29` is a cast (kit). -/
theorem kR29Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR29Step24 d M N P) := by
  unfold kR29Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR29Brick24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR29Aux6 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kR29` is a cast (kit). -/
theorem kR29Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR29Step25 d M N P) := by
  unfold kR29Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR29Brick25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))))))) ≪≫ (RcLSideALeaf.kR29Aux7 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))))))).symm (((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR30` is a cast (kit). -/
theorem kR30Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR30Step9 d M N P) := by
  unfold kR30Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR30Brick9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (braid d.dual A) (topInsertUnnest A d.dual d.coev) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality (braid d.dual A)) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (assoc A d.dual (A ⊗ d.dual))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ A)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.coev).symm (assoc A d.dual (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.coev) (RcLSideALeaf.kR30Aux1 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual A d.coev).symm (((assocInv d.dual A (A ⊗ d.dual)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR30` is a cast (kit). -/
theorem kR30Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR30Step11 d M N P) := by
  unfold kR30Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR30Brick11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR30Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR30` is a cast (kit). -/
theorem kR30Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR30Step16 d M N P) := by
  unfold kR30Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR30Brick16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR30Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR30` is a cast (kit). -/
theorem kR30Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR30Step17 d M N P) := by
  unfold kR30Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR30Brick17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR30Aux4 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR30` is a cast (kit). -/
theorem kR30Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR30Step21 d M N P) := by
  unfold kR30Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR30Brick21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR30Aux5 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kR30` is a cast (kit). -/
theorem kR30Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR30Step23 d M N P) := by
  unfold kR30Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR30Brick23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR30Aux6 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kR30` is a cast (kit). -/
theorem kR30Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR30Step24 d M N P) := by
  unfold kR30Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR30Brick24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))))))) ≪≫ (RcLSideALeaf.kR30Aux7 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))))))).symm (((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))))) := by
  kit_closure


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
