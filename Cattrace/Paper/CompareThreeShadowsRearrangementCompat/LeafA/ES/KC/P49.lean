import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA.ES.KC.P48

/-!
# rcL_sideA_leaf: the cast facts of the κ-runs, part 49 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 9 of `kR33` is a cast (kit). -/
theorem kR33Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR33Step9 d M N P) := by
  unfold kR33Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR33Brick9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (braid d.dual A) (topInsertUnnest A d.dual d.coev) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality (braid d.dual A)) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (assoc A d.dual (A ⊗ d.dual))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ A)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.coev).symm (assoc A d.dual (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.coev) (RcLSideALeaf.kR33Aux1 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual A d.coev).symm (((assocInv d.dual A (A ⊗ d.dual)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR33` is a cast (kit). -/
theorem kR33Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR33Step12 d M N P) := by
  unfold kR33Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR33Brick12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR33Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR33` is a cast (kit). -/
theorem kR33Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR33Step17 d M N P) := by
  unfold kR33Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR33Brick17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR33Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kR33` is a cast (kit). -/
theorem kR33Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR33Step19 d M N P) := by
  unfold kR33Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR33Brick19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR33Aux4 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kR33` is a cast (kit). -/
theorem kR33Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR33Step22 d M N P) := by
  unfold kR33Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR33Brick22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))))) ≪≫ (RcLSideALeaf.kR33Aux5 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))))).symm (((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kR33` is a cast (kit). -/
theorem kR33Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR33Step23 d M N P) := by
  unfold kR33Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR33Brick23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR33Aux6 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kR33` is a cast (kit). -/
theorem kR33Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR33Step26 d M N P) := by
  unfold kR33Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR33Brick26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR33Aux7 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR34` is a cast (kit). -/
theorem kR34Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR34Step9 d M N P) := by
  unfold kR34Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR34Brick9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (braid d.dual A) (topInsertUnnest A d.dual d.coev) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality (braid d.dual A)) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (assoc A d.dual (A ⊗ d.dual))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ A)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.coev).symm (assoc A d.dual (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.coev) (RcLSideALeaf.kR34Aux1 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual A d.coev).symm (((assocInv d.dual A (A ⊗ d.dual)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR34` is a cast (kit). -/
theorem kR34Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR34Step12 d M N P) := by
  unfold kR34Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR34Brick12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR34Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR34` is a cast (kit). -/
theorem kR34Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR34Step17 d M N P) := by
  unfold kR34Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR34Brick17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR34Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kR34` is a cast (kit). -/
theorem kR34Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR34Step19 d M N P) := by
  unfold kR34Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR34Brick19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR34Aux4 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kR34` is a cast (kit). -/
theorem kR34Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR34Step22 d M N P) := by
  unfold kR34Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR34Brick22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))))) ≪≫ (RcLSideALeaf.kR34Aux5 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))))).symm (((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kR34` is a cast (kit). -/
theorem kR34Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR34Step24 d M N P) := by
  unfold kR34Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR34Brick24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR34Aux6 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR34` is a cast (kit). -/
theorem kR34Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR34Step27 d M N P) := by
  unfold kR34Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR34Brick27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR34Aux7 d M N P) := by
  kit_closure


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
