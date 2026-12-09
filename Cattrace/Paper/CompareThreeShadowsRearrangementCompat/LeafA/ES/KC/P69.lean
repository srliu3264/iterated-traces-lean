import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA.ES.KC.P68

/-!
# rcL_sideA_leaf: the cast facts of the κ-runs, part 69 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 5 of `kR74` is a cast (kit). -/
theorem kR74Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR74Step5 d M N P) := by
  unfold kR74Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR74Brick5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))) (tlWhisk A (tlWhisk d.dual (tlWhisk A (tlWhisk d.dual (topInsertUnnest A d.dual d.evDual) ≪≫ tlComp₁₂ d.dual (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual (A ⊗ d.dual) d.evDual) (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (A ⊗ d.dual))) (α_ _ _ _)) ≪≫ tlComp₁₂ A (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest A (d.dual ⊗ (A ⊗ d.dual)) d.evDual) (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) (α_ _ _ _)) ≪≫ tlComp₁₂ d.dual (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.evDual) (𝟙 d.dual ⊗ₘ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) (α_ _ _ _)) ≪≫ tlComp₁₂ A (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) d.evDual) (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) (α_ _ _ _)) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual))))))))) ((𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ⊗ₘ d.evDual) ≫ ((assoc A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))))))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))) d.evDual).symm ((assoc A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ⊗ₘ d.evDual) (RcLSideALeaf.kR74Aux1 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (tlWhisk A (tlWhisk d.dual (tlWhisk A (tlWhisk d.dual (topInsertUnnest A d.dual d.evDual) ≪≫ tlComp₁₂ d.dual (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual (A ⊗ d.dual) d.evDual) (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (A ⊗ d.dual))) (α_ _ _ _)) ≪≫ tlComp₁₂ A (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest A (d.dual ⊗ (A ⊗ d.dual)) d.evDual) (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) (α_ _ _ _)) ≪≫ tlComp₁₂ d.dual (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.evDual) (𝟙 d.dual ⊗ₘ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) (α_ _ _ _)) ≪≫ tlComp₁₂ A (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) d.evDual) (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) (α_ _ _ _)).symm (((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ A)) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR74` is a cast (kit). -/
theorem kR74Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR74Step7 d M N P) := by
  unfold kR74Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR74Brick7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (braid d.dual A) (topInsertUnnest A d.dual d.evDual) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality (braid d.dual A)) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) ≫ (assoc A d.dual (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ A)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.evDual).symm (assoc A d.dual (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) (RcLSideALeaf.kR74Aux2 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual A d.evDual).symm (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR74` is a cast (kit). -/
theorem kR74Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR74Step8 d M N P) := by
  unfold kR74Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR74Brick8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual)) (tlWhisk d.dual (topInsertUnnest d.dual A d.evDual) ≪≫ tlComp₁₂ d.dual (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual (d.dual ⊗ A) d.evDual) (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (d.dual ⊗ A))) (α_ _ _ _)) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual))) ((𝟙 (d.dual ⊗ (d.dual ⊗ A)) ⊗ₘ d.evDual) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A))))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (A ⊗ d.dual))) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual)) d.evDual).symm ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ d.evDual) (RcLSideALeaf.kR74Aux3 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (tlWhisk d.dual (topInsertUnnest A d.dual d.evDual) ≪≫ tlComp₁₂ d.dual (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual (A ⊗ d.dual) d.evDual) (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (A ⊗ d.dual))) (α_ _ _ _)).symm ((((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (d.dual ⊗ A) d.dual (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR74` is a cast (kit). -/
theorem kR74Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR74Step9 d M N P) := by
  unfold kR74Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR74Brick9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR74Aux4 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR74` is a cast (kit). -/
theorem kR74Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR74Step13 d M N P) := by
  unfold kR74Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR74Brick13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR74Aux5 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR74` is a cast (kit). -/
theorem kR74Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR74Step16 d M N P) := by
  unfold kR74Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR74Brick16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))) ≪≫ (RcLSideALeaf.kR74Aux6 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, A)).symm)))).symm (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR74` is a cast (kit). -/
theorem kR74Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR74Step17 d M N P) := by
  unfold kR74Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR74Brick17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (d.dual ⊗ A) d.dual (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A))))) (tlWhisk d.dual (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, A)).symm))))) ≪≫ (RcLSideALeaf.kR74Aux7 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))).symm ((((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (d.dual ⊗ A) d.dual (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR74` is a cast (kit). -/
theorem kR74Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR74Step18 d M N P) := by
  unfold kR74Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR74Brick18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assocInv (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A)))))))) (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))) ≪≫ (RcLSideALeaf.kR74Aux8 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))).symm ((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assocInv (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kR74` is a cast (kit). -/
theorem kR74Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR74Step19 d M N P) := by
  unfold kR74Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kR74` is a cast (kit). -/
theorem kR74Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR74Step20 d M N P) := by
  unfold kR74Step20
  kit_closure


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
