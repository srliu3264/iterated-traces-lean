import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafB.ES.KC.P59

/-!
# rcL_sideB_leaf: the cast facts of the κ-runs, part 60 (G4 erase+sort emitter, es_fold.py)
`<run>Step<k>_isCast`, `<run>Brick<k>_isCast` for every cast step of every κ-run (kit_closure); the squares use them.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcLSideBLeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR99` is a cast (kit). -/
theorem kR99Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR99Step1 d M N P) := by
  unfold kR99Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR99Brick1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR99Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR99` is a cast (kit). -/
theorem kR99Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR99Step2 d M N P) := by
  unfold kR99Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR99Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR99Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR99` is a cast (kit). -/
theorem kR99Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR99Step3 d M N P) := by
  unfold kR99Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR99Brick3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR99Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR99` is a cast (kit). -/
theorem kR99Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR99Step4 d M N P) := by
  unfold kR99Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR99Brick4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR99Aux4 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR99` is a cast (kit). -/
theorem kR99Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR99Step6 d M N P) := by
  unfold kR99Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR99` is a cast (kit). -/
theorem kR99Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR99Step10 d M N P) := by
  unfold kR99Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR99` is a cast (kit). -/
theorem kR99Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR99Step11 d M N P) := by
  unfold kR99Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR99` is a cast (kit). -/
theorem kR99Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR99Step12 d M N P) := by
  unfold kR99Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR99` is a cast (kit). -/
theorem kR99Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR99Step13 d M N P) := by
  unfold kR99Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR99` is a cast (kit). -/
theorem kR99Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR99Step14 d M N P) := by
  unfold kR99Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR99` is a cast (kit). -/
theorem kR99Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR99Step15 d M N P) := by
  unfold kR99Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR99` is a cast (kit). -/
theorem kR99Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR99Step16 d M N P) := by
  unfold kR99Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR99` is a cast (kit). -/
theorem kR99Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR99Step17 d M N P) := by
  unfold kR99Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR99` is a cast (kit). -/
theorem kR99Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR99Step18 d M N P) := by
  unfold kR99Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kR99` is a cast (kit). -/
theorem kR99Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR99Step19 d M N P) := by
  unfold kR99Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kR99` is a cast (kit). -/
theorem kR99Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR99Step20 d M N P) := by
  unfold kR99Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR99Brick20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv A d.dual (A ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ ((assocInv (A ⊗ d.dual) A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((assoc A (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))))))) ≪≫ (RcLSideBLeaf.kR99Aux5 d M N P).symm ≪≫ whiskerRightIso (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))))))).symm ((assocInv A d.dual (A ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ ((assocInv (A ⊗ d.dual) A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((assoc A (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR99` is a cast (kit). -/
theorem kR99Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR99Step21 d M N P) := by
  unfold kR99Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR99Brick21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR99Aux6 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kR99` is a cast (kit). -/
theorem kR99Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR99Step22 d M N P) := by
  unfold kR99Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR99Brick22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((assocInv A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))))) ≪≫ (RcLSideBLeaf.kR99Aux7 d M N P).symm ≪≫ whiskerRightIso (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))))).symm ((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((assocInv A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kR99` is a cast (kit). -/
theorem kR99Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR99Step23 d M N P) := by
  unfold kR99Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR99Brick23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcLSideBLeaf.kR99Aux8 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) := by
  kit_closure


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
