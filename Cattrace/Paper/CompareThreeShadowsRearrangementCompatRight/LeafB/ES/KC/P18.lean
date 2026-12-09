import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafB.ES.KC.P17

/-!
# rcR_sideB_leaf: the cast facts of the κ-runs, part 18 (G4 erase+sort emitter, es_fold.py)
`<run>Step<k>_isCast`, `<run>Brick<k>_isCast` for every cast step of every κ-run (kit_closure); the squares use them.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcRSideBLeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR11` is a cast (kit). -/
theorem kR11Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR11Step3 d M N P) := by
  unfold kR11Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR11Brick3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR11Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR11` is a cast (kit). -/
theorem kR11Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR11Step4 d M N P) := by
  unfold kR11Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR11Brick4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR11Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR11` is a cast (kit). -/
theorem kR11Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR11Step5 d M N P) := by
  unfold kR11Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR11` is a cast (kit). -/
theorem kR11Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR11Step6 d M N P) := by
  unfold kR11Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR11Brick6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR11Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR11` is a cast (kit). -/
theorem kR11Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR11Step7 d M N P) := by
  unfold kR11Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR11Brick7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR11Aux4 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR11` is a cast (kit). -/
theorem kR11Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR11Step14 d M N P) := by
  unfold kR11Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR11` is a cast (kit). -/
theorem kR11Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR11Step15 d M N P) := by
  unfold kR11Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR11` is a cast (kit). -/
theorem kR11Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR11Step18 d M N P) := by
  unfold kR11Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kR11` is a cast (kit). -/
theorem kR11Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR11Step19 d M N P) := by
  unfold kR11Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kR11` is a cast (kit). -/
theorem kR11Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR11Step20 d M N P) := by
  unfold kR11Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR11` is a cast (kit). -/
theorem kR11Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR11Step21 d M N P) := by
  unfold kR11Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR11Brick21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ (assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (assocInv A (d.dual ⊗ A) (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (assocInv d.dual (A ⊗ (d.dual ⊗ A)) (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ ((assoc (A ⊗ (d.dual ⊗ A)) d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))))) (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))))))) ≪≫ (RcRSideBLeaf.kR11Aux5 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))))))).symm ((((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ (assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (assocInv A (d.dual ⊗ A) (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (assocInv d.dual (A ⊗ (d.dual ⊗ A)) (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ ((assoc (A ⊗ (d.dual ⊗ A)) d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kR11` is a cast (kit). -/
theorem kR11Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR11Step22 d M N P) := by
  unfold kR11Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR11Brick22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (assocInv d.dual (A ⊗ (d.dual ⊗ A)) (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (assocInv A (d.dual ⊗ (A ⊗ (d.dual ⊗ A))) (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((braid A (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((assoc (d.dual ⊗ (A ⊗ (d.dual ⊗ A))) A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((assoc d.dual (A ⊗ (d.dual ⊗ A)) (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A (d.dual ⊗ A) (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))))))) (tlWhisk d.dual (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))))))) ≪≫ (RcRSideBLeaf.kR11Aux6 d M N P).symm ≪≫ whiskerRightIso (tlWhisk A (tlWhisk d.dual (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))))))).symm ((((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (assocInv d.dual (A ⊗ (d.dual ⊗ A)) (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (assocInv A (d.dual ⊗ (A ⊗ (d.dual ⊗ A))) (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((braid A (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((assoc (d.dual ⊗ (A ⊗ (d.dual ⊗ A))) A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((assoc d.dual (A ⊗ (d.dual ⊗ A)) (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A (d.dual ⊗ A) (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kR11` is a cast (kit). -/
theorem kR11Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR11Step24 d M N P) := by
  unfold kR11Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kR11` is a cast (kit). -/
theorem kR11Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR11Step25 d M N P) := by
  unfold kR11Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR11` is a cast (kit). -/
theorem kR11Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR11Step27 d M N P) := by
  unfold kR11Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kR11` is a cast (kit). -/
theorem kR11Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR11Step28 d M N P) := by
  unfold kR11Step28
  kit_closure


end

end RcRSideBLeaf

end TwoDualizableData

end Cattrace
