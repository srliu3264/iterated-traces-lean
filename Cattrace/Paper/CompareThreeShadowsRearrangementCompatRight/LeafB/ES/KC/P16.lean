import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafB.ES.KC.P15

/-!
# rcR_sideB_leaf: the cast facts of the κ-runs, part 16 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 2 of `kR9` is a cast (kit). -/
theorem kR9Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR9Step2 d M N P) := by
  unfold kR9Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR9Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR9Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR9` is a cast (kit). -/
theorem kR9Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR9Step4 d M N P) := by
  unfold kR9Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR9Brick4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR9Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR9` is a cast (kit). -/
theorem kR9Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR9Step5 d M N P) := by
  unfold kR9Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR9` is a cast (kit). -/
theorem kR9Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR9Step6 d M N P) := by
  unfold kR9Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR9Brick6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR9Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR9` is a cast (kit). -/
theorem kR9Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR9Step7 d M N P) := by
  unfold kR9Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR9Brick7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR9Aux4 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR9` is a cast (kit). -/
theorem kR9Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR9Step14 d M N P) := by
  unfold kR9Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR9` is a cast (kit). -/
theorem kR9Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR9Step15 d M N P) := by
  unfold kR9Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR9` is a cast (kit). -/
theorem kR9Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR9Step17 d M N P) := by
  unfold kR9Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kR9` is a cast (kit). -/
theorem kR9Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR9Step19 d M N P) := by
  unfold kR9Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kR9` is a cast (kit). -/
theorem kR9Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR9Step20 d M N P) := by
  unfold kR9Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR9` is a cast (kit). -/
theorem kR9Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR9Step21 d M N P) := by
  unfold kR9Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR9Brick21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ (assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (assocInv A (d.dual ⊗ A) (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (assocInv d.dual (A ⊗ (d.dual ⊗ A)) (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ ((assoc (A ⊗ (d.dual ⊗ A)) d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))))) (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))))))) ≪≫ (RcRSideBLeaf.kR9Aux5 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))))))).symm ((((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ (assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (assocInv A (d.dual ⊗ A) (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (assocInv d.dual (A ⊗ (d.dual ⊗ A)) (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ ((assoc (A ⊗ (d.dual ⊗ A)) d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kR9` is a cast (kit). -/
theorem kR9Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR9Step22 d M N P) := by
  unfold kR9Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR9Brick22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (assocInv d.dual (A ⊗ (d.dual ⊗ A)) (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (assocInv A (d.dual ⊗ (A ⊗ (d.dual ⊗ A))) (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((braid A (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((assoc (d.dual ⊗ (A ⊗ (d.dual ⊗ A))) A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((assoc d.dual (A ⊗ (d.dual ⊗ A)) (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A (d.dual ⊗ A) (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))))))) (tlWhisk d.dual (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))))))) ≪≫ (RcRSideBLeaf.kR9Aux6 d M N P).symm ≪≫ whiskerRightIso (tlWhisk A (tlWhisk d.dual (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))))))).symm ((((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (assocInv d.dual (A ⊗ (d.dual ⊗ A)) (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (assocInv A (d.dual ⊗ (A ⊗ (d.dual ⊗ A))) (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((braid A (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((assoc (d.dual ⊗ (A ⊗ (d.dual ⊗ A))) A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((assoc d.dual (A ⊗ (d.dual ⊗ A)) (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A (d.dual ⊗ A) (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kR9` is a cast (kit). -/
theorem kR9Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR9Step23 d M N P) := by
  unfold kR9Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kR9` is a cast (kit). -/
theorem kR9Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR9Step24 d M N P) := by
  unfold kR9Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kR9` is a cast (kit). -/
theorem kR9Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR9Step26 d M N P) := by
  unfold kR9Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR9` is a cast (kit). -/
theorem kR9Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR9Step27 d M N P) := by
  unfold kR9Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kR9` is a cast (kit). -/
theorem kR9Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR9Step28 d M N P) := by
  unfold kR9Step28
  kit_closure


end

end RcRSideBLeaf

end TwoDualizableData

end Cattrace
