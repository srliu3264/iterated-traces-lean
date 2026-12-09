import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.KC.P16

/-!
# rcR_sideA_leaf: the cast facts of the κ-runs, part 17 (G4 erase+sort emitter, es_fold.py)
`<run>Step<k>_isCast`, `<run>Brick<k>_isCast` for every cast step of every κ-run (kit_closure); the squares use them.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcRSideALeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL34` is a cast (kit). -/
theorem kL34Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL34Step2 d M N P) := by
  unfold kL34Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL34Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL34Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL34` is a cast (kit). -/
theorem kL34Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL34Step3 d M N P) := by
  unfold kL34Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL34Brick3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL34Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kL34` is a cast (kit). -/
theorem kL34Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL34Step9 d M N P) := by
  unfold kL34Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL34Brick9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL34Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kL34` is a cast (kit). -/
theorem kL34Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL34Step10 d M N P) := by
  unfold kL34Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL34Brick10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL34Aux4 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kL34` is a cast (kit). -/
theorem kL34Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL34Step12 d M N P) := by
  unfold kL34Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL34Brick12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL34Aux5 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kL34` is a cast (kit). -/
theorem kL34Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL34Step13 d M N P) := by
  unfold kL34Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL34Brick13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL34Aux6 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kL34` is a cast (kit). -/
theorem kL34Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL34Step17 d M N P) := by
  unfold kL34Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kL34` is a cast (kit). -/
theorem kL34Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL34Step18 d M N P) := by
  unfold kL34Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kL34` is a cast (kit). -/
theorem kL34Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL34Step20 d M N P) := by
  unfold kL34Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kL34` is a cast (kit). -/
theorem kL34Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL34Step21 d M N P) := by
  unfold kL34Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL34Brick21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))))))) (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ A))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, A)).symm)))))))))) ≪≫ (RcRSideALeaf.kL34Aux7 d M N P).symm ≪≫ whiskerRightIso (tlWhisk A (tlWhisk d.dual (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ A))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, A)).symm)))))))))).symm (((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kL34` is a cast (kit). -/
theorem kL34Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL34Step23 d M N P) := by
  unfold kL34Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kL34` is a cast (kit). -/
theorem kL34Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL34Step24 d M N P) := by
  unfold kL34Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL35` is a cast (kit). -/
theorem kL35Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL35Step2 d M N P) := by
  unfold kL35Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL35Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL35Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL35` is a cast (kit). -/
theorem kL35Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL35Step3 d M N P) := by
  unfold kL35Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL35Brick3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL35Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL35` is a cast (kit). -/
theorem kL35Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL35Step8 d M N P) := by
  unfold kL35Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL35Brick8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL35Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kL35` is a cast (kit). -/
theorem kL35Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL35Step9 d M N P) := by
  unfold kL35Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL35Brick9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL35Aux4 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kL35` is a cast (kit). -/
theorem kL35Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL35Step11 d M N P) := by
  unfold kL35Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL35Brick11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL35Aux5 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kL35` is a cast (kit). -/
theorem kL35Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL35Step12 d M N P) := by
  unfold kL35Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL35Brick12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL35Aux6 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kL35` is a cast (kit). -/
theorem kL35Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL35Step16 d M N P) := by
  unfold kL35Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kL35` is a cast (kit). -/
theorem kL35Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL35Step17 d M N P) := by
  unfold kL35Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kL35` is a cast (kit). -/
theorem kL35Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL35Step19 d M N P) := by
  unfold kL35Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kL35` is a cast (kit). -/
theorem kL35Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL35Step20 d M N P) := by
  unfold kL35Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL35Brick20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))))))) (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ A))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, A)).symm)))))))))) ≪≫ (RcRSideALeaf.kL35Aux7 d M N P).symm ≪≫ whiskerRightIso (tlWhisk A (tlWhisk d.dual (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ A))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, A)).symm)))))))))).symm (((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kL35` is a cast (kit). -/
theorem kL35Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL35Step22 d M N P) := by
  unfold kL35Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kL35` is a cast (kit). -/
theorem kL35Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL35Step23 d M N P) := by
  unfold kL35Step23
  kit_closure


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
