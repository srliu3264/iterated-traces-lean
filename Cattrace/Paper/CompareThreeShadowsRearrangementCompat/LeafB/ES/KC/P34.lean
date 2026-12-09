import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafB.ES.KC.P33

/-!
# rcL_sideB_leaf: the cast facts of the κ-runs, part 34 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 2 of `kR31` is a cast (kit). -/
theorem kR31Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR31Step2 d M N P) := by
  unfold kR31Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR31` is a cast (kit). -/
theorem kR31Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR31Step3 d M N P) := by
  unfold kR31Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR31Brick3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.evDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual d.dual A) ≫ ((braid d.dual d.dual) ⊗ₘ 𝟙 A)) ≫ (assoc d.dual d.dual A))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR31` is a cast (kit). -/
theorem kR31Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR31Step5 d M N P) := by
  unfold kR31Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR31` is a cast (kit). -/
theorem kR31Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR31Step8 d M N P) := by
  unfold kR31Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR31` is a cast (kit). -/
theorem kR31Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR31Step9 d M N P) := by
  unfold kR31Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR31Brick9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR31Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR31` is a cast (kit). -/
theorem kR31Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR31Step10 d M N P) := by
  unfold kR31Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR31Brick10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR31Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR31` is a cast (kit). -/
theorem kR31Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR31Step11 d M N P) := by
  unfold kR31Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR31Brick11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR31Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR31` is a cast (kit). -/
theorem kR31Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR31Step12 d M N P) := by
  unfold kR31Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR31Brick12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR31Aux4 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR31` is a cast (kit). -/
theorem kR31Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR31Step14 d M N P) := by
  unfold kR31Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR31Brick14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR31Aux5 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR31` is a cast (kit). -/
theorem kR31Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR31Step15 d M N P) := by
  unfold kR31Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR31Brick15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR31Aux6 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR31` is a cast (kit). -/
theorem kR31Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR31Step16 d M N P) := by
  unfold kR31Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR31Brick16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR31Aux7 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR31` is a cast (kit). -/
theorem kR31Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR31Step18 d M N P) := by
  unfold kR31Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR31Brick18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))) ≪≫ (RcLSideBLeaf.kR31Aux8 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))).symm (((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kR31` is a cast (kit). -/
theorem kR31Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR31Step19 d M N P) := by
  unfold kR31Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR31Brick19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))) ≪≫ (RcLSideBLeaf.kR31Aux9 d M N P).symm ≪≫ whiskerRightIso (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))).symm ((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kR31` is a cast (kit). -/
theorem kR31Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR31Step20 d M N P) := by
  unfold kR31Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR31Brick20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A)))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))) ≪≫ (RcLSideBLeaf.kR31Aux10 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))).symm (((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR31` is a cast (kit). -/
theorem kR31Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR31Step21 d M N P) := by
  unfold kR31Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR31Brick21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A)))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))) ≪≫ (RcLSideBLeaf.kR31Aux11 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))).symm (((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kR31` is a cast (kit). -/
theorem kR31Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR31Step23 d M N P) := by
  unfold kR31Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kR31` is a cast (kit). -/
theorem kR31Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR31Step24 d M N P) := by
  unfold kR31Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR31Brick24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (blockInterchange P (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual d.dual A) ≫ ((braid d.dual d.dual) ⊗ₘ 𝟙 A)) ≫ (assoc d.dual d.dual A))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kR31` is a cast (kit). -/
theorem kR31Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR31Step25 d M N P) := by
  unfold kR31Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kR31` is a cast (kit). -/
theorem kR31Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR31Step26 d M N P) := by
  unfold kR31Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR31Brick26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideBLeaf.kR31Aux12 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR31` is a cast (kit). -/
theorem kR31Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR31Step27 d M N P) := by
  unfold kR31Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR31Brick27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideBLeaf.kR31Aux13 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kR31` is a cast (kit). -/
theorem kR31Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR31Step28 d M N P) := by
  unfold kR31Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR31Brick28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideBLeaf.kR31Aux14 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kR31` is a cast (kit). -/
theorem kR31Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR31Step29 d M N P) := by
  unfold kR31Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR31Brick29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideBLeaf.kR31Aux15 d M N P)) := by
  kit_closure


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
