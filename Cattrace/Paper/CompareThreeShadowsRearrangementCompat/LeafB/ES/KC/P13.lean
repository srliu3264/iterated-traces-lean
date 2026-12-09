import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafB.ES.KC.P12

/-!
# rcL_sideB_leaf: the cast facts of the κ-runs, part 13 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 2 of `kR10` is a cast (kit). -/
theorem kR10Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR10Step2 d M N P) := by
  unfold kR10Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR10` is a cast (kit). -/
theorem kR10Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR10Step3 d M N P) := by
  unfold kR10Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR10` is a cast (kit). -/
theorem kR10Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR10Step6 d M N P) := by
  unfold kR10Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR10` is a cast (kit). -/
theorem kR10Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR10Step7 d M N P) := by
  unfold kR10Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR10` is a cast (kit). -/
theorem kR10Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR10Step8 d M N P) := by
  unfold kR10Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR10` is a cast (kit). -/
theorem kR10Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR10Step10 d M N P) := by
  unfold kR10Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR10` is a cast (kit). -/
theorem kR10Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR10Step11 d M N P) := by
  unfold kR10Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR10` is a cast (kit). -/
theorem kR10Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR10Step13 d M N P) := by
  unfold kR10Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR10` is a cast (kit). -/
theorem kR10Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR10Step14 d M N P) := by
  unfold kR10Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR10` is a cast (kit). -/
theorem kR10Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR10Step15 d M N P) := by
  unfold kR10Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR10` is a cast (kit). -/
theorem kR10Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR10Step16 d M N P) := by
  unfold kR10Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR10` is a cast (kit). -/
theorem kR10Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR10Step18 d M N P) := by
  unfold kR10Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kR10` is a cast (kit). -/
theorem kR10Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR10Step19 d M N P) := by
  unfold kR10Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kR10` is a cast (kit). -/
theorem kR10Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR10Step20 d M N P) := by
  unfold kR10Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR10Brick20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR10Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR10` is a cast (kit). -/
theorem kR10Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR10Step21 d M N P) := by
  unfold kR10Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR10Brick21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR10Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kR10` is a cast (kit). -/
theorem kR10Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR10Step22 d M N P) := by
  unfold kR10Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR10Brick22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR10Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kR10` is a cast (kit). -/
theorem kR10Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR10Step23 d M N P) := by
  unfold kR10Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR10Brick23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR10Aux4 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kR10` is a cast (kit). -/
theorem kR10Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR10Step24 d M N P) := by
  unfold kR10Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR10Brick24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR10Aux5 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kR10` is a cast (kit). -/
theorem kR10Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR10Step26 d M N P) := by
  unfold kR10Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR10Brick26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR10Aux6 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR10` is a cast (kit). -/
theorem kR10Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR10Step27 d M N P) := by
  unfold kR10Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR10Brick27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR10Aux7 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kR10` is a cast (kit). -/
theorem kR10Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR10Step29 d M N P) := by
  unfold kR10Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR10Brick29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))) ≪≫ (RcLSideBLeaf.kR10Aux8 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))).symm (((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 30 of `kR10` is a cast (kit). -/
theorem kR10Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR10Step30 d M N P) := by
  unfold kR10Step30
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR10Brick30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))) ≪≫ (RcLSideBLeaf.kR10Aux9 d M N P).symm ≪≫ whiskerRightIso (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))).symm ((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 31 of `kR10` is a cast (kit). -/
theorem kR10Step31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR10Step31 d M N P) := by
  unfold kR10Step31
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 32 of `kR10` is a cast (kit). -/
theorem kR10Step32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR10Step32 d M N P) := by
  unfold kR10Step32
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR10Brick32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A)))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))) ≪≫ (RcLSideBLeaf.kR10Aux10 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))).symm (((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 33 of `kR10` is a cast (kit). -/
theorem kR10Step33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR10Step33 d M N P) := by
  unfold kR10Step33
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR10Brick33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A)))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))) ≪≫ (RcLSideBLeaf.kR10Aux11 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))).symm (((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 35 of `kR10` is a cast (kit). -/
theorem kR10Step35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR10Step35 d M N P) := by
  unfold kR10Step35
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 36 of `kR10` is a cast (kit). -/
theorem kR10Step36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR10Step36 d M N P) := by
  unfold kR10Step36
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 37 of `kR10` is a cast (kit). -/
theorem kR10Step37_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR10Step37 d M N P) := by
  unfold kR10Step37
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR10Brick37_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideBLeaf.kR10Aux12 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 38 of `kR10` is a cast (kit). -/
theorem kR10Step38_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR10Step38 d M N P) := by
  unfold kR10Step38
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR10Brick38_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideBLeaf.kR10Aux13 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 39 of `kR10` is a cast (kit). -/
theorem kR10Step39_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR10Step39 d M N P) := by
  unfold kR10Step39
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 40 of `kR10` is a cast (kit). -/
theorem kR10Step40_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR10Step40 d M N P) := by
  unfold kR10Step40
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR10Brick40_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideBLeaf.kR10Aux14 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 41 of `kR10` is a cast (kit). -/
theorem kR10Step41_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR10Step41 d M N P) := by
  unfold kR10Step41
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR10Brick41_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideBLeaf.kR10Aux15 d M N P)) := by
  kit_closure


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
