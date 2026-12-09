import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafB.ES.KC.P14

/-!
# rcL_sideB_leaf: the cast facts of the κ-runs, part 15 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 2 of `kR12` is a cast (kit). -/
theorem kR12Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR12Step2 d M N P) := by
  unfold kR12Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR12` is a cast (kit). -/
theorem kR12Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR12Step3 d M N P) := by
  unfold kR12Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR12` is a cast (kit). -/
theorem kR12Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR12Step5 d M N P) := by
  unfold kR12Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR12` is a cast (kit). -/
theorem kR12Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR12Step6 d M N P) := by
  unfold kR12Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR12` is a cast (kit). -/
theorem kR12Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR12Step8 d M N P) := by
  unfold kR12Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR12` is a cast (kit). -/
theorem kR12Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR12Step9 d M N P) := by
  unfold kR12Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR12` is a cast (kit). -/
theorem kR12Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR12Step11 d M N P) := by
  unfold kR12Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR12` is a cast (kit). -/
theorem kR12Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR12Step12 d M N P) := by
  unfold kR12Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR12` is a cast (kit). -/
theorem kR12Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR12Step13 d M N P) := by
  unfold kR12Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR12` is a cast (kit). -/
theorem kR12Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR12Step14 d M N P) := by
  unfold kR12Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR12` is a cast (kit). -/
theorem kR12Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR12Step16 d M N P) := by
  unfold kR12Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR12` is a cast (kit). -/
theorem kR12Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR12Step17 d M N P) := by
  unfold kR12Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR12` is a cast (kit). -/
theorem kR12Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR12Step18 d M N P) := by
  unfold kR12Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR12Brick18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR12Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kR12` is a cast (kit). -/
theorem kR12Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR12Step19 d M N P) := by
  unfold kR12Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR12Brick19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR12Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kR12` is a cast (kit). -/
theorem kR12Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR12Step20 d M N P) := by
  unfold kR12Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR12Brick20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR12Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR12` is a cast (kit). -/
theorem kR12Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR12Step21 d M N P) := by
  unfold kR12Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR12Brick21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR12Aux4 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kR12` is a cast (kit). -/
theorem kR12Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR12Step22 d M N P) := by
  unfold kR12Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR12Brick22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR12Aux5 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kR12` is a cast (kit). -/
theorem kR12Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR12Step24 d M N P) := by
  unfold kR12Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR12Brick24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR12Aux6 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kR12` is a cast (kit). -/
theorem kR12Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR12Step25 d M N P) := by
  unfold kR12Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR12Brick25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR12Aux7 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR12` is a cast (kit). -/
theorem kR12Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR12Step27 d M N P) := by
  unfold kR12Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR12Brick27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))) ≪≫ (RcLSideBLeaf.kR12Aux8 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))).symm (((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kR12` is a cast (kit). -/
theorem kR12Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR12Step28 d M N P) := by
  unfold kR12Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR12Brick28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))) ≪≫ (RcLSideBLeaf.kR12Aux9 d M N P).symm ≪≫ whiskerRightIso (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))).symm ((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kR12` is a cast (kit). -/
theorem kR12Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR12Step29 d M N P) := by
  unfold kR12Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 30 of `kR12` is a cast (kit). -/
theorem kR12Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR12Step30 d M N P) := by
  unfold kR12Step30
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR12Brick30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A)))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))) ≪≫ (RcLSideBLeaf.kR12Aux10 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))).symm (((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 31 of `kR12` is a cast (kit). -/
theorem kR12Step31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR12Step31 d M N P) := by
  unfold kR12Step31
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR12Brick31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A)))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))) ≪≫ (RcLSideBLeaf.kR12Aux11 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))).symm (((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 33 of `kR12` is a cast (kit). -/
theorem kR12Step33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR12Step33 d M N P) := by
  unfold kR12Step33
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 34 of `kR12` is a cast (kit). -/
theorem kR12Step34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR12Step34 d M N P) := by
  unfold kR12Step34
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 35 of `kR12` is a cast (kit). -/
theorem kR12Step35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR12Step35 d M N P) := by
  unfold kR12Step35
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR12Brick35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideBLeaf.kR12Aux12 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 36 of `kR12` is a cast (kit). -/
theorem kR12Step36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR12Step36 d M N P) := by
  unfold kR12Step36
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR12Brick36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideBLeaf.kR12Aux13 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 37 of `kR12` is a cast (kit). -/
theorem kR12Step37_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR12Step37 d M N P) := by
  unfold kR12Step37
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 38 of `kR12` is a cast (kit). -/
theorem kR12Step38_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR12Step38 d M N P) := by
  unfold kR12Step38
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR12Brick38_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideBLeaf.kR12Aux14 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 39 of `kR12` is a cast (kit). -/
theorem kR12Step39_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR12Step39 d M N P) := by
  unfold kR12Step39
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR12Brick39_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideBLeaf.kR12Aux15 d M N P)) := by
  kit_closure


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
