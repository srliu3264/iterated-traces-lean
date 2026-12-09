import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.Gen.RemA.ES.KC.P11

/-!
# lcgRemA: the cast facts of the κ-runs, part 12 (G4 erase+sort emitter, es_fold.py)
`<run>Step<k>_isCast`, `<run>Brick<k>_isCast` for every cast step of every κ-run (kit_closure); the squares use them.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace LcgRemA

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kL11` is a cast (kit). -/
theorem kL11Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL11Step1 d M N P) := by
  unfold kL11Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL11` is a cast (kit). -/
theorem kL11Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL11Step2 d M N P) := by
  unfold kL11Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL11` is a cast (kit). -/
theorem kL11Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL11Step3 d M N P) := by
  unfold kL11Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL11` is a cast (kit). -/
theorem kL11Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL11Step4 d M N P) := by
  unfold kL11Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL11` is a cast (kit). -/
theorem kL11Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL11Step5 d M N P) := by
  unfold kL11Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL11` is a cast (kit). -/
theorem kL11Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL11Step6 d M N P) := by
  unfold kL11Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL11` is a cast (kit). -/
theorem kL11Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL11Step8 d M N P) := by
  unfold kL11Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kL11` is a cast (kit). -/
theorem kL11Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL11Step12 d M N P) := by
  unfold kL11Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kL11` is a cast (kit). -/
theorem kL11Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL11Step13 d M N P) := by
  unfold kL11Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kL11` is a cast (kit). -/
theorem kL11Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL11Step14 d M N P) := by
  unfold kL11Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kL11` is a cast (kit). -/
theorem kL11Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL11Step16 d M N P) := by
  unfold kL11Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kL11` is a cast (kit). -/
theorem kL11Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL11Step17 d M N P) := by
  unfold kL11Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL11Brick17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL11Aux1 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, d.dual)).symm))).symm ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kL11` is a cast (kit). -/
theorem kL11Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL11Step18 d M N P) := by
  unfold kL11Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL11Brick18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))))) (tlWhisk A ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, d.dual)).symm)))) ≪≫ (LcgRemA.kL11Aux2 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))).symm ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kL11` is a cast (kit). -/
theorem kL11Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL11Step19 d M N P) := by
  unfold kL11Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kL11` is a cast (kit). -/
theorem kL11Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL11Step21 d M N P) := by
  unfold kL11Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kL11` is a cast (kit). -/
theorem kL11Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL11Step23 d M N P) := by
  unfold kL11Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL11Brick23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL11Aux3 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, d.dual)).symm)))).symm ((assocInv d.dual A (A ⊗ d.dual)) ≫ ((assocInv (d.dual ⊗ A) A d.dual) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kL11` is a cast (kit). -/
theorem kL11Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL11Step24 d M N P) := by
  unfold kL11Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL11Brick24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (d.dual ⊗ A) d.dual (A ⊗ d.dual)) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ d.dual))))))) (tlWhisk d.dual (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, d.dual)).symm))))) ≪≫ (LcgRemA.kL11Aux4 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm))))).symm ((assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (d.dual ⊗ A) d.dual (A ⊗ d.dual)) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ d.dual)))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kL11` is a cast (kit). -/
theorem kL11Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL11Step25 d M N P) := by
  unfold kL11Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL11Brick25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))) ≪≫ (LcgRemA.kL11Aux5 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))).symm ((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (A ⊗ d.dual))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kL11` is a cast (kit). -/
theorem kL11Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL11Step27 d M N P) := by
  unfold kL11Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kL11` is a cast (kit). -/
theorem kL11Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL11Step28 d M N P) := by
  unfold kL11Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kL11` is a cast (kit). -/
theorem kL11Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL11Step29 d M N P) := by
  unfold kL11Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 31 of `kL11` is a cast (kit). -/
theorem kL11Step31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL11Step31 d M N P) := by
  unfold kL11Step31
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 32 of `kL11` is a cast (kit). -/
theorem kL11Step32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL11Step32 d M N P) := by
  unfold kL11Step32
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL11Brick32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL11Aux6 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 33 of `kL11` is a cast (kit). -/
theorem kL11Step33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL11Step33 d M N P) := by
  unfold kL11Step33
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL11Brick33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL11Aux7 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 34 of `kL11` is a cast (kit). -/
theorem kL11Step34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL11Step34 d M N P) := by
  unfold kL11Step34
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL11Brick34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL11Aux8 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 35 of `kL11` is a cast (kit). -/
theorem kL11Step35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL11Step35 d M N P) := by
  unfold kL11Step35
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL11Brick35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL11Aux9 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 36 of `kL11` is a cast (kit). -/
theorem kL11Step36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL11Step36 d M N P) := by
  unfold kL11Step36
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 37 of `kL11` is a cast (kit). -/
theorem kL11Step37_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL11Step37 d M N P) := by
  unfold kL11Step37
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 38 of `kL11` is a cast (kit). -/
theorem kL11Step38_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL11Step38 d M N P) := by
  unfold kL11Step38
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 39 of `kL11` is a cast (kit). -/
theorem kL11Step39_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL11Step39 d M N P) := by
  unfold kL11Step39
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 40 of `kL11` is a cast (kit). -/
theorem kL11Step40_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL11Step40 d M N P) := by
  unfold kL11Step40
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 41 of `kL11` is a cast (kit). -/
theorem kL11Step41_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL11Step41 d M N P) := by
  unfold kL11Step41
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 42 of `kL11` is a cast (kit). -/
theorem kL11Step42_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL11Step42 d M N P) := by
  unfold kL11Step42
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 43 of `kL11` is a cast (kit). -/
theorem kL11Step43_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL11Step43 d M N P) := by
  unfold kL11Step43
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 44 of `kL11` is a cast (kit). -/
theorem kL11Step44_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL11Step44 d M N P) := by
  unfold kL11Step44
  kit_closure


end

end LcgRemA

end TwoDualizableData

end Cattrace
