import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.Gen.RemA.ES.KC.P7

/-!
# lcgRemA: the cast facts of the κ-runs, part 8 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 1 of `kL7` is a cast (kit). -/
theorem kL7Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL7Step1 d M N P) := by
  unfold kL7Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL7` is a cast (kit). -/
theorem kL7Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL7Step2 d M N P) := by
  unfold kL7Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL7` is a cast (kit). -/
theorem kL7Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL7Step3 d M N P) := by
  unfold kL7Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL7` is a cast (kit). -/
theorem kL7Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL7Step4 d M N P) := by
  unfold kL7Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL7` is a cast (kit). -/
theorem kL7Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL7Step5 d M N P) := by
  unfold kL7Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL7` is a cast (kit). -/
theorem kL7Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL7Step6 d M N P) := by
  unfold kL7Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL7` is a cast (kit). -/
theorem kL7Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL7Step8 d M N P) := by
  unfold kL7Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kL7` is a cast (kit). -/
theorem kL7Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL7Step10 d M N P) := by
  unfold kL7Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kL7` is a cast (kit). -/
theorem kL7Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL7Step12 d M N P) := by
  unfold kL7Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kL7` is a cast (kit). -/
theorem kL7Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL7Step16 d M N P) := by
  unfold kL7Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kL7` is a cast (kit). -/
theorem kL7Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL7Step17 d M N P) := by
  unfold kL7Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kL7` is a cast (kit). -/
theorem kL7Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL7Step18 d M N P) := by
  unfold kL7Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kL7` is a cast (kit). -/
theorem kL7Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL7Step20 d M N P) := by
  unfold kL7Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kL7` is a cast (kit). -/
theorem kL7Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL7Step21 d M N P) := by
  unfold kL7Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL7Brick21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL7Aux1 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, d.dual)).symm))).symm ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kL7` is a cast (kit). -/
theorem kL7Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL7Step22 d M N P) := by
  unfold kL7Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL7Brick22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))))) (tlWhisk A ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, d.dual)).symm)))) ≪≫ (LcgRemA.kL7Aux2 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))).symm ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kL7` is a cast (kit). -/
theorem kL7Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL7Step23 d M N P) := by
  unfold kL7Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kL7` is a cast (kit). -/
theorem kL7Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL7Step25 d M N P) := by
  unfold kL7Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kL7` is a cast (kit). -/
theorem kL7Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL7Step27 d M N P) := by
  unfold kL7Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL7Brick27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL7Aux3 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, d.dual)).symm)))).symm ((assocInv d.dual A (A ⊗ d.dual)) ≫ ((assocInv (d.dual ⊗ A) A d.dual) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kL7` is a cast (kit). -/
theorem kL7Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL7Step28 d M N P) := by
  unfold kL7Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL7Brick28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (d.dual ⊗ A) d.dual (A ⊗ d.dual)) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ d.dual))))))) (tlWhisk d.dual (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, d.dual)).symm))))) ≪≫ (LcgRemA.kL7Aux4 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm))))).symm ((assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (d.dual ⊗ A) d.dual (A ⊗ d.dual)) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ d.dual)))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kL7` is a cast (kit). -/
theorem kL7Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL7Step29 d M N P) := by
  unfold kL7Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL7Brick29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))) ≪≫ (LcgRemA.kL7Aux5 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))).symm ((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (A ⊗ d.dual))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 31 of `kL7` is a cast (kit). -/
theorem kL7Step31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL7Step31 d M N P) := by
  unfold kL7Step31
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 32 of `kL7` is a cast (kit). -/
theorem kL7Step32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL7Step32 d M N P) := by
  unfold kL7Step32
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 33 of `kL7` is a cast (kit). -/
theorem kL7Step33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL7Step33 d M N P) := by
  unfold kL7Step33
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 35 of `kL7` is a cast (kit). -/
theorem kL7Step35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL7Step35 d M N P) := by
  unfold kL7Step35
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 36 of `kL7` is a cast (kit). -/
theorem kL7Step36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL7Step36 d M N P) := by
  unfold kL7Step36
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL7Brick36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL7Aux6 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 37 of `kL7` is a cast (kit). -/
theorem kL7Step37_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL7Step37 d M N P) := by
  unfold kL7Step37
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL7Brick37_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL7Aux7 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 38 of `kL7` is a cast (kit). -/
theorem kL7Step38_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL7Step38 d M N P) := by
  unfold kL7Step38
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL7Brick38_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL7Aux8 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 39 of `kL7` is a cast (kit). -/
theorem kL7Step39_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL7Step39 d M N P) := by
  unfold kL7Step39
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL7Brick39_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL7Aux9 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 40 of `kL7` is a cast (kit). -/
theorem kL7Step40_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL7Step40 d M N P) := by
  unfold kL7Step40
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 41 of `kL7` is a cast (kit). -/
theorem kL7Step41_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL7Step41 d M N P) := by
  unfold kL7Step41
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 42 of `kL7` is a cast (kit). -/
theorem kL7Step42_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL7Step42 d M N P) := by
  unfold kL7Step42
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 43 of `kL7` is a cast (kit). -/
theorem kL7Step43_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL7Step43 d M N P) := by
  unfold kL7Step43
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 44 of `kL7` is a cast (kit). -/
theorem kL7Step44_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL7Step44 d M N P) := by
  unfold kL7Step44
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 45 of `kL7` is a cast (kit). -/
theorem kL7Step45_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL7Step45 d M N P) := by
  unfold kL7Step45
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 46 of `kL7` is a cast (kit). -/
theorem kL7Step46_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL7Step46 d M N P) := by
  unfold kL7Step46
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 47 of `kL7` is a cast (kit). -/
theorem kL7Step47_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL7Step47 d M N P) := by
  unfold kL7Step47
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 48 of `kL7` is a cast (kit). -/
theorem kL7Step48_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL7Step48 d M N P) := by
  unfold kL7Step48
  kit_closure


end

end LcgRemA

end TwoDualizableData

end Cattrace
