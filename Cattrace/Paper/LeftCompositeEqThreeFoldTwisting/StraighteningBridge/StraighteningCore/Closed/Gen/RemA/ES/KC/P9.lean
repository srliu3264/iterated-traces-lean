import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.Gen.RemA.ES.KC.P8

/-!
# lcgRemA: the cast facts of the κ-runs, part 9 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 1 of `kL8` is a cast (kit). -/
theorem kL8Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL8Step1 d M N P) := by
  unfold kL8Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL8` is a cast (kit). -/
theorem kL8Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL8Step2 d M N P) := by
  unfold kL8Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL8` is a cast (kit). -/
theorem kL8Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL8Step3 d M N P) := by
  unfold kL8Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL8` is a cast (kit). -/
theorem kL8Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL8Step4 d M N P) := by
  unfold kL8Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL8` is a cast (kit). -/
theorem kL8Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL8Step5 d M N P) := by
  unfold kL8Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL8` is a cast (kit). -/
theorem kL8Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL8Step7 d M N P) := by
  unfold kL8Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kL8` is a cast (kit). -/
theorem kL8Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL8Step9 d M N P) := by
  unfold kL8Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kL8` is a cast (kit). -/
theorem kL8Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL8Step11 d M N P) := by
  unfold kL8Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kL8` is a cast (kit). -/
theorem kL8Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL8Step15 d M N P) := by
  unfold kL8Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kL8` is a cast (kit). -/
theorem kL8Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL8Step16 d M N P) := by
  unfold kL8Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kL8` is a cast (kit). -/
theorem kL8Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL8Step17 d M N P) := by
  unfold kL8Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kL8` is a cast (kit). -/
theorem kL8Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL8Step19 d M N P) := by
  unfold kL8Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kL8` is a cast (kit). -/
theorem kL8Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL8Step20 d M N P) := by
  unfold kL8Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL8Brick20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL8Aux1 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, d.dual)).symm))).symm ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kL8` is a cast (kit). -/
theorem kL8Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL8Step21 d M N P) := by
  unfold kL8Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL8Brick21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))))) (tlWhisk A ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, d.dual)).symm)))) ≪≫ (LcgRemA.kL8Aux2 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))).symm ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kL8` is a cast (kit). -/
theorem kL8Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL8Step22 d M N P) := by
  unfold kL8Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kL8` is a cast (kit). -/
theorem kL8Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL8Step24 d M N P) := by
  unfold kL8Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kL8` is a cast (kit). -/
theorem kL8Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL8Step26 d M N P) := by
  unfold kL8Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL8Brick26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL8Aux3 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, d.dual)).symm)))).symm ((assocInv d.dual A (A ⊗ d.dual)) ≫ ((assocInv (d.dual ⊗ A) A d.dual) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kL8` is a cast (kit). -/
theorem kL8Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL8Step27 d M N P) := by
  unfold kL8Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL8Brick27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (d.dual ⊗ A) d.dual (A ⊗ d.dual)) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ d.dual))))))) (tlWhisk d.dual (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, d.dual)).symm))))) ≪≫ (LcgRemA.kL8Aux4 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm))))).symm ((assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (d.dual ⊗ A) d.dual (A ⊗ d.dual)) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ d.dual)))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kL8` is a cast (kit). -/
theorem kL8Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL8Step28 d M N P) := by
  unfold kL8Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL8Brick28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))) ≪≫ (LcgRemA.kL8Aux5 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))).symm ((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (A ⊗ d.dual))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 30 of `kL8` is a cast (kit). -/
theorem kL8Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL8Step30 d M N P) := by
  unfold kL8Step30
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 31 of `kL8` is a cast (kit). -/
theorem kL8Step31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL8Step31 d M N P) := by
  unfold kL8Step31
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 32 of `kL8` is a cast (kit). -/
theorem kL8Step32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL8Step32 d M N P) := by
  unfold kL8Step32
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 34 of `kL8` is a cast (kit). -/
theorem kL8Step34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL8Step34 d M N P) := by
  unfold kL8Step34
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 35 of `kL8` is a cast (kit). -/
theorem kL8Step35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL8Step35 d M N P) := by
  unfold kL8Step35
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL8Brick35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL8Aux6 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 36 of `kL8` is a cast (kit). -/
theorem kL8Step36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL8Step36 d M N P) := by
  unfold kL8Step36
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL8Brick36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL8Aux7 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 37 of `kL8` is a cast (kit). -/
theorem kL8Step37_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL8Step37 d M N P) := by
  unfold kL8Step37
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL8Brick37_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL8Aux8 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 38 of `kL8` is a cast (kit). -/
theorem kL8Step38_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL8Step38 d M N P) := by
  unfold kL8Step38
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL8Brick38_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL8Aux9 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 39 of `kL8` is a cast (kit). -/
theorem kL8Step39_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL8Step39 d M N P) := by
  unfold kL8Step39
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 40 of `kL8` is a cast (kit). -/
theorem kL8Step40_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL8Step40 d M N P) := by
  unfold kL8Step40
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 41 of `kL8` is a cast (kit). -/
theorem kL8Step41_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL8Step41 d M N P) := by
  unfold kL8Step41
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 42 of `kL8` is a cast (kit). -/
theorem kL8Step42_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL8Step42 d M N P) := by
  unfold kL8Step42
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 43 of `kL8` is a cast (kit). -/
theorem kL8Step43_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL8Step43 d M N P) := by
  unfold kL8Step43
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 44 of `kL8` is a cast (kit). -/
theorem kL8Step44_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL8Step44 d M N P) := by
  unfold kL8Step44
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 45 of `kL8` is a cast (kit). -/
theorem kL8Step45_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL8Step45 d M N P) := by
  unfold kL8Step45
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 46 of `kL8` is a cast (kit). -/
theorem kL8Step46_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL8Step46 d M N P) := by
  unfold kL8Step46
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 47 of `kL8` is a cast (kit). -/
theorem kL8Step47_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL8Step47 d M N P) := by
  unfold kL8Step47
  kit_closure


end

end LcgRemA

end TwoDualizableData

end Cattrace
