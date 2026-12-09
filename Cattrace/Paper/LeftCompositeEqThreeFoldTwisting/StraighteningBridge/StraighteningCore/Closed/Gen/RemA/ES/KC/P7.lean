import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.Gen.RemA.ES.KC.P6

/-!
# lcgRemA: the cast facts of the κ-runs, part 7 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 1 of `kL6` is a cast (kit). -/
theorem kL6Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL6Step1 d M N P) := by
  unfold kL6Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL6` is a cast (kit). -/
theorem kL6Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL6Step2 d M N P) := by
  unfold kL6Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL6` is a cast (kit). -/
theorem kL6Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL6Step3 d M N P) := by
  unfold kL6Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL6` is a cast (kit). -/
theorem kL6Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL6Step4 d M N P) := by
  unfold kL6Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL6` is a cast (kit). -/
theorem kL6Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL6Step5 d M N P) := by
  unfold kL6Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL6` is a cast (kit). -/
theorem kL6Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL6Step6 d M N P) := by
  unfold kL6Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL6` is a cast (kit). -/
theorem kL6Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL6Step7 d M N P) := by
  unfold kL6Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kL6` is a cast (kit). -/
theorem kL6Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL6Step9 d M N P) := by
  unfold kL6Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kL6` is a cast (kit). -/
theorem kL6Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL6Step11 d M N P) := by
  unfold kL6Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kL6` is a cast (kit). -/
theorem kL6Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL6Step13 d M N P) := by
  unfold kL6Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kL6` is a cast (kit). -/
theorem kL6Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL6Step15 d M N P) := by
  unfold kL6Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kL6` is a cast (kit). -/
theorem kL6Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL6Step19 d M N P) := by
  unfold kL6Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kL6` is a cast (kit). -/
theorem kL6Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL6Step20 d M N P) := by
  unfold kL6Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kL6` is a cast (kit). -/
theorem kL6Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL6Step21 d M N P) := by
  unfold kL6Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kL6` is a cast (kit). -/
theorem kL6Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL6Step23 d M N P) := by
  unfold kL6Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kL6` is a cast (kit). -/
theorem kL6Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL6Step24 d M N P) := by
  unfold kL6Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL6Brick24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL6Aux1 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, d.dual)).symm))).symm ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kL6` is a cast (kit). -/
theorem kL6Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL6Step25 d M N P) := by
  unfold kL6Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL6Brick25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))))) (tlWhisk A ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, d.dual)).symm)))) ≪≫ (LcgRemA.kL6Aux2 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))).symm ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kL6` is a cast (kit). -/
theorem kL6Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL6Step26 d M N P) := by
  unfold kL6Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kL6` is a cast (kit). -/
theorem kL6Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL6Step28 d M N P) := by
  unfold kL6Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 30 of `kL6` is a cast (kit). -/
theorem kL6Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL6Step30 d M N P) := by
  unfold kL6Step30
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL6Brick30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL6Aux3 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, d.dual)).symm)))).symm ((assocInv d.dual A (A ⊗ d.dual)) ≫ ((assocInv (d.dual ⊗ A) A d.dual) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 31 of `kL6` is a cast (kit). -/
theorem kL6Step31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL6Step31 d M N P) := by
  unfold kL6Step31
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL6Brick31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (d.dual ⊗ A) d.dual (A ⊗ d.dual)) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ d.dual))))))) (tlWhisk d.dual (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, d.dual)).symm))))) ≪≫ (LcgRemA.kL6Aux4 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm))))).symm ((assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (d.dual ⊗ A) d.dual (A ⊗ d.dual)) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ d.dual)))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 32 of `kL6` is a cast (kit). -/
theorem kL6Step32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL6Step32 d M N P) := by
  unfold kL6Step32
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL6Brick32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))) ≪≫ (LcgRemA.kL6Aux5 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))).symm ((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (A ⊗ d.dual))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 34 of `kL6` is a cast (kit). -/
theorem kL6Step34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL6Step34 d M N P) := by
  unfold kL6Step34
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 35 of `kL6` is a cast (kit). -/
theorem kL6Step35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL6Step35 d M N P) := by
  unfold kL6Step35
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 36 of `kL6` is a cast (kit). -/
theorem kL6Step36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL6Step36 d M N P) := by
  unfold kL6Step36
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 38 of `kL6` is a cast (kit). -/
theorem kL6Step38_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL6Step38 d M N P) := by
  unfold kL6Step38
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 39 of `kL6` is a cast (kit). -/
theorem kL6Step39_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL6Step39 d M N P) := by
  unfold kL6Step39
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL6Brick39_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL6Aux6 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 40 of `kL6` is a cast (kit). -/
theorem kL6Step40_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL6Step40 d M N P) := by
  unfold kL6Step40
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL6Brick40_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL6Aux7 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 41 of `kL6` is a cast (kit). -/
theorem kL6Step41_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL6Step41 d M N P) := by
  unfold kL6Step41
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL6Brick41_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL6Aux8 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 42 of `kL6` is a cast (kit). -/
theorem kL6Step42_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL6Step42 d M N P) := by
  unfold kL6Step42
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL6Brick42_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL6Aux9 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 43 of `kL6` is a cast (kit). -/
theorem kL6Step43_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL6Step43 d M N P) := by
  unfold kL6Step43
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 44 of `kL6` is a cast (kit). -/
theorem kL6Step44_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL6Step44 d M N P) := by
  unfold kL6Step44
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 45 of `kL6` is a cast (kit). -/
theorem kL6Step45_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL6Step45 d M N P) := by
  unfold kL6Step45
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 46 of `kL6` is a cast (kit). -/
theorem kL6Step46_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL6Step46 d M N P) := by
  unfold kL6Step46
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 47 of `kL6` is a cast (kit). -/
theorem kL6Step47_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL6Step47 d M N P) := by
  unfold kL6Step47
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 48 of `kL6` is a cast (kit). -/
theorem kL6Step48_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL6Step48 d M N P) := by
  unfold kL6Step48
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 49 of `kL6` is a cast (kit). -/
theorem kL6Step49_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL6Step49 d M N P) := by
  unfold kL6Step49
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 50 of `kL6` is a cast (kit). -/
theorem kL6Step50_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL6Step50 d M N P) := by
  unfold kL6Step50
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 51 of `kL6` is a cast (kit). -/
theorem kL6Step51_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL6Step51 d M N P) := by
  unfold kL6Step51
  kit_closure


end

end LcgRemA

end TwoDualizableData

end Cattrace
