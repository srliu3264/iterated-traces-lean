import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.Gen.RemA.ES.KC.P4

/-!
# lcgRemA: the cast facts of the κ-runs, part 5 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 1 of `kL4` is a cast (kit). -/
theorem kL4Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL4Step1 d M N P) := by
  unfold kL4Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL4` is a cast (kit). -/
theorem kL4Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL4Step2 d M N P) := by
  unfold kL4Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL4` is a cast (kit). -/
theorem kL4Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL4Step3 d M N P) := by
  unfold kL4Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL4` is a cast (kit). -/
theorem kL4Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL4Step4 d M N P) := by
  unfold kL4Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL4` is a cast (kit). -/
theorem kL4Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL4Step5 d M N P) := by
  unfold kL4Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL4` is a cast (kit). -/
theorem kL4Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL4Step8 d M N P) := by
  unfold kL4Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kL4` is a cast (kit). -/
theorem kL4Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL4Step9 d M N P) := by
  unfold kL4Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kL4` is a cast (kit). -/
theorem kL4Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL4Step11 d M N P) := by
  unfold kL4Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kL4` is a cast (kit). -/
theorem kL4Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL4Step13 d M N P) := by
  unfold kL4Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kL4` is a cast (kit). -/
theorem kL4Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL4Step15 d M N P) := by
  unfold kL4Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kL4` is a cast (kit). -/
theorem kL4Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL4Step17 d M N P) := by
  unfold kL4Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kL4` is a cast (kit). -/
theorem kL4Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL4Step21 d M N P) := by
  unfold kL4Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kL4` is a cast (kit). -/
theorem kL4Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL4Step22 d M N P) := by
  unfold kL4Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kL4` is a cast (kit). -/
theorem kL4Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL4Step23 d M N P) := by
  unfold kL4Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.evDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 (A ⊗ d.dual))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kL4` is a cast (kit). -/
theorem kL4Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL4Step25 d M N P) := by
  unfold kL4Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kL4` is a cast (kit). -/
theorem kL4Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL4Step26 d M N P) := by
  unfold kL4Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL4Aux1 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, d.dual)).symm))).symm ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kL4` is a cast (kit). -/
theorem kL4Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL4Step27 d M N P) := by
  unfold kL4Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))))) (tlWhisk A ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, d.dual)).symm)))) ≪≫ (LcgRemA.kL4Aux2 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))).symm ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kL4` is a cast (kit). -/
theorem kL4Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL4Step28 d M N P) := by
  unfold kL4Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 30 of `kL4` is a cast (kit). -/
theorem kL4Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL4Step30 d M N P) := by
  unfold kL4Step30
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 32 of `kL4` is a cast (kit). -/
theorem kL4Step32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL4Step32 d M N P) := by
  unfold kL4Step32
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL4Aux3 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, d.dual)).symm)))).symm ((assocInv d.dual A (A ⊗ d.dual)) ≫ ((assocInv (d.dual ⊗ A) A d.dual) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 33 of `kL4` is a cast (kit). -/
theorem kL4Step33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL4Step33 d M N P) := by
  unfold kL4Step33
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (d.dual ⊗ A) d.dual (A ⊗ d.dual)) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ d.dual))))))) (tlWhisk d.dual (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, d.dual)).symm))))) ≪≫ (LcgRemA.kL4Aux4 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm))))).symm ((assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (d.dual ⊗ A) d.dual (A ⊗ d.dual)) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ d.dual)))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 34 of `kL4` is a cast (kit). -/
theorem kL4Step34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL4Step34 d M N P) := by
  unfold kL4Step34
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))) ≪≫ (LcgRemA.kL4Aux5 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))).symm ((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (A ⊗ d.dual))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 36 of `kL4` is a cast (kit). -/
theorem kL4Step36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL4Step36 d M N P) := by
  unfold kL4Step36
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 37 of `kL4` is a cast (kit). -/
theorem kL4Step37_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL4Step37 d M N P) := by
  unfold kL4Step37
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 38 of `kL4` is a cast (kit). -/
theorem kL4Step38_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL4Step38 d M N P) := by
  unfold kL4Step38
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick38_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (blockInterchange N (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 (A ⊗ d.dual))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 40 of `kL4` is a cast (kit). -/
theorem kL4Step40_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL4Step40 d M N P) := by
  unfold kL4Step40
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 41 of `kL4` is a cast (kit). -/
theorem kL4Step41_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL4Step41 d M N P) := by
  unfold kL4Step41
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick41_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL4Aux6 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 42 of `kL4` is a cast (kit). -/
theorem kL4Step42_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL4Step42 d M N P) := by
  unfold kL4Step42
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick42_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL4Aux7 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 43 of `kL4` is a cast (kit). -/
theorem kL4Step43_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL4Step43 d M N P) := by
  unfold kL4Step43
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick43_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL4Aux8 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 44 of `kL4` is a cast (kit). -/
theorem kL4Step44_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL4Step44 d M N P) := by
  unfold kL4Step44
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL4Brick44_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL4Aux9 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 45 of `kL4` is a cast (kit). -/
theorem kL4Step45_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL4Step45 d M N P) := by
  unfold kL4Step45
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 46 of `kL4` is a cast (kit). -/
theorem kL4Step46_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL4Step46 d M N P) := by
  unfold kL4Step46
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 47 of `kL4` is a cast (kit). -/
theorem kL4Step47_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL4Step47 d M N P) := by
  unfold kL4Step47
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 48 of `kL4` is a cast (kit). -/
theorem kL4Step48_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL4Step48 d M N P) := by
  unfold kL4Step48
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 49 of `kL4` is a cast (kit). -/
theorem kL4Step49_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL4Step49 d M N P) := by
  unfold kL4Step49
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 50 of `kL4` is a cast (kit). -/
theorem kL4Step50_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL4Step50 d M N P) := by
  unfold kL4Step50
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 51 of `kL4` is a cast (kit). -/
theorem kL4Step51_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL4Step51 d M N P) := by
  unfold kL4Step51
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 52 of `kL4` is a cast (kit). -/
theorem kL4Step52_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL4Step52 d M N P) := by
  unfold kL4Step52
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 53 of `kL4` is a cast (kit). -/
theorem kL4Step53_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL4Step53 d M N P) := by
  unfold kL4Step53
  kit_closure


end

end LcgRemA

end TwoDualizableData

end Cattrace
