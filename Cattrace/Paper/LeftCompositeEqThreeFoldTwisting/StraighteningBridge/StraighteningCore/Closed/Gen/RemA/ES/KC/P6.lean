import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.Gen.RemA.ES.KC.P5

/-!
# lcgRemA: the cast facts of the κ-runs, part 6 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 1 of `kL5` is a cast (kit). -/
theorem kL5Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL5Step1 d M N P) := by
  unfold kL5Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL5` is a cast (kit). -/
theorem kL5Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL5Step2 d M N P) := by
  unfold kL5Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL5` is a cast (kit). -/
theorem kL5Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL5Step3 d M N P) := by
  unfold kL5Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL5` is a cast (kit). -/
theorem kL5Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL5Step4 d M N P) := by
  unfold kL5Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL5` is a cast (kit). -/
theorem kL5Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL5Step5 d M N P) := by
  unfold kL5Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL5` is a cast (kit). -/
theorem kL5Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL5Step7 d M N P) := by
  unfold kL5Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL5` is a cast (kit). -/
theorem kL5Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL5Step8 d M N P) := by
  unfold kL5Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kL5` is a cast (kit). -/
theorem kL5Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL5Step10 d M N P) := by
  unfold kL5Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kL5` is a cast (kit). -/
theorem kL5Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL5Step12 d M N P) := by
  unfold kL5Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kL5` is a cast (kit). -/
theorem kL5Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL5Step14 d M N P) := by
  unfold kL5Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kL5` is a cast (kit). -/
theorem kL5Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL5Step16 d M N P) := by
  unfold kL5Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kL5` is a cast (kit). -/
theorem kL5Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL5Step20 d M N P) := by
  unfold kL5Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kL5` is a cast (kit). -/
theorem kL5Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL5Step21 d M N P) := by
  unfold kL5Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kL5` is a cast (kit). -/
theorem kL5Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL5Step22 d M N P) := by
  unfold kL5Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kL5` is a cast (kit). -/
theorem kL5Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL5Step24 d M N P) := by
  unfold kL5Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kL5` is a cast (kit). -/
theorem kL5Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL5Step25 d M N P) := by
  unfold kL5Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL5Brick25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL5Aux1 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, d.dual)).symm))).symm ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kL5` is a cast (kit). -/
theorem kL5Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL5Step26 d M N P) := by
  unfold kL5Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL5Brick26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))))) (tlWhisk A ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, d.dual)).symm)))) ≪≫ (LcgRemA.kL5Aux2 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))).symm ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kL5` is a cast (kit). -/
theorem kL5Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL5Step27 d M N P) := by
  unfold kL5Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kL5` is a cast (kit). -/
theorem kL5Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL5Step29 d M N P) := by
  unfold kL5Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 31 of `kL5` is a cast (kit). -/
theorem kL5Step31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL5Step31 d M N P) := by
  unfold kL5Step31
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL5Brick31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL5Aux3 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, d.dual)).symm)))).symm ((assocInv d.dual A (A ⊗ d.dual)) ≫ ((assocInv (d.dual ⊗ A) A d.dual) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 32 of `kL5` is a cast (kit). -/
theorem kL5Step32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL5Step32 d M N P) := by
  unfold kL5Step32
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL5Brick32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (d.dual ⊗ A) d.dual (A ⊗ d.dual)) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ d.dual))))))) (tlWhisk d.dual (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, d.dual)).symm))))) ≪≫ (LcgRemA.kL5Aux4 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm))))).symm ((assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (d.dual ⊗ A) d.dual (A ⊗ d.dual)) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ d.dual)))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 33 of `kL5` is a cast (kit). -/
theorem kL5Step33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL5Step33 d M N P) := by
  unfold kL5Step33
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL5Brick33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))) ≪≫ (LcgRemA.kL5Aux5 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))).symm ((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (A ⊗ d.dual))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 35 of `kL5` is a cast (kit). -/
theorem kL5Step35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL5Step35 d M N P) := by
  unfold kL5Step35
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 36 of `kL5` is a cast (kit). -/
theorem kL5Step36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL5Step36 d M N P) := by
  unfold kL5Step36
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 37 of `kL5` is a cast (kit). -/
theorem kL5Step37_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL5Step37 d M N P) := by
  unfold kL5Step37
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 39 of `kL5` is a cast (kit). -/
theorem kL5Step39_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL5Step39 d M N P) := by
  unfold kL5Step39
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 40 of `kL5` is a cast (kit). -/
theorem kL5Step40_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL5Step40 d M N P) := by
  unfold kL5Step40
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL5Brick40_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL5Aux6 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 41 of `kL5` is a cast (kit). -/
theorem kL5Step41_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL5Step41 d M N P) := by
  unfold kL5Step41
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL5Brick41_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL5Aux7 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 42 of `kL5` is a cast (kit). -/
theorem kL5Step42_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL5Step42 d M N P) := by
  unfold kL5Step42
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL5Brick42_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL5Aux8 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 43 of `kL5` is a cast (kit). -/
theorem kL5Step43_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL5Step43 d M N P) := by
  unfold kL5Step43
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL5Brick43_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL5Aux9 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 44 of `kL5` is a cast (kit). -/
theorem kL5Step44_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL5Step44 d M N P) := by
  unfold kL5Step44
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 45 of `kL5` is a cast (kit). -/
theorem kL5Step45_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL5Step45 d M N P) := by
  unfold kL5Step45
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 46 of `kL5` is a cast (kit). -/
theorem kL5Step46_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL5Step46 d M N P) := by
  unfold kL5Step46
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 47 of `kL5` is a cast (kit). -/
theorem kL5Step47_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL5Step47 d M N P) := by
  unfold kL5Step47
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 48 of `kL5` is a cast (kit). -/
theorem kL5Step48_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL5Step48 d M N P) := by
  unfold kL5Step48
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 49 of `kL5` is a cast (kit). -/
theorem kL5Step49_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL5Step49 d M N P) := by
  unfold kL5Step49
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 50 of `kL5` is a cast (kit). -/
theorem kL5Step50_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL5Step50 d M N P) := by
  unfold kL5Step50
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 51 of `kL5` is a cast (kit). -/
theorem kL5Step51_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL5Step51 d M N P) := by
  unfold kL5Step51
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 52 of `kL5` is a cast (kit). -/
theorem kL5Step52_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL5Step52 d M N P) := by
  unfold kL5Step52
  kit_closure


end

end LcgRemA

end TwoDualizableData

end Cattrace
