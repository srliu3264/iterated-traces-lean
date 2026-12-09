import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.Gen.RemA.ES.KC.P10

/-!
# lcgRemA: the cast facts of the κ-runs, part 11 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 1 of `kL10` is a cast (kit). -/
theorem kL10Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL10Step1 d M N P) := by
  unfold kL10Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL10` is a cast (kit). -/
theorem kL10Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL10Step2 d M N P) := by
  unfold kL10Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL10` is a cast (kit). -/
theorem kL10Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL10Step3 d M N P) := by
  unfold kL10Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL10` is a cast (kit). -/
theorem kL10Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL10Step4 d M N P) := by
  unfold kL10Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL10` is a cast (kit). -/
theorem kL10Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL10Step5 d M N P) := by
  unfold kL10Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL10` is a cast (kit). -/
theorem kL10Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL10Step7 d M N P) := by
  unfold kL10Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kL10` is a cast (kit). -/
theorem kL10Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL10Step9 d M N P) := by
  unfold kL10Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kL10` is a cast (kit). -/
theorem kL10Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL10Step13 d M N P) := by
  unfold kL10Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kL10` is a cast (kit). -/
theorem kL10Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL10Step14 d M N P) := by
  unfold kL10Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kL10` is a cast (kit). -/
theorem kL10Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL10Step15 d M N P) := by
  unfold kL10Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kL10` is a cast (kit). -/
theorem kL10Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL10Step17 d M N P) := by
  unfold kL10Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kL10` is a cast (kit). -/
theorem kL10Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL10Step18 d M N P) := by
  unfold kL10Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL10Brick18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL10Aux1 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, d.dual)).symm))).symm ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kL10` is a cast (kit). -/
theorem kL10Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL10Step19 d M N P) := by
  unfold kL10Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL10Brick19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))))) (tlWhisk A ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, d.dual)).symm)))) ≪≫ (LcgRemA.kL10Aux2 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))).symm ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kL10` is a cast (kit). -/
theorem kL10Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL10Step20 d M N P) := by
  unfold kL10Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kL10` is a cast (kit). -/
theorem kL10Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL10Step22 d M N P) := by
  unfold kL10Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kL10` is a cast (kit). -/
theorem kL10Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL10Step24 d M N P) := by
  unfold kL10Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL10Brick24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL10Aux3 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, d.dual)).symm)))).symm ((assocInv d.dual A (A ⊗ d.dual)) ≫ ((assocInv (d.dual ⊗ A) A d.dual) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kL10` is a cast (kit). -/
theorem kL10Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL10Step25 d M N P) := by
  unfold kL10Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL10Brick25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (d.dual ⊗ A) d.dual (A ⊗ d.dual)) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ d.dual))))))) (tlWhisk d.dual (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, d.dual)).symm))))) ≪≫ (LcgRemA.kL10Aux4 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm))))).symm ((assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (d.dual ⊗ A) d.dual (A ⊗ d.dual)) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ d.dual)))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kL10` is a cast (kit). -/
theorem kL10Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL10Step26 d M N P) := by
  unfold kL10Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL10Brick26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))) ≪≫ (LcgRemA.kL10Aux5 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))).symm ((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (A ⊗ d.dual))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kL10` is a cast (kit). -/
theorem kL10Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL10Step28 d M N P) := by
  unfold kL10Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kL10` is a cast (kit). -/
theorem kL10Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL10Step29 d M N P) := by
  unfold kL10Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 30 of `kL10` is a cast (kit). -/
theorem kL10Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL10Step30 d M N P) := by
  unfold kL10Step30
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 32 of `kL10` is a cast (kit). -/
theorem kL10Step32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL10Step32 d M N P) := by
  unfold kL10Step32
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 33 of `kL10` is a cast (kit). -/
theorem kL10Step33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL10Step33 d M N P) := by
  unfold kL10Step33
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL10Brick33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL10Aux6 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 34 of `kL10` is a cast (kit). -/
theorem kL10Step34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL10Step34 d M N P) := by
  unfold kL10Step34
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL10Brick34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL10Aux7 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 35 of `kL10` is a cast (kit). -/
theorem kL10Step35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL10Step35 d M N P) := by
  unfold kL10Step35
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL10Brick35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL10Aux8 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 36 of `kL10` is a cast (kit). -/
theorem kL10Step36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL10Step36 d M N P) := by
  unfold kL10Step36
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL10Brick36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL10Aux9 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 37 of `kL10` is a cast (kit). -/
theorem kL10Step37_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL10Step37 d M N P) := by
  unfold kL10Step37
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 38 of `kL10` is a cast (kit). -/
theorem kL10Step38_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL10Step38 d M N P) := by
  unfold kL10Step38
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 39 of `kL10` is a cast (kit). -/
theorem kL10Step39_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL10Step39 d M N P) := by
  unfold kL10Step39
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 40 of `kL10` is a cast (kit). -/
theorem kL10Step40_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL10Step40 d M N P) := by
  unfold kL10Step40
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 41 of `kL10` is a cast (kit). -/
theorem kL10Step41_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL10Step41 d M N P) := by
  unfold kL10Step41
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 42 of `kL10` is a cast (kit). -/
theorem kL10Step42_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL10Step42 d M N P) := by
  unfold kL10Step42
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 43 of `kL10` is a cast (kit). -/
theorem kL10Step43_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL10Step43 d M N P) := by
  unfold kL10Step43
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 44 of `kL10` is a cast (kit). -/
theorem kL10Step44_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL10Step44 d M N P) := by
  unfold kL10Step44
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 45 of `kL10` is a cast (kit). -/
theorem kL10Step45_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL10Step45 d M N P) := by
  unfold kL10Step45
  kit_closure


end

end LcgRemA

end TwoDualizableData

end Cattrace
