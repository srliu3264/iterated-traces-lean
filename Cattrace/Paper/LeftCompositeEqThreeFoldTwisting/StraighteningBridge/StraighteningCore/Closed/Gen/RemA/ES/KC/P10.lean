import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.Gen.RemA.ES.KC.P9

/-!
# lcgRemA: the cast facts of the κ-runs, part 10 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 1 of `kL9` is a cast (kit). -/
theorem kL9Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL9Step1 d M N P) := by
  unfold kL9Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL9` is a cast (kit). -/
theorem kL9Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL9Step2 d M N P) := by
  unfold kL9Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL9` is a cast (kit). -/
theorem kL9Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL9Step3 d M N P) := by
  unfold kL9Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL9` is a cast (kit). -/
theorem kL9Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL9Step4 d M N P) := by
  unfold kL9Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL9` is a cast (kit). -/
theorem kL9Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL9Step5 d M N P) := by
  unfold kL9Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL9` is a cast (kit). -/
theorem kL9Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL9Step6 d M N P) := by
  unfold kL9Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL9` is a cast (kit). -/
theorem kL9Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL9Step8 d M N P) := by
  unfold kL9Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kL9` is a cast (kit). -/
theorem kL9Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL9Step10 d M N P) := by
  unfold kL9Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kL9` is a cast (kit). -/
theorem kL9Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL9Step14 d M N P) := by
  unfold kL9Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kL9` is a cast (kit). -/
theorem kL9Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL9Step15 d M N P) := by
  unfold kL9Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kL9` is a cast (kit). -/
theorem kL9Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL9Step16 d M N P) := by
  unfold kL9Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kL9` is a cast (kit). -/
theorem kL9Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL9Step18 d M N P) := by
  unfold kL9Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kL9` is a cast (kit). -/
theorem kL9Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL9Step19 d M N P) := by
  unfold kL9Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL9Brick19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL9Aux1 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, d.dual)).symm))).symm ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kL9` is a cast (kit). -/
theorem kL9Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL9Step20 d M N P) := by
  unfold kL9Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL9Brick20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))))) (tlWhisk A ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, d.dual)).symm)))) ≪≫ (LcgRemA.kL9Aux2 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))).symm ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kL9` is a cast (kit). -/
theorem kL9Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL9Step21 d M N P) := by
  unfold kL9Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kL9` is a cast (kit). -/
theorem kL9Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL9Step23 d M N P) := by
  unfold kL9Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kL9` is a cast (kit). -/
theorem kL9Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL9Step25 d M N P) := by
  unfold kL9Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL9Brick25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL9Aux3 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, d.dual)).symm)))).symm ((assocInv d.dual A (A ⊗ d.dual)) ≫ ((assocInv (d.dual ⊗ A) A d.dual) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kL9` is a cast (kit). -/
theorem kL9Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL9Step26 d M N P) := by
  unfold kL9Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL9Brick26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (d.dual ⊗ A) d.dual (A ⊗ d.dual)) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ d.dual))))))) (tlWhisk d.dual (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, d.dual)).symm))))) ≪≫ (LcgRemA.kL9Aux4 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm))))).symm ((assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (d.dual ⊗ A) d.dual (A ⊗ d.dual)) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ d.dual)))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kL9` is a cast (kit). -/
theorem kL9Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL9Step27 d M N P) := by
  unfold kL9Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL9Brick27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))) ≪≫ (LcgRemA.kL9Aux5 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))).symm ((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (A ⊗ d.dual))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kL9` is a cast (kit). -/
theorem kL9Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL9Step29 d M N P) := by
  unfold kL9Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 30 of `kL9` is a cast (kit). -/
theorem kL9Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL9Step30 d M N P) := by
  unfold kL9Step30
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 31 of `kL9` is a cast (kit). -/
theorem kL9Step31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL9Step31 d M N P) := by
  unfold kL9Step31
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 33 of `kL9` is a cast (kit). -/
theorem kL9Step33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL9Step33 d M N P) := by
  unfold kL9Step33
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 34 of `kL9` is a cast (kit). -/
theorem kL9Step34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL9Step34 d M N P) := by
  unfold kL9Step34
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL9Brick34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL9Aux6 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 35 of `kL9` is a cast (kit). -/
theorem kL9Step35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL9Step35 d M N P) := by
  unfold kL9Step35
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL9Brick35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL9Aux7 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 36 of `kL9` is a cast (kit). -/
theorem kL9Step36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL9Step36 d M N P) := by
  unfold kL9Step36
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL9Brick36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL9Aux8 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 37 of `kL9` is a cast (kit). -/
theorem kL9Step37_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL9Step37 d M N P) := by
  unfold kL9Step37
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL9Brick37_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL9Aux9 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 38 of `kL9` is a cast (kit). -/
theorem kL9Step38_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL9Step38 d M N P) := by
  unfold kL9Step38
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 39 of `kL9` is a cast (kit). -/
theorem kL9Step39_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL9Step39 d M N P) := by
  unfold kL9Step39
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 40 of `kL9` is a cast (kit). -/
theorem kL9Step40_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL9Step40 d M N P) := by
  unfold kL9Step40
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 41 of `kL9` is a cast (kit). -/
theorem kL9Step41_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL9Step41 d M N P) := by
  unfold kL9Step41
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 42 of `kL9` is a cast (kit). -/
theorem kL9Step42_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL9Step42 d M N P) := by
  unfold kL9Step42
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 43 of `kL9` is a cast (kit). -/
theorem kL9Step43_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL9Step43 d M N P) := by
  unfold kL9Step43
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 44 of `kL9` is a cast (kit). -/
theorem kL9Step44_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL9Step44 d M N P) := by
  unfold kL9Step44
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 45 of `kL9` is a cast (kit). -/
theorem kL9Step45_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL9Step45 d M N P) := by
  unfold kL9Step45
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 46 of `kL9` is a cast (kit). -/
theorem kL9Step46_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL9Step46 d M N P) := by
  unfold kL9Step46
  kit_closure


end

end LcgRemA

end TwoDualizableData

end Cattrace
