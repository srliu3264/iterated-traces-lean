import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.Gen.RemA.ES.KC.P3

/-!
# lcgRemA: the cast facts of the κ-runs, part 4 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 1 of `kL3` is a cast (kit). -/
theorem kL3Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL3Step1 d M N P) := by
  unfold kL3Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL3` is a cast (kit). -/
theorem kL3Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL3Step2 d M N P) := by
  unfold kL3Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL3` is a cast (kit). -/
theorem kL3Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL3Step3 d M N P) := by
  unfold kL3Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL3` is a cast (kit). -/
theorem kL3Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL3Step4 d M N P) := by
  unfold kL3Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL3` is a cast (kit). -/
theorem kL3Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL3Step8 d M N P) := by
  unfold kL3Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kL3` is a cast (kit). -/
theorem kL3Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL3Step9 d M N P) := by
  unfold kL3Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kL3` is a cast (kit). -/
theorem kL3Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL3Step11 d M N P) := by
  unfold kL3Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kL3` is a cast (kit). -/
theorem kL3Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL3Step13 d M N P) := by
  unfold kL3Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kL3` is a cast (kit). -/
theorem kL3Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL3Step15 d M N P) := by
  unfold kL3Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kL3` is a cast (kit). -/
theorem kL3Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL3Step17 d M N P) := by
  unfold kL3Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kL3` is a cast (kit). -/
theorem kL3Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL3Step21 d M N P) := by
  unfold kL3Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kL3` is a cast (kit). -/
theorem kL3Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL3Step22 d M N P) := by
  unfold kL3Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kL3` is a cast (kit). -/
theorem kL3Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL3Step23 d M N P) := by
  unfold kL3Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kL3` is a cast (kit). -/
theorem kL3Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL3Step25 d M N P) := by
  unfold kL3Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kL3` is a cast (kit). -/
theorem kL3Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL3Step26 d M N P) := by
  unfold kL3Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL3Aux1 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, d.dual)).symm))).symm ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kL3` is a cast (kit). -/
theorem kL3Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL3Step27 d M N P) := by
  unfold kL3Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))))) (tlWhisk A ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, d.dual)).symm)))) ≪≫ (LcgRemA.kL3Aux2 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))).symm ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kL3` is a cast (kit). -/
theorem kL3Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL3Step28 d M N P) := by
  unfold kL3Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 30 of `kL3` is a cast (kit). -/
theorem kL3Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL3Step30 d M N P) := by
  unfold kL3Step30
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 32 of `kL3` is a cast (kit). -/
theorem kL3Step32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL3Step32 d M N P) := by
  unfold kL3Step32
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL3Aux3 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, d.dual)).symm)))).symm ((assocInv d.dual A (A ⊗ d.dual)) ≫ ((assocInv (d.dual ⊗ A) A d.dual) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 34 of `kL3` is a cast (kit). -/
theorem kL3Step34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL3Step34 d M N P) := by
  unfold kL3Step34
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 35 of `kL3` is a cast (kit). -/
theorem kL3Step35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL3Step35 d M N P) := by
  unfold kL3Step35
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 36 of `kL3` is a cast (kit). -/
theorem kL3Step36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL3Step36 d M N P) := by
  unfold kL3Step36
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 38 of `kL3` is a cast (kit). -/
theorem kL3Step38_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL3Step38 d M N P) := by
  unfold kL3Step38
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 39 of `kL3` is a cast (kit). -/
theorem kL3Step39_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL3Step39 d M N P) := by
  unfold kL3Step39
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick39_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL3Aux4 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 40 of `kL3` is a cast (kit). -/
theorem kL3Step40_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL3Step40 d M N P) := by
  unfold kL3Step40
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick40_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL3Aux5 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 41 of `kL3` is a cast (kit). -/
theorem kL3Step41_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL3Step41 d M N P) := by
  unfold kL3Step41
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 42 of `kL3` is a cast (kit). -/
theorem kL3Step42_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL3Step42 d M N P) := by
  unfold kL3Step42
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 43 of `kL3` is a cast (kit). -/
theorem kL3Step43_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL3Step43 d M N P) := by
  unfold kL3Step43
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 44 of `kL3` is a cast (kit). -/
theorem kL3Step44_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL3Step44 d M N P) := by
  unfold kL3Step44
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 45 of `kL3` is a cast (kit). -/
theorem kL3Step45_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL3Step45 d M N P) := by
  unfold kL3Step45
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 46 of `kL3` is a cast (kit). -/
theorem kL3Step46_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL3Step46 d M N P) := by
  unfold kL3Step46
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 47 of `kL3` is a cast (kit). -/
theorem kL3Step47_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL3Step47 d M N P) := by
  unfold kL3Step47
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 48 of `kL3` is a cast (kit). -/
theorem kL3Step48_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL3Step48 d M N P) := by
  unfold kL3Step48
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 49 of `kL3` is a cast (kit). -/
theorem kL3Step49_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL3Step49 d M N P) := by
  unfold kL3Step49
  kit_closure


end

end LcgRemA

end TwoDualizableData

end Cattrace
