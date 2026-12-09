import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.Gen.RemA.ES.KC.P1

/-!
# lcgRemA: the cast facts of the κ-runs, part 2 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 1 of `kL1` is a cast (kit). -/
theorem kL1Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL1Step1 d M N P) := by
  unfold kL1Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL1` is a cast (kit). -/
theorem kL1Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL1Step2 d M N P) := by
  unfold kL1Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL1` is a cast (kit). -/
theorem kL1Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL1Step3 d M N P) := by
  unfold kL1Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL1` is a cast (kit). -/
theorem kL1Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL1Step6 d M N P) := by
  unfold kL1Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL1` is a cast (kit). -/
theorem kL1Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL1Step7 d M N P) := by
  unfold kL1Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL1` is a cast (kit). -/
theorem kL1Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL1Step8 d M N P) := by
  unfold kL1Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kL1` is a cast (kit). -/
theorem kL1Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL1Step12 d M N P) := by
  unfold kL1Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kL1` is a cast (kit). -/
theorem kL1Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL1Step13 d M N P) := by
  unfold kL1Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kL1` is a cast (kit). -/
theorem kL1Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL1Step15 d M N P) := by
  unfold kL1Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL1Brick15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.coev (𝟙 (A ⊗ d.dual))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kL1` is a cast (kit). -/
theorem kL1Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL1Step17 d M N P) := by
  unfold kL1Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kL1` is a cast (kit). -/
theorem kL1Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL1Step19 d M N P) := by
  unfold kL1Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kL1` is a cast (kit). -/
theorem kL1Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL1Step21 d M N P) := by
  unfold kL1Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kL1` is a cast (kit). -/
theorem kL1Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL1Step25 d M N P) := by
  unfold kL1Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kL1` is a cast (kit). -/
theorem kL1Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL1Step26 d M N P) := by
  unfold kL1Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kL1` is a cast (kit). -/
theorem kL1Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL1Step27 d M N P) := by
  unfold kL1Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL1Brick27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.evDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 (A ⊗ d.dual))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kL1` is a cast (kit). -/
theorem kL1Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL1Step29 d M N P) := by
  unfold kL1Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 30 of `kL1` is a cast (kit). -/
theorem kL1Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL1Step30 d M N P) := by
  unfold kL1Step30
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL1Brick30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL1Aux1 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, d.dual)).symm))).symm ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 31 of `kL1` is a cast (kit). -/
theorem kL1Step31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL1Step31 d M N P) := by
  unfold kL1Step31
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL1Brick31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))))) (tlWhisk A ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, d.dual)).symm)))) ≪≫ (LcgRemA.kL1Aux2 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))).symm ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 32 of `kL1` is a cast (kit). -/
theorem kL1Step32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL1Step32 d M N P) := by
  unfold kL1Step32
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL1Brick32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (blockInterchange M (𝟙 d.dual ⊗ₘ (𝟙 (A ⊗ d.dual)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 34 of `kL1` is a cast (kit). -/
theorem kL1Step34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL1Step34 d M N P) := by
  unfold kL1Step34
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 36 of `kL1` is a cast (kit). -/
theorem kL1Step36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL1Step36 d M N P) := by
  unfold kL1Step36
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL1Brick36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL1Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 37 of `kL1` is a cast (kit). -/
theorem kL1Step37_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL1Step37 d M N P) := by
  unfold kL1Step37
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL1Brick37_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL1Aux4 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 38 of `kL1` is a cast (kit). -/
theorem kL1Step38_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL1Step38 d M N P) := by
  unfold kL1Step38
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL1Brick38_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL1Aux5 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, d.dual)).symm)))).symm ((assocInv d.dual A (A ⊗ d.dual)) ≫ ((assocInv (d.dual ⊗ A) A d.dual) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 40 of `kL1` is a cast (kit). -/
theorem kL1Step40_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL1Step40 d M N P) := by
  unfold kL1Step40
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 41 of `kL1` is a cast (kit). -/
theorem kL1Step41_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL1Step41 d M N P) := by
  unfold kL1Step41
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 42 of `kL1` is a cast (kit). -/
theorem kL1Step42_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL1Step42 d M N P) := by
  unfold kL1Step42
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL1Brick42_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (blockInterchange N (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 (A ⊗ d.dual))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 44 of `kL1` is a cast (kit). -/
theorem kL1Step44_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL1Step44 d M N P) := by
  unfold kL1Step44
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 45 of `kL1` is a cast (kit). -/
theorem kL1Step45_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL1Step45 d M N P) := by
  unfold kL1Step45
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL1Brick45_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL1Aux6 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 46 of `kL1` is a cast (kit). -/
theorem kL1Step46_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL1Step46 d M N P) := by
  unfold kL1Step46
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL1Brick46_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL1Aux7 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 47 of `kL1` is a cast (kit). -/
theorem kL1Step47_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL1Step47 d M N P) := by
  unfold kL1Step47
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL1Brick47_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL1Aux8 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 48 of `kL1` is a cast (kit). -/
theorem kL1Step48_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL1Step48 d M N P) := by
  unfold kL1Step48
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL1Brick48_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL1Aux9 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 49 of `kL1` is a cast (kit). -/
theorem kL1Step49_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL1Step49 d M N P) := by
  unfold kL1Step49
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 50 of `kL1` is a cast (kit). -/
theorem kL1Step50_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL1Step50 d M N P) := by
  unfold kL1Step50
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 51 of `kL1` is a cast (kit). -/
theorem kL1Step51_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL1Step51 d M N P) := by
  unfold kL1Step51
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 52 of `kL1` is a cast (kit). -/
theorem kL1Step52_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL1Step52 d M N P) := by
  unfold kL1Step52
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 53 of `kL1` is a cast (kit). -/
theorem kL1Step53_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL1Step53 d M N P) := by
  unfold kL1Step53
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 54 of `kL1` is a cast (kit). -/
theorem kL1Step54_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL1Step54 d M N P) := by
  unfold kL1Step54
  kit_closure


end

end LcgRemA

end TwoDualizableData

end Cattrace
