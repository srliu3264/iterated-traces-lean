import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.Gen.RemA.ES.KC.P2

/-!
# lcgRemA: the cast facts of the κ-runs, part 3 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 1 of `kL2` is a cast (kit). -/
theorem kL2Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL2Step1 d M N P) := by
  unfold kL2Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL2` is a cast (kit). -/
theorem kL2Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL2Step2 d M N P) := by
  unfold kL2Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL2` is a cast (kit). -/
theorem kL2Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL2Step3 d M N P) := by
  unfold kL2Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL2` is a cast (kit). -/
theorem kL2Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL2Step5 d M N P) := by
  unfold kL2Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL2` is a cast (kit). -/
theorem kL2Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL2Step6 d M N P) := by
  unfold kL2Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL2` is a cast (kit). -/
theorem kL2Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL2Step7 d M N P) := by
  unfold kL2Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kL2` is a cast (kit). -/
theorem kL2Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL2Step11 d M N P) := by
  unfold kL2Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kL2` is a cast (kit). -/
theorem kL2Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL2Step12 d M N P) := by
  unfold kL2Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kL2` is a cast (kit). -/
theorem kL2Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL2Step14 d M N P) := by
  unfold kL2Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kL2` is a cast (kit). -/
theorem kL2Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL2Step16 d M N P) := by
  unfold kL2Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kL2` is a cast (kit). -/
theorem kL2Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL2Step18 d M N P) := by
  unfold kL2Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kL2` is a cast (kit). -/
theorem kL2Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL2Step20 d M N P) := by
  unfold kL2Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kL2` is a cast (kit). -/
theorem kL2Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL2Step24 d M N P) := by
  unfold kL2Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kL2` is a cast (kit). -/
theorem kL2Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL2Step25 d M N P) := by
  unfold kL2Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kL2` is a cast (kit). -/
theorem kL2Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL2Step26 d M N P) := by
  unfold kL2Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kL2` is a cast (kit). -/
theorem kL2Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL2Step28 d M N P) := by
  unfold kL2Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kL2` is a cast (kit). -/
theorem kL2Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL2Step29 d M N P) := by
  unfold kL2Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL2Brick29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL2Aux1 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, d.dual)).symm))).symm ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 30 of `kL2` is a cast (kit). -/
theorem kL2Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL2Step30 d M N P) := by
  unfold kL2Step30
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL2Brick30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))))) (tlWhisk A ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, d.dual)).symm)))) ≪≫ (LcgRemA.kL2Aux2 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))).symm ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 31 of `kL2` is a cast (kit). -/
theorem kL2Step31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL2Step31 d M N P) := by
  unfold kL2Step31
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 33 of `kL2` is a cast (kit). -/
theorem kL2Step33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL2Step33 d M N P) := by
  unfold kL2Step33
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 35 of `kL2` is a cast (kit). -/
theorem kL2Step35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL2Step35 d M N P) := by
  unfold kL2Step35
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL2Brick35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL2Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 36 of `kL2` is a cast (kit). -/
theorem kL2Step36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL2Step36 d M N P) := by
  unfold kL2Step36
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL2Brick36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL2Aux4 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 37 of `kL2` is a cast (kit). -/
theorem kL2Step37_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL2Step37 d M N P) := by
  unfold kL2Step37
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL2Brick37_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL2Aux5 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, d.dual)).symm)))).symm ((assocInv d.dual A (A ⊗ d.dual)) ≫ ((assocInv (d.dual ⊗ A) A d.dual) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 39 of `kL2` is a cast (kit). -/
theorem kL2Step39_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL2Step39 d M N P) := by
  unfold kL2Step39
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 40 of `kL2` is a cast (kit). -/
theorem kL2Step40_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL2Step40 d M N P) := by
  unfold kL2Step40
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 41 of `kL2` is a cast (kit). -/
theorem kL2Step41_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL2Step41 d M N P) := by
  unfold kL2Step41
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 43 of `kL2` is a cast (kit). -/
theorem kL2Step43_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL2Step43 d M N P) := by
  unfold kL2Step43
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 44 of `kL2` is a cast (kit). -/
theorem kL2Step44_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL2Step44 d M N P) := by
  unfold kL2Step44
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL2Brick44_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL2Aux6 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 45 of `kL2` is a cast (kit). -/
theorem kL2Step45_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL2Step45 d M N P) := by
  unfold kL2Step45
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL2Brick45_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL2Aux7 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 46 of `kL2` is a cast (kit). -/
theorem kL2Step46_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL2Step46 d M N P) := by
  unfold kL2Step46
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL2Brick46_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL2Aux8 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 47 of `kL2` is a cast (kit). -/
theorem kL2Step47_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL2Step47 d M N P) := by
  unfold kL2Step47
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL2Brick47_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL2Aux9 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 48 of `kL2` is a cast (kit). -/
theorem kL2Step48_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL2Step48 d M N P) := by
  unfold kL2Step48
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 49 of `kL2` is a cast (kit). -/
theorem kL2Step49_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL2Step49 d M N P) := by
  unfold kL2Step49
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 50 of `kL2` is a cast (kit). -/
theorem kL2Step50_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL2Step50 d M N P) := by
  unfold kL2Step50
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 51 of `kL2` is a cast (kit). -/
theorem kL2Step51_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL2Step51 d M N P) := by
  unfold kL2Step51
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 52 of `kL2` is a cast (kit). -/
theorem kL2Step52_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL2Step52 d M N P) := by
  unfold kL2Step52
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 53 of `kL2` is a cast (kit). -/
theorem kL2Step53_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL2Step53 d M N P) := by
  unfold kL2Step53
  kit_closure


end

end LcgRemA

end TwoDualizableData

end Cattrace
