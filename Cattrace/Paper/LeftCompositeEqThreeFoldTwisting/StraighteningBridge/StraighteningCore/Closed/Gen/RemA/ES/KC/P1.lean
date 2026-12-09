import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.Gen.RemA.ES.K.P133
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.J.J1.S17.ES.KC.P1
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.J.J1.S17.ES.KC.P2
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.J.J1.S7.ES.KC.P1
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.J.J1.S9.ES.KC.P1
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.J.J1.S9.ES.KC.P2

/-!
# lcgRemA: the cast facts of the κ-runs, part 1 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 1 of `kL0` is a cast (kit). -/
theorem kL0Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL0Step1 d M N P) := by
  unfold kL0Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL0` is a cast (kit). -/
theorem kL0Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL0Step2 d M N P) := by
  unfold kL0Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL0` is a cast (kit). -/
theorem kL0Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL0Step3 d M N P) := by
  unfold kL0Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL0` is a cast (kit). -/
theorem kL0Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL0Step6 d M N P) := by
  unfold kL0Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (jumpUnderStrand d.dual (A ⊗ d.dual) d.coev) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL0` is a cast (kit). -/
theorem kL0Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL0Step7 d M N P) := by
  unfold kL0Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (jumpUnderStrand A (d.dual ⊗ (A ⊗ d.dual)) d.coev) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL0` is a cast (kit). -/
theorem kL0Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL0Step8 d M N P) := by
  unfold kL0Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kL0` is a cast (kit). -/
theorem kL0Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL0Step12 d M N P) := by
  unfold kL0Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kL0` is a cast (kit). -/
theorem kL0Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL0Step13 d M N P) := by
  unfold kL0Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kL0` is a cast (kit). -/
theorem kL0Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL0Step16 d M N P) := by
  unfold kL0Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kL0` is a cast (kit). -/
theorem kL0Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL0Step19 d M N P) := by
  unfold kL0Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kL0` is a cast (kit). -/
theorem kL0Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL0Step23 d M N P) := by
  unfold kL0Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.evDual (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kL0` is a cast (kit). -/
theorem kL0Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL0Step24 d M N P) := by
  unfold kL0Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.evDual ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kL0` is a cast (kit). -/
theorem kL0Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL0Step26 d M N P) := by
  unfold kL0Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.evDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kL0` is a cast (kit). -/
theorem kL0Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL0Step27 d M N P) := by
  unfold kL0Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL0Aux1 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, d.dual)).symm))).symm ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kL0` is a cast (kit). -/
theorem kL0Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL0Step28 d M N P) := by
  unfold kL0Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))))) (tlWhisk A ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, d.dual)).symm)))) ≪≫ (LcgRemA.kL0Aux2 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))).symm ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 30 of `kL0` is a cast (kit). -/
theorem kL0Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL0Step30 d M N P) := by
  unfold kL0Step30
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 32 of `kL0` is a cast (kit). -/
theorem kL0Step32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL0Step32 d M N P) := by
  unfold kL0Step32
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL0Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 33 of `kL0` is a cast (kit). -/
theorem kL0Step33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL0Step33 d M N P) := by
  unfold kL0Step33
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL0Aux4 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 34 of `kL0` is a cast (kit). -/
theorem kL0Step34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL0Step34 d M N P) := by
  unfold kL0Step34
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL0Aux5 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, d.dual)).symm)))).symm ((assocInv d.dual A (A ⊗ d.dual)) ≫ ((assocInv (d.dual ⊗ A) A d.dual) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 36 of `kL0` is a cast (kit). -/
theorem kL0Step36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL0Step36 d M N P) := by
  unfold kL0Step36
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (blockInterchange N (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 37 of `kL0` is a cast (kit). -/
theorem kL0Step37_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL0Step37 d M N P) := by
  unfold kL0Step37
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick37_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (blockInterchange N ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 39 of `kL0` is a cast (kit). -/
theorem kL0Step39_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL0Step39 d M N P) := by
  unfold kL0Step39
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick39_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (blockInterchange N (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 40 of `kL0` is a cast (kit). -/
theorem kL0Step40_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL0Step40 d M N P) := by
  unfold kL0Step40
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick40_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL0Aux6 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 41 of `kL0` is a cast (kit). -/
theorem kL0Step41_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL0Step41 d M N P) := by
  unfold kL0Step41
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick41_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL0Aux7 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 42 of `kL0` is a cast (kit). -/
theorem kL0Step42_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL0Step42 d M N P) := by
  unfold kL0Step42
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick42_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL0Aux8 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 43 of `kL0` is a cast (kit). -/
theorem kL0Step43_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL0Step43 d M N P) := by
  unfold kL0Step43
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick43_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((LcgRemA.kL0Aux9 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 44 of `kL0` is a cast (kit). -/
theorem kL0Step44_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL0Step44 d M N P) := by
  unfold kL0Step44
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 45 of `kL0` is a cast (kit). -/
theorem kL0Step45_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL0Step45 d M N P) := by
  unfold kL0Step45
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 46 of `kL0` is a cast (kit). -/
theorem kL0Step46_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL0Step46 d M N P) := by
  unfold kL0Step46
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 47 of `kL0` is a cast (kit). -/
theorem kL0Step47_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL0Step47 d M N P) := by
  unfold kL0Step47
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 48 of `kL0` is a cast (kit). -/
theorem kL0Step48_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL0Step48 d M N P) := by
  unfold kL0Step48
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick48_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (slideUnderT d.ev A (d.dual ⊗ (A ⊗ d.dual))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 49 of `kL0` is a cast (kit). -/
theorem kL0Step49_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (LcgRemA.kL0Step49 d M N P) := by
  unfold kL0Step49
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick49_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (sinkBottomPast d.ev ((braid A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A))))) := by
  kit_closure


end

end LcgRemA

end TwoDualizableData

end Cattrace
