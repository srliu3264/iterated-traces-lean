import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.J.J1.S7.ES.K.P7
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase

/-!
# lcj1s7NB1: the cast facts of the κ-runs, part 1 (G4 erase+sort emitter, es_fold.py)
`<run>Step<k>_isCast`, `<run>Brick<k>_isCast` for every cast step of every κ-run (kit_closure); the squares use them.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-- The cast step 1 of `kL0` is a cast (kit). -/
theorem kL0Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL0Step1 d M N P) := by
  unfold kL0Step1
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (jumpUnderTop d.dual d.coev) := by
  kit_closure

/-- The cast step 2 of `kL0` is a cast (kit). -/
theorem kL0Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL0Step2 d M N P) := by
  unfold kL0Step2
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (jumpUnderStrand A d.dual d.coev) := by
  kit_closure

/-- The cast step 3 of `kL0` is a cast (kit). -/
theorem kL0Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL0Step3 d M N P) := by
  unfold kL0Step3
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (jumpUnderStrand A d.dual d.evDual) := by
  kit_closure

/-- The cast step 4 of `kL0` is a cast (kit). -/
theorem kL0Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL0Step4 d M N P) := by
  unfold kL0Step4
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (jumpUnderStrand d.dual (A ⊗ d.dual) d.evDual) := by
  kit_closure

/-- The cast step 5 of `kL0` is a cast (kit). -/
theorem kL0Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL0Step5 d M N P) := by
  unfold kL0Step5
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (jumpUnderStrand A (d.dual ⊗ (A ⊗ d.dual)) d.evDual) := by
  kit_closure

/-- The cast step 7 of `kL0` is a cast (kit). -/
theorem kL0Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL0Step7 d M N P) := by
  unfold kL0Step7
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.coev (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))) := by
  kit_closure

/-- The cast step 8 of `kL0` is a cast (kit). -/
theorem kL0Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL0Step8 d M N P) := by
  unfold kL0Step8
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.coev ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual))))))) := by
  kit_closure

/-- The cast step 11 of `kL0` is a cast (kit). -/
theorem kL0Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL0Step11 d M N P) := by
  unfold kL0Step11
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.coev (braid d.dual A)) := by
  kit_closure

/-- The cast step 14 of `kL0` is a cast (kit). -/
theorem kL0Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL0Step14 d M N P) := by
  unfold kL0Step14
  kit_closure

/-- The cast step 18 of `kL0` is a cast (kit). -/
theorem kL0Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL0Step18 d M N P) := by
  unfold kL0Step18
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.evDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))))) := by
  kit_closure

/-- The cast step 19 of `kL0` is a cast (kit). -/
theorem kL0Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL0Step19 d M N P) := by
  unfold kL0Step19
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.evDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual))))))))) := by
  kit_closure

/-- The cast step 21 of `kL0` is a cast (kit). -/
theorem kL0Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL0Step21 d M N P) := by
  unfold kL0Step21
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.evDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A)))))) := by
  kit_closure

/-- The cast step 22 of `kL0` is a cast (kit). -/
theorem kL0Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL0Step22 d M N P) := by
  unfold kL0Step22
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kL0Aux1 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, d.dual)).symm))).symm ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) := by
  kit_closure

/-- The cast step 23 of `kL0` is a cast (kit). -/
theorem kL0Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL0Step23 d M N P) := by
  unfold kL0Step23
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))))) (tlWhisk A ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, d.dual)).symm)))) ≪≫ (kL0Aux2 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))).symm ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual))))))) := by
  kit_closure

/-- The cast step 25 of `kL0` is a cast (kit). -/
theorem kL0Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL0Step25 d M N P) := by
  unfold kL0Step25
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (blockInterchange M (𝟙 d.dual ⊗ₘ (braid d.dual A))) := by
  kit_closure

/-- The cast step 27 of `kL0` is a cast (kit). -/
theorem kL0Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL0Step27 d M N P) := by
  unfold kL0Step27
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kL0Aux3 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, d.dual)).symm)))).symm ((assocInv d.dual A (A ⊗ d.dual)) ≫ ((assocInv (d.dual ⊗ A) A d.dual) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))))) := by
  kit_closure

/-- The cast step 28 of `kL0` is a cast (kit). -/
theorem kL0Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL0Step28 d M N P) := by
  unfold kL0Step28
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (d.dual ⊗ A) d.dual (A ⊗ d.dual)) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ d.dual))))))) (tlWhisk d.dual (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, d.dual)).symm))))) ≪≫ (kL0Aux4 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm))))).symm ((assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (d.dual ⊗ A) d.dual (A ⊗ d.dual)) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ d.dual)))))))) := by
  kit_closure

/-- The cast step 29 of `kL0` is a cast (kit). -/
theorem kL0Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL0Step29 d M N P) := by
  unfold kL0Step29
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))) ≪≫ (kL0Aux5 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))).symm ((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (A ⊗ d.dual))))))))) := by
  kit_closure

/-- The cast step 31 of `kL0` is a cast (kit). -/
theorem kL0Step31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL0Step31 d M N P) := by
  unfold kL0Step31
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (blockInterchange N (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))))) := by
  kit_closure

/-- The cast step 32 of `kL0` is a cast (kit). -/
theorem kL0Step32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL0Step32 d M N P) := by
  unfold kL0Step32
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (blockInterchange N (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual))))))))) := by
  kit_closure

/-- The cast step 34 of `kL0` is a cast (kit). -/
theorem kL0Step34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL0Step34 d M N P) := by
  unfold kL0Step34
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (blockInterchange N (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A)))))) := by
  kit_closure

/-- The cast step 35 of `kL0` is a cast (kit). -/
theorem kL0Step35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL0Step35 d M N P) := by
  unfold kL0Step35
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL0Aux6 d M N P) := by
  kit_closure

/-- The cast step 36 of `kL0` is a cast (kit). -/
theorem kL0Step36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL0Step36 d M N P) := by
  unfold kL0Step36
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kL0Aux7 d M N P)) := by
  kit_closure

/-- The cast step 37 of `kL0` is a cast (kit). -/
theorem kL0Step37_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL0Step37 d M N P) := by
  unfold kL0Step37
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick37_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kL0Aux8 d M N P)) := by
  kit_closure

/-- The cast step 38 of `kL0` is a cast (kit). -/
theorem kL0Step38_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL0Step38 d M N P) := by
  unfold kL0Step38
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick38_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kL0Aux9 d M N P)) := by
  kit_closure

/-- The cast step 39 of `kL0` is a cast (kit). -/
theorem kL0Step39_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL0Step39 d M N P) := by
  unfold kL0Step39
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick39_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (sinkAcrossCrossBottom₀ A d.ev d.dual) := by
  kit_closure

/-- The cast step 40 of `kL0` is a cast (kit). -/
theorem kL0Step40_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL0Step40 d M N P) := by
  unfold kL0Step40
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick40_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (slideUnderT d.coevDual d.dual (A ⊗ d.dual)) := by
  kit_closure

/-- The cast step 41 of `kL0` is a cast (kit). -/
theorem kL0Step41_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL0Step41 d M N P) := by
  unfold kL0Step41
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick41_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (slideUnderT d.ev A d.dual) := by
  kit_closure

/-- The cast step 42 of `kL0` is a cast (kit). -/
theorem kL0Step42_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL0Step42 d M N P) := by
  unfold kL0Step42
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick42_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (slideUnderT d.ev d.dual (A ⊗ d.dual)) := by
  kit_closure

/-- The cast step 43 of `kL0` is a cast (kit). -/
theorem kL0Step43_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL0Step43 d M N P) := by
  unfold kL0Step43
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick43_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (sinkAcrossCrossAbove d.dual A d.ev d.dual (A ⊗ d.dual)) := by
  kit_closure

/-- The cast step 44 of `kL0` is a cast (kit). -/
theorem kL0Step44_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL0Step44 d M N P) := by
  unfold kL0Step44
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick44_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (slideUnderT d.coevDual A (d.dual ⊗ (A ⊗ d.dual))) := by
  kit_closure

/-- The cast step 45 of `kL0` is a cast (kit). -/
theorem kL0Step45_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL0Step45 d M N P) := by
  unfold kL0Step45
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick45_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (sinkAcrossCrossAbove A A d.ev d.dual (d.dual ⊗ (A ⊗ d.dual))) := by
  kit_closure

/-- The cast step 46 of `kL0` is a cast (kit). -/
theorem kL0Step46_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL0Step46 d M N P) := by
  unfold kL0Step46
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick46_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (sinkBottomPast d.coevDual ((braid A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A))))) := by
  kit_closure

/-- The cast step 47 of `kL0` is a cast (kit). -/
theorem kL0Step47_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL0Step47 d M N P) := by
  unfold kL0Step47
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL0Brick47_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (sinkBottomPast d.ev (𝟙 d.dual ⊗ₘ ((braid A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))))) := by
  kit_closure


end

end TwoDualizableData

end Cattrace
