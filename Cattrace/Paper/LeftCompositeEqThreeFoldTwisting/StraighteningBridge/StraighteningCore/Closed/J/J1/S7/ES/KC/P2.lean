import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.J.J1.S7.ES.KC.P1

/-!
# lcj1s7NB1: the cast facts of the κ-runs, part 2 (G4 erase+sort emitter, es_fold.py)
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

/-- The cast step 1 of `kL1` is a cast (kit). -/
theorem kL1Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL1Step1 d M N P) := by
  unfold kL1Step1
  kit_closure

/-- The cast step 2 of `kL1` is a cast (kit). -/
theorem kL1Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL1Step2 d M N P) := by
  unfold kL1Step2
  kit_closure

/-- The cast step 3 of `kL1` is a cast (kit). -/
theorem kL1Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL1Step3 d M N P) := by
  unfold kL1Step3
  kit_closure

/-- The cast step 4 of `kL1` is a cast (kit). -/
theorem kL1Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL1Step4 d M N P) := by
  unfold kL1Step4
  kit_closure

/-- The cast step 5 of `kL1` is a cast (kit). -/
theorem kL1Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL1Step5 d M N P) := by
  unfold kL1Step5
  kit_closure

/-- The cast step 6 of `kL1` is a cast (kit). -/
theorem kL1Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL1Step6 d M N P) := by
  unfold kL1Step6
  kit_closure

/-- The cast step 7 of `kL1` is a cast (kit). -/
theorem kL1Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL1Step7 d M N P) := by
  unfold kL1Step7
  kit_closure

/-- The cast step 10 of `kL1` is a cast (kit). -/
theorem kL1Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL1Step10 d M N P) := by
  unfold kL1Step10
  kit_closure

/-- The cast step 13 of `kL1` is a cast (kit). -/
theorem kL1Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL1Step13 d M N P) := by
  unfold kL1Step13
  kit_closure

/-- The cast step 17 of `kL1` is a cast (kit). -/
theorem kL1Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL1Step17 d M N P) := by
  unfold kL1Step17
  kit_closure

/-- The cast step 18 of `kL1` is a cast (kit). -/
theorem kL1Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL1Step18 d M N P) := by
  unfold kL1Step18
  kit_closure

/-- The cast step 20 of `kL1` is a cast (kit). -/
theorem kL1Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL1Step20 d M N P) := by
  unfold kL1Step20
  kit_closure

/-- The cast step 21 of `kL1` is a cast (kit). -/
theorem kL1Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL1Step21 d M N P) := by
  unfold kL1Step21
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL1Brick21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kL1Aux1 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, d.dual)).symm))).symm ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) := by
  kit_closure

/-- The cast step 22 of `kL1` is a cast (kit). -/
theorem kL1Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL1Step22 d M N P) := by
  unfold kL1Step22
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL1Brick22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))))) (tlWhisk A ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, d.dual)).symm)))) ≪≫ (kL1Aux2 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))).symm ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual))))))) := by
  kit_closure

/-- The cast step 24 of `kL1` is a cast (kit). -/
theorem kL1Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL1Step24 d M N P) := by
  unfold kL1Step24
  kit_closure

/-- The cast step 26 of `kL1` is a cast (kit). -/
theorem kL1Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL1Step26 d M N P) := by
  unfold kL1Step26
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL1Brick26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kL1Aux3 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, d.dual)).symm)))).symm ((assocInv d.dual A (A ⊗ d.dual)) ≫ ((assocInv (d.dual ⊗ A) A d.dual) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))))) := by
  kit_closure

/-- The cast step 27 of `kL1` is a cast (kit). -/
theorem kL1Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL1Step27 d M N P) := by
  unfold kL1Step27
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL1Brick27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (d.dual ⊗ A) d.dual (A ⊗ d.dual)) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ d.dual))))))) (tlWhisk d.dual (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, d.dual)).symm))))) ≪≫ (kL1Aux4 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm))))).symm ((assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (d.dual ⊗ A) d.dual (A ⊗ d.dual)) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ d.dual)))))))) := by
  kit_closure

/-- The cast step 28 of `kL1` is a cast (kit). -/
theorem kL1Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL1Step28 d M N P) := by
  unfold kL1Step28
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL1Brick28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))) ≪≫ (kL1Aux5 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))).symm ((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (A ⊗ d.dual))))))))) := by
  kit_closure

/-- The cast step 30 of `kL1` is a cast (kit). -/
theorem kL1Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL1Step30 d M N P) := by
  unfold kL1Step30
  kit_closure

/-- The cast step 31 of `kL1` is a cast (kit). -/
theorem kL1Step31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL1Step31 d M N P) := by
  unfold kL1Step31
  kit_closure

/-- The cast step 33 of `kL1` is a cast (kit). -/
theorem kL1Step33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL1Step33 d M N P) := by
  unfold kL1Step33
  kit_closure

/-- The cast step 34 of `kL1` is a cast (kit). -/
theorem kL1Step34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL1Step34 d M N P) := by
  unfold kL1Step34
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL1Brick34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL1Aux6 d M N P) := by
  kit_closure

/-- The cast step 35 of `kL1` is a cast (kit). -/
theorem kL1Step35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL1Step35 d M N P) := by
  unfold kL1Step35
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL1Brick35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kL1Aux7 d M N P)) := by
  kit_closure

/-- The cast step 36 of `kL1` is a cast (kit). -/
theorem kL1Step36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL1Step36 d M N P) := by
  unfold kL1Step36
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL1Brick36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kL1Aux8 d M N P)) := by
  kit_closure

/-- The cast step 37 of `kL1` is a cast (kit). -/
theorem kL1Step37_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL1Step37 d M N P) := by
  unfold kL1Step37
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL1Brick37_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kL1Aux9 d M N P)) := by
  kit_closure

/-- The cast step 38 of `kL1` is a cast (kit). -/
theorem kL1Step38_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL1Step38 d M N P) := by
  unfold kL1Step38
  kit_closure

/-- The cast step 39 of `kL1` is a cast (kit). -/
theorem kL1Step39_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL1Step39 d M N P) := by
  unfold kL1Step39
  kit_closure

/-- The cast step 40 of `kL1` is a cast (kit). -/
theorem kL1Step40_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL1Step40 d M N P) := by
  unfold kL1Step40
  kit_closure

/-- The cast step 41 of `kL1` is a cast (kit). -/
theorem kL1Step41_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL1Step41 d M N P) := by
  unfold kL1Step41
  kit_closure

/-- The cast step 42 of `kL1` is a cast (kit). -/
theorem kL1Step42_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL1Step42 d M N P) := by
  unfold kL1Step42
  kit_closure

/-- The cast step 43 of `kL1` is a cast (kit). -/
theorem kL1Step43_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL1Step43 d M N P) := by
  unfold kL1Step43
  kit_closure

/-- The cast step 44 of `kL1` is a cast (kit). -/
theorem kL1Step44_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL1Step44 d M N P) := by
  unfold kL1Step44
  kit_closure

/-- The cast step 45 of `kL1` is a cast (kit). -/
theorem kL1Step45_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL1Step45 d M N P) := by
  unfold kL1Step45
  kit_closure

/-- The cast step 46 of `kL1` is a cast (kit). -/
theorem kL1Step46_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL1Step46 d M N P) := by
  unfold kL1Step46
  kit_closure


end

end TwoDualizableData

end Cattrace
