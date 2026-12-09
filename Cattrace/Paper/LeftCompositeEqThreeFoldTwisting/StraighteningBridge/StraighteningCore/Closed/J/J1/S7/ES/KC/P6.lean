import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.J.J1.S7.ES.KC.P5

/-!
# lcj1s7NB1: the cast facts of the κ-runs, part 6 (G4 erase+sort emitter, es_fold.py)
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

/-- The cast step 1 of `kR2` is a cast (kit). -/
theorem kR2Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR2Step1 d M N P) := by
  unfold kR2Step1
  kit_closure

/-- The cast step 2 of `kR2` is a cast (kit). -/
theorem kR2Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR2Step2 d M N P) := by
  unfold kR2Step2
  kit_closure

/-- The cast step 3 of `kR2` is a cast (kit). -/
theorem kR2Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR2Step3 d M N P) := by
  unfold kR2Step3
  kit_closure

/-- The cast step 4 of `kR2` is a cast (kit). -/
theorem kR2Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR2Step4 d M N P) := by
  unfold kR2Step4
  kit_closure

/-- The cast step 5 of `kR2` is a cast (kit). -/
theorem kR2Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR2Step5 d M N P) := by
  unfold kR2Step5
  kit_closure

/-- The cast step 6 of `kR2` is a cast (kit). -/
theorem kR2Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR2Step6 d M N P) := by
  unfold kR2Step6
  kit_closure

/-- The cast step 9 of `kR2` is a cast (kit). -/
theorem kR2Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR2Step9 d M N P) := by
  unfold kR2Step9
  kit_closure

/-- The cast step 12 of `kR2` is a cast (kit). -/
theorem kR2Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR2Step12 d M N P) := by
  unfold kR2Step12
  kit_closure

/-- The cast step 16 of `kR2` is a cast (kit). -/
theorem kR2Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR2Step16 d M N P) := by
  unfold kR2Step16
  kit_closure

/-- The cast step 17 of `kR2` is a cast (kit). -/
theorem kR2Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR2Step17 d M N P) := by
  unfold kR2Step17
  kit_closure

/-- The cast step 19 of `kR2` is a cast (kit). -/
theorem kR2Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR2Step19 d M N P) := by
  unfold kR2Step19
  kit_closure

/-- The cast step 20 of `kR2` is a cast (kit). -/
theorem kR2Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR2Step20 d M N P) := by
  unfold kR2Step20
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR2Brick20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kR2Aux1 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, d.dual)).symm))).symm ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) := by
  kit_closure

/-- The cast step 21 of `kR2` is a cast (kit). -/
theorem kR2Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR2Step21 d M N P) := by
  unfold kR2Step21
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR2Brick21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))))) (tlWhisk A ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, d.dual)).symm)))) ≪≫ (kR2Aux2 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))).symm ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual))))))) := by
  kit_closure

/-- The cast step 23 of `kR2` is a cast (kit). -/
theorem kR2Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR2Step23 d M N P) := by
  unfold kR2Step23
  kit_closure

/-- The cast step 25 of `kR2` is a cast (kit). -/
theorem kR2Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR2Step25 d M N P) := by
  unfold kR2Step25
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR2Brick25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kR2Aux3 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, d.dual)).symm)))).symm ((assocInv d.dual A (A ⊗ d.dual)) ≫ ((assocInv (d.dual ⊗ A) A d.dual) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))))) := by
  kit_closure

/-- The cast step 26 of `kR2` is a cast (kit). -/
theorem kR2Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR2Step26 d M N P) := by
  unfold kR2Step26
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR2Brick26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (d.dual ⊗ A) d.dual (A ⊗ d.dual)) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ d.dual))))))) (tlWhisk d.dual (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, d.dual)).symm))))) ≪≫ (kR2Aux4 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm))))).symm ((assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (d.dual ⊗ A) d.dual (A ⊗ d.dual)) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ d.dual)))))))) := by
  kit_closure

/-- The cast step 27 of `kR2` is a cast (kit). -/
theorem kR2Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR2Step27 d M N P) := by
  unfold kR2Step27
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR2Brick27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))) ≪≫ (kR2Aux5 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))).symm ((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (A ⊗ d.dual))))))))) := by
  kit_closure

/-- The cast step 29 of `kR2` is a cast (kit). -/
theorem kR2Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR2Step29 d M N P) := by
  unfold kR2Step29
  kit_closure

/-- The cast step 30 of `kR2` is a cast (kit). -/
theorem kR2Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR2Step30 d M N P) := by
  unfold kR2Step30
  kit_closure

/-- The cast step 32 of `kR2` is a cast (kit). -/
theorem kR2Step32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR2Step32 d M N P) := by
  unfold kR2Step32
  kit_closure

/-- The cast step 33 of `kR2` is a cast (kit). -/
theorem kR2Step33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR2Step33 d M N P) := by
  unfold kR2Step33
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR2Brick33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR2Aux6 d M N P) := by
  kit_closure

/-- The cast step 34 of `kR2` is a cast (kit). -/
theorem kR2Step34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR2Step34 d M N P) := by
  unfold kR2Step34
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR2Brick34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kR2Aux7 d M N P)) := by
  kit_closure

/-- The cast step 35 of `kR2` is a cast (kit). -/
theorem kR2Step35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR2Step35 d M N P) := by
  unfold kR2Step35
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR2Brick35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kR2Aux8 d M N P)) := by
  kit_closure

/-- The cast step 36 of `kR2` is a cast (kit). -/
theorem kR2Step36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR2Step36 d M N P) := by
  unfold kR2Step36
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR2Brick36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kR2Aux9 d M N P)) := by
  kit_closure

/-- The cast step 37 of `kR2` is a cast (kit). -/
theorem kR2Step37_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR2Step37 d M N P) := by
  unfold kR2Step37
  kit_closure

/-- The cast step 38 of `kR2` is a cast (kit). -/
theorem kR2Step38_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR2Step38 d M N P) := by
  unfold kR2Step38
  kit_closure

/-- The cast step 39 of `kR2` is a cast (kit). -/
theorem kR2Step39_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR2Step39 d M N P) := by
  unfold kR2Step39
  kit_closure

/-- The cast step 40 of `kR2` is a cast (kit). -/
theorem kR2Step40_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR2Step40 d M N P) := by
  unfold kR2Step40
  kit_closure

/-- The cast step 41 of `kR2` is a cast (kit). -/
theorem kR2Step41_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR2Step41 d M N P) := by
  unfold kR2Step41
  kit_closure

/-- The cast step 42 of `kR2` is a cast (kit). -/
theorem kR2Step42_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR2Step42 d M N P) := by
  unfold kR2Step42
  kit_closure

/-- The cast step 43 of `kR2` is a cast (kit). -/
theorem kR2Step43_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR2Step43 d M N P) := by
  unfold kR2Step43
  kit_closure

/-- The cast step 44 of `kR2` is a cast (kit). -/
theorem kR2Step44_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR2Step44 d M N P) := by
  unfold kR2Step44
  kit_closure

/-- The cast step 45 of `kR2` is a cast (kit). -/
theorem kR2Step45_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR2Step45 d M N P) := by
  unfold kR2Step45
  kit_closure


end

end TwoDualizableData

end Cattrace
