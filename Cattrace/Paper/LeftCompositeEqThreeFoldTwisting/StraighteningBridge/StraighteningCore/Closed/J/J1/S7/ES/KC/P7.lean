import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.J.J1.S7.ES.KC.P6

/-!
# lcj1s7NB1: the cast facts of the κ-runs, part 7 (G4 erase+sort emitter, es_fold.py)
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

/-- The cast step 1 of `kR3` is a cast (kit). -/
theorem kR3Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Step1 d M N P) := by
  unfold kR3Step1
  kit_closure

/-- The cast step 2 of `kR3` is a cast (kit). -/
theorem kR3Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Step2 d M N P) := by
  unfold kR3Step2
  kit_closure

/-- The cast step 3 of `kR3` is a cast (kit). -/
theorem kR3Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Step3 d M N P) := by
  unfold kR3Step3
  kit_closure

/-- The cast step 4 of `kR3` is a cast (kit). -/
theorem kR3Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Step4 d M N P) := by
  unfold kR3Step4
  kit_closure

/-- The cast step 5 of `kR3` is a cast (kit). -/
theorem kR3Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Step5 d M N P) := by
  unfold kR3Step5
  kit_closure

/-- The cast step 8 of `kR3` is a cast (kit). -/
theorem kR3Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Step8 d M N P) := by
  unfold kR3Step8
  kit_closure

/-- The cast step 11 of `kR3` is a cast (kit). -/
theorem kR3Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Step11 d M N P) := by
  unfold kR3Step11
  kit_closure

/-- The cast step 15 of `kR3` is a cast (kit). -/
theorem kR3Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Step15 d M N P) := by
  unfold kR3Step15
  kit_closure

/-- The cast step 16 of `kR3` is a cast (kit). -/
theorem kR3Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Step16 d M N P) := by
  unfold kR3Step16
  kit_closure

/-- The cast step 18 of `kR3` is a cast (kit). -/
theorem kR3Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Step18 d M N P) := by
  unfold kR3Step18
  kit_closure

/-- The cast step 19 of `kR3` is a cast (kit). -/
theorem kR3Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Step19 d M N P) := by
  unfold kR3Step19
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kR3Aux1 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, d.dual)).symm))).symm ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) := by
  kit_closure

/-- The cast step 20 of `kR3` is a cast (kit). -/
theorem kR3Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Step20 d M N P) := by
  unfold kR3Step20
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))))) (tlWhisk A ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, d.dual)).symm)))) ≪≫ (kR3Aux2 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))).symm ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual))))))) := by
  kit_closure

/-- The cast step 22 of `kR3` is a cast (kit). -/
theorem kR3Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Step22 d M N P) := by
  unfold kR3Step22
  kit_closure

/-- The cast step 24 of `kR3` is a cast (kit). -/
theorem kR3Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Step24 d M N P) := by
  unfold kR3Step24
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kR3Aux3 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, d.dual)).symm)))).symm ((assocInv d.dual A (A ⊗ d.dual)) ≫ ((assocInv (d.dual ⊗ A) A d.dual) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))))) := by
  kit_closure

/-- The cast step 25 of `kR3` is a cast (kit). -/
theorem kR3Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Step25 d M N P) := by
  unfold kR3Step25
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (d.dual ⊗ A) d.dual (A ⊗ d.dual)) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ d.dual))))))) (tlWhisk d.dual (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, d.dual)).symm))))) ≪≫ (kR3Aux4 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm))))).symm ((assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (d.dual ⊗ A) d.dual (A ⊗ d.dual)) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ d.dual)))))))) := by
  kit_closure

/-- The cast step 26 of `kR3` is a cast (kit). -/
theorem kR3Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Step26 d M N P) := by
  unfold kR3Step26
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))) ≪≫ (kR3Aux5 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))).symm ((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (A ⊗ d.dual))))))))) := by
  kit_closure

/-- The cast step 28 of `kR3` is a cast (kit). -/
theorem kR3Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Step28 d M N P) := by
  unfold kR3Step28
  kit_closure

/-- The cast step 29 of `kR3` is a cast (kit). -/
theorem kR3Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Step29 d M N P) := by
  unfold kR3Step29
  kit_closure

/-- The cast step 31 of `kR3` is a cast (kit). -/
theorem kR3Step31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Step31 d M N P) := by
  unfold kR3Step31
  kit_closure

/-- The cast step 32 of `kR3` is a cast (kit). -/
theorem kR3Step32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Step32 d M N P) := by
  unfold kR3Step32
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Aux6 d M N P) := by
  kit_closure

/-- The cast step 33 of `kR3` is a cast (kit). -/
theorem kR3Step33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Step33 d M N P) := by
  unfold kR3Step33
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kR3Aux7 d M N P)) := by
  kit_closure

/-- The cast step 34 of `kR3` is a cast (kit). -/
theorem kR3Step34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Step34 d M N P) := by
  unfold kR3Step34
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kR3Aux8 d M N P)) := by
  kit_closure

/-- The cast step 35 of `kR3` is a cast (kit). -/
theorem kR3Step35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Step35 d M N P) := by
  unfold kR3Step35
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kR3Aux9 d M N P)) := by
  kit_closure

/-- The cast step 36 of `kR3` is a cast (kit). -/
theorem kR3Step36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Step36 d M N P) := by
  unfold kR3Step36
  kit_closure

/-- The cast step 37 of `kR3` is a cast (kit). -/
theorem kR3Step37_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Step37 d M N P) := by
  unfold kR3Step37
  kit_closure

/-- The cast step 38 of `kR3` is a cast (kit). -/
theorem kR3Step38_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Step38 d M N P) := by
  unfold kR3Step38
  kit_closure

/-- The cast step 39 of `kR3` is a cast (kit). -/
theorem kR3Step39_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Step39 d M N P) := by
  unfold kR3Step39
  kit_closure

/-- The cast step 40 of `kR3` is a cast (kit). -/
theorem kR3Step40_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Step40 d M N P) := by
  unfold kR3Step40
  kit_closure

/-- The cast step 41 of `kR3` is a cast (kit). -/
theorem kR3Step41_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Step41 d M N P) := by
  unfold kR3Step41
  kit_closure

/-- The cast step 42 of `kR3` is a cast (kit). -/
theorem kR3Step42_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Step42 d M N P) := by
  unfold kR3Step42
  kit_closure

/-- The cast step 43 of `kR3` is a cast (kit). -/
theorem kR3Step43_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Step43 d M N P) := by
  unfold kR3Step43
  kit_closure

/-- The cast step 44 of `kR3` is a cast (kit). -/
theorem kR3Step44_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kR3Step44 d M N P) := by
  unfold kR3Step44
  kit_closure


end

end TwoDualizableData

end Cattrace
