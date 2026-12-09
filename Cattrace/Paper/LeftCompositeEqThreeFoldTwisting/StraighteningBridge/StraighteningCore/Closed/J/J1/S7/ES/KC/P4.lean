import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.J.J1.S7.ES.KC.P3

/-!
# lcj1s7NB1: the cast facts of the κ-runs, part 4 (G4 erase+sort emitter, es_fold.py)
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

/-- The cast step 1 of `kL3` is a cast (kit). -/
theorem kL3Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Step1 d M N P) := by
  unfold kL3Step1
  kit_closure

/-- The cast step 2 of `kL3` is a cast (kit). -/
theorem kL3Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Step2 d M N P) := by
  unfold kL3Step2
  kit_closure

/-- The cast step 3 of `kL3` is a cast (kit). -/
theorem kL3Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Step3 d M N P) := by
  unfold kL3Step3
  kit_closure

/-- The cast step 4 of `kL3` is a cast (kit). -/
theorem kL3Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Step4 d M N P) := by
  unfold kL3Step4
  kit_closure

/-- The cast step 6 of `kL3` is a cast (kit). -/
theorem kL3Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Step6 d M N P) := by
  unfold kL3Step6
  kit_closure

/-- The cast step 9 of `kL3` is a cast (kit). -/
theorem kL3Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Step9 d M N P) := by
  unfold kL3Step9
  kit_closure

/-- The cast step 13 of `kL3` is a cast (kit). -/
theorem kL3Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Step13 d M N P) := by
  unfold kL3Step13
  kit_closure

/-- The cast step 14 of `kL3` is a cast (kit). -/
theorem kL3Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Step14 d M N P) := by
  unfold kL3Step14
  kit_closure

/-- The cast step 16 of `kL3` is a cast (kit). -/
theorem kL3Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Step16 d M N P) := by
  unfold kL3Step16
  kit_closure

/-- The cast step 17 of `kL3` is a cast (kit). -/
theorem kL3Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Step17 d M N P) := by
  unfold kL3Step17
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kL3Aux1 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, d.dual)).symm))).symm ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) := by
  kit_closure

/-- The cast step 18 of `kL3` is a cast (kit). -/
theorem kL3Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Step18 d M N P) := by
  unfold kL3Step18
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))))) (tlWhisk A ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, d.dual)).symm)))) ≪≫ (kL3Aux2 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))).symm ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual))))))) := by
  kit_closure

/-- The cast step 20 of `kL3` is a cast (kit). -/
theorem kL3Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Step20 d M N P) := by
  unfold kL3Step20
  kit_closure

/-- The cast step 22 of `kL3` is a cast (kit). -/
theorem kL3Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Step22 d M N P) := by
  unfold kL3Step22
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kL3Aux3 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, d.dual)).symm)))).symm ((assocInv d.dual A (A ⊗ d.dual)) ≫ ((assocInv (d.dual ⊗ A) A d.dual) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))))) := by
  kit_closure

/-- The cast step 23 of `kL3` is a cast (kit). -/
theorem kL3Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Step23 d M N P) := by
  unfold kL3Step23
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (d.dual ⊗ A) d.dual (A ⊗ d.dual)) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ d.dual))))))) (tlWhisk d.dual (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, d.dual)).symm))))) ≪≫ (kL3Aux4 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm))))).symm ((assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (d.dual ⊗ A) d.dual (A ⊗ d.dual)) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ d.dual)))))))) := by
  kit_closure

/-- The cast step 24 of `kL3` is a cast (kit). -/
theorem kL3Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Step24 d M N P) := by
  unfold kL3Step24
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))) ≪≫ (kL3Aux5 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))).symm ((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (A ⊗ d.dual))))))))) := by
  kit_closure

/-- The cast step 26 of `kL3` is a cast (kit). -/
theorem kL3Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Step26 d M N P) := by
  unfold kL3Step26
  kit_closure

/-- The cast step 27 of `kL3` is a cast (kit). -/
theorem kL3Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Step27 d M N P) := by
  unfold kL3Step27
  kit_closure

/-- The cast step 29 of `kL3` is a cast (kit). -/
theorem kL3Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Step29 d M N P) := by
  unfold kL3Step29
  kit_closure

/-- The cast step 30 of `kL3` is a cast (kit). -/
theorem kL3Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Step30 d M N P) := by
  unfold kL3Step30
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Aux6 d M N P) := by
  kit_closure

/-- The cast step 31 of `kL3` is a cast (kit). -/
theorem kL3Step31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Step31 d M N P) := by
  unfold kL3Step31
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kL3Aux7 d M N P)) := by
  kit_closure

/-- The cast step 32 of `kL3` is a cast (kit). -/
theorem kL3Step32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Step32 d M N P) := by
  unfold kL3Step32
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kL3Aux8 d M N P)) := by
  kit_closure

/-- The cast step 33 of `kL3` is a cast (kit). -/
theorem kL3Step33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Step33 d M N P) := by
  unfold kL3Step33
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL3Brick33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kL3Aux9 d M N P)) := by
  kit_closure

/-- The cast step 34 of `kL3` is a cast (kit). -/
theorem kL3Step34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Step34 d M N P) := by
  unfold kL3Step34
  kit_closure

/-- The cast step 35 of `kL3` is a cast (kit). -/
theorem kL3Step35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Step35 d M N P) := by
  unfold kL3Step35
  kit_closure

/-- The cast step 36 of `kL3` is a cast (kit). -/
theorem kL3Step36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Step36 d M N P) := by
  unfold kL3Step36
  kit_closure

/-- The cast step 37 of `kL3` is a cast (kit). -/
theorem kL3Step37_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Step37 d M N P) := by
  unfold kL3Step37
  kit_closure

/-- The cast step 38 of `kL3` is a cast (kit). -/
theorem kL3Step38_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Step38 d M N P) := by
  unfold kL3Step38
  kit_closure

/-- The cast step 39 of `kL3` is a cast (kit). -/
theorem kL3Step39_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Step39 d M N P) := by
  unfold kL3Step39
  kit_closure

/-- The cast step 40 of `kL3` is a cast (kit). -/
theorem kL3Step40_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Step40 d M N P) := by
  unfold kL3Step40
  kit_closure

/-- The cast step 41 of `kL3` is a cast (kit). -/
theorem kL3Step41_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Step41 d M N P) := by
  unfold kL3Step41
  kit_closure

/-- The cast step 42 of `kL3` is a cast (kit). -/
theorem kL3Step42_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL3Step42 d M N P) := by
  unfold kL3Step42
  kit_closure


end

end TwoDualizableData

end Cattrace
