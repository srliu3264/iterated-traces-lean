import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.J.J1.S7.ES.KC.P2

/-!
# lcj1s7NB1: the cast facts of the κ-runs, part 3 (G4 erase+sort emitter, es_fold.py)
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

/-- The cast step 1 of `kL2` is a cast (kit). -/
theorem kL2Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL2Step1 d M N P) := by
  unfold kL2Step1
  kit_closure

/-- The cast step 2 of `kL2` is a cast (kit). -/
theorem kL2Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL2Step2 d M N P) := by
  unfold kL2Step2
  kit_closure

/-- The cast step 3 of `kL2` is a cast (kit). -/
theorem kL2Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL2Step3 d M N P) := by
  unfold kL2Step3
  kit_closure

/-- The cast step 4 of `kL2` is a cast (kit). -/
theorem kL2Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL2Step4 d M N P) := by
  unfold kL2Step4
  kit_closure

/-- The cast step 5 of `kL2` is a cast (kit). -/
theorem kL2Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL2Step5 d M N P) := by
  unfold kL2Step5
  kit_closure

/-- The cast step 7 of `kL2` is a cast (kit). -/
theorem kL2Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL2Step7 d M N P) := by
  unfold kL2Step7
  kit_closure

/-- The cast step 10 of `kL2` is a cast (kit). -/
theorem kL2Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL2Step10 d M N P) := by
  unfold kL2Step10
  kit_closure

/-- The cast step 14 of `kL2` is a cast (kit). -/
theorem kL2Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL2Step14 d M N P) := by
  unfold kL2Step14
  kit_closure

/-- The cast step 15 of `kL2` is a cast (kit). -/
theorem kL2Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL2Step15 d M N P) := by
  unfold kL2Step15
  kit_closure

/-- The cast step 17 of `kL2` is a cast (kit). -/
theorem kL2Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL2Step17 d M N P) := by
  unfold kL2Step17
  kit_closure

/-- The cast step 18 of `kL2` is a cast (kit). -/
theorem kL2Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL2Step18 d M N P) := by
  unfold kL2Step18
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL2Brick18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kL2Aux1 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, d.dual)).symm))).symm ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) := by
  kit_closure

/-- The cast step 19 of `kL2` is a cast (kit). -/
theorem kL2Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL2Step19 d M N P) := by
  unfold kL2Step19
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL2Brick19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))))) (tlWhisk A ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, d.dual)).symm)))) ≪≫ (kL2Aux2 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))).symm ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual))))))) := by
  kit_closure

/-- The cast step 21 of `kL2` is a cast (kit). -/
theorem kL2Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL2Step21 d M N P) := by
  unfold kL2Step21
  kit_closure

/-- The cast step 23 of `kL2` is a cast (kit). -/
theorem kL2Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL2Step23 d M N P) := by
  unfold kL2Step23
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL2Brick23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kL2Aux3 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, d.dual)).symm)))).symm ((assocInv d.dual A (A ⊗ d.dual)) ≫ ((assocInv (d.dual ⊗ A) A d.dual) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))))) := by
  kit_closure

/-- The cast step 24 of `kL2` is a cast (kit). -/
theorem kL2Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL2Step24 d M N P) := by
  unfold kL2Step24
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL2Brick24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (d.dual ⊗ A) d.dual (A ⊗ d.dual)) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ d.dual))))))) (tlWhisk d.dual (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, d.dual)).symm))))) ≪≫ (kL2Aux4 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm))))).symm ((assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (d.dual ⊗ A) d.dual (A ⊗ d.dual)) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ d.dual)))))))) := by
  kit_closure

/-- The cast step 25 of `kL2` is a cast (kit). -/
theorem kL2Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL2Step25 d M N P) := by
  unfold kL2Step25
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL2Brick25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))) ≪≫ (kL2Aux5 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))).symm ((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (A ⊗ d.dual))))))))) := by
  kit_closure

/-- The cast step 27 of `kL2` is a cast (kit). -/
theorem kL2Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL2Step27 d M N P) := by
  unfold kL2Step27
  kit_closure

/-- The cast step 28 of `kL2` is a cast (kit). -/
theorem kL2Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL2Step28 d M N P) := by
  unfold kL2Step28
  kit_closure

/-- The cast step 30 of `kL2` is a cast (kit). -/
theorem kL2Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL2Step30 d M N P) := by
  unfold kL2Step30
  kit_closure

/-- The cast step 31 of `kL2` is a cast (kit). -/
theorem kL2Step31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL2Step31 d M N P) := by
  unfold kL2Step31
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL2Brick31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL2Aux6 d M N P) := by
  kit_closure

/-- The cast step 32 of `kL2` is a cast (kit). -/
theorem kL2Step32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL2Step32 d M N P) := by
  unfold kL2Step32
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL2Brick32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kL2Aux7 d M N P)) := by
  kit_closure

/-- The cast step 33 of `kL2` is a cast (kit). -/
theorem kL2Step33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL2Step33 d M N P) := by
  unfold kL2Step33
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL2Brick33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kL2Aux8 d M N P)) := by
  kit_closure

/-- The cast step 34 of `kL2` is a cast (kit). -/
theorem kL2Step34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL2Step34 d M N P) := by
  unfold kL2Step34
  kit_closure

/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL2Brick34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((kL2Aux9 d M N P)) := by
  kit_closure

/-- The cast step 35 of `kL2` is a cast (kit). -/
theorem kL2Step35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL2Step35 d M N P) := by
  unfold kL2Step35
  kit_closure

/-- The cast step 36 of `kL2` is a cast (kit). -/
theorem kL2Step36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL2Step36 d M N P) := by
  unfold kL2Step36
  kit_closure

/-- The cast step 37 of `kL2` is a cast (kit). -/
theorem kL2Step37_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL2Step37 d M N P) := by
  unfold kL2Step37
  kit_closure

/-- The cast step 38 of `kL2` is a cast (kit). -/
theorem kL2Step38_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL2Step38 d M N P) := by
  unfold kL2Step38
  kit_closure

/-- The cast step 39 of `kL2` is a cast (kit). -/
theorem kL2Step39_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL2Step39 d M N P) := by
  unfold kL2Step39
  kit_closure

/-- The cast step 40 of `kL2` is a cast (kit). -/
theorem kL2Step40_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL2Step40 d M N P) := by
  unfold kL2Step40
  kit_closure

/-- The cast step 41 of `kL2` is a cast (kit). -/
theorem kL2Step41_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL2Step41 d M N P) := by
  unfold kL2Step41
  kit_closure

/-- The cast step 42 of `kL2` is a cast (kit). -/
theorem kL2Step42_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL2Step42 d M N P) := by
  unfold kL2Step42
  kit_closure

/-- The cast step 43 of `kL2` is a cast (kit). -/
theorem kL2Step43_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (kL2Step43 d M N P) := by
  unfold kL2Step43
  kit_closure


end

end TwoDualizableData

end Cattrace
