import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.ES.KC.P25

/-!
# rcrRES: the cast facts of the κ-runs, part 26 (G4 erase+sort emitter, es_fold.py)
`<run>Step<k>_isCast`, `<run>Brick<k>_isCast` for every cast step of every κ-run (kit_closure); the squares use them.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcrRES

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR85` is a cast (kit). -/
theorem kR85Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR85Step1 d M N P) := by
  unfold kR85Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR85` is a cast (kit). -/
theorem kR85Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR85Step2 d M N P) := by
  unfold kR85Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR85Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR85Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR85` is a cast (kit). -/
theorem kR85Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR85Step3 d M N P) := by
  unfold kR85Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR85Brick3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR85Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR85` is a cast (kit). -/
theorem kR85Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR85Step10 d M N P) := by
  unfold kR85Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR85` is a cast (kit). -/
theorem kR85Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR85Step11 d M N P) := by
  unfold kR85Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR85Brick11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))))) ≪≫ (RcrRES.kR85Aux3 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))))).symm (((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR85` is a cast (kit). -/
theorem kR85Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR85Step12 d M N P) := by
  unfold kR85Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR85Brick12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))))) ≪≫ (RcrRES.kR85Aux4 d M N P).symm ≪≫ whiskerRightIso (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))))).symm ((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR86` is a cast (kit). -/
theorem kR86Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR86Step2 d M N P) := by
  unfold kR86Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR86` is a cast (kit). -/
theorem kR86Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR86Step6 d M N P) := by
  unfold kR86Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR87` is a cast (kit). -/
theorem kR87Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR87Step2 d M N P) := by
  unfold kR87Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR87` is a cast (kit). -/
theorem kR87Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR87Step4 d M N P) := by
  unfold kR87Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR87Brick4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR87Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR87` is a cast (kit). -/
theorem kR87Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR87Step7 d M N P) := by
  unfold kR87Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR88` is a cast (kit). -/
theorem kR88Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR88Step2 d M N P) := by
  unfold kR88Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR88` is a cast (kit). -/
theorem kR88Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR88Step7 d M N P) := by
  unfold kR88Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR89` is a cast (kit). -/
theorem kR89Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR89Step3 d M N P) := by
  unfold kR89Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR89` is a cast (kit). -/
theorem kR89Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR89Step5 d M N P) := by
  unfold kR89Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR89Brick5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR89Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR89` is a cast (kit). -/
theorem kR89Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR89Step8 d M N P) := by
  unfold kR89Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR90` is a cast (kit). -/
theorem kR90Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR90Step4 d M N P) := by
  unfold kR90Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR90` is a cast (kit). -/
theorem kR90Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR90Step6 d M N P) := by
  unfold kR90Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR90Brick6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR90Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR90` is a cast (kit). -/
theorem kR90Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR90Step9 d M N P) := by
  unfold kR90Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR91` is a cast (kit). -/
theorem kR91Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR91Step5 d M N P) := by
  unfold kR91Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR91` is a cast (kit). -/
theorem kR91Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR91Step7 d M N P) := by
  unfold kR91Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR91Brick7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR91Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR91` is a cast (kit). -/
theorem kR91Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR91Step10 d M N P) := by
  unfold kR91Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR92` is a cast (kit). -/
theorem kR92Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR92Step5 d M N P) := by
  unfold kR92Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR92` is a cast (kit). -/
theorem kR92Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR92Step7 d M N P) := by
  unfold kR92Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR92Brick7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR92Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR92` is a cast (kit). -/
theorem kR92Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR92Step10 d M N P) := by
  unfold kR92Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR93` is a cast (kit). -/
theorem kR93Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR93Step5 d M N P) := by
  unfold kR93Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR93` is a cast (kit). -/
theorem kR93Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR93Step7 d M N P) := by
  unfold kR93Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR93Brick7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR93Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR93` is a cast (kit). -/
theorem kR93Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR93Step9 d M N P) := by
  unfold kR93Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR94` is a cast (kit). -/
theorem kR94Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR94Step4 d M N P) := by
  unfold kR94Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR94` is a cast (kit). -/
theorem kR94Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR94Step6 d M N P) := by
  unfold kR94Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR94Brick6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR94Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR94` is a cast (kit). -/
theorem kR94Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR94Step8 d M N P) := by
  unfold kR94Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR95` is a cast (kit). -/
theorem kR95Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR95Step5 d M N P) := by
  unfold kR95Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR95` is a cast (kit). -/
theorem kR95Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR95Step7 d M N P) := by
  unfold kR95Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR95Brick7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR95Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR95` is a cast (kit). -/
theorem kR95Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcrRES.kR95Step9 d M N P) := by
  unfold kR95Step9
  kit_closure


end

end RcrRES

end TwoDualizableData

end Cattrace
