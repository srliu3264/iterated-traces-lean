import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRFrameTransport.ES.KC.P19

/-!
# xrs_frame_transport: the cast facts of the κ-runs, part 20 (G4 erase+sort emitter, es_fold.py)
`<run>Step<k>_isCast`, `<run>Brick<k>_isCast` for every cast step of every κ-run (kit_closure); the squares use them.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace XrsFrameTransport

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR9` is a cast (kit). -/
theorem kR9Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (XrsFrameTransport.kR9Step4 d M N P) := by
  unfold kR9Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR9` is a cast (kit). -/
theorem kR9Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (XrsFrameTransport.kR9Step5 d M N P) := by
  unfold kR9Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR9` is a cast (kit). -/
theorem kR9Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (XrsFrameTransport.kR9Step6 d M N P) := by
  unfold kR9Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR10` is a cast (kit). -/
theorem kR10Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (XrsFrameTransport.kR10Step3 d M N P) := by
  unfold kR10Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR10` is a cast (kit). -/
theorem kR10Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (XrsFrameTransport.kR10Step4 d M N P) := by
  unfold kR10Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR10` is a cast (kit). -/
theorem kR10Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (XrsFrameTransport.kR10Step5 d M N P) := by
  unfold kR10Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR11` is a cast (kit). -/
theorem kR11Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (XrsFrameTransport.kR11Step2 d M N P) := by
  unfold kR11Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR11` is a cast (kit). -/
theorem kR11Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (XrsFrameTransport.kR11Step3 d M N P) := by
  unfold kR11Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR11` is a cast (kit). -/
theorem kR11Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (XrsFrameTransport.kR11Step4 d M N P) := by
  unfold kR11Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR12` is a cast (kit). -/
theorem kR12Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (XrsFrameTransport.kR12Step1 d M N P) := by
  unfold kR12Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR12` is a cast (kit). -/
theorem kR12Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (XrsFrameTransport.kR12Step2 d M N P) := by
  unfold kR12Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR12` is a cast (kit). -/
theorem kR12Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (XrsFrameTransport.kR12Step3 d M N P) := by
  unfold kR12Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR13` is a cast (kit). -/
theorem kR13Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (XrsFrameTransport.kR13Step1 d M N P) := by
  unfold kR13Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR13` is a cast (kit). -/
theorem kR13Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (XrsFrameTransport.kR13Step2 d M N P) := by
  unfold kR13Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR14` is a cast (kit). -/
theorem kR14Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (XrsFrameTransport.kR14Step1 d M N P) := by
  unfold kR14Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR20` is a cast (kit). -/
theorem kR20Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (XrsFrameTransport.kR20Step2 d M N P) := by
  unfold kR20Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR20Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((XrsFrameTransport.kR20Aux1 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR20` is a cast (kit). -/
theorem kR20Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (XrsFrameTransport.kR20Step4 d M N P) := by
  unfold kR20Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR20Brick4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ d.dual) A (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR21` is a cast (kit). -/
theorem kR21Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (XrsFrameTransport.kR21Step3 d M N P) := by
  unfold kR21Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR24` is a cast (kit). -/
theorem kR24Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (XrsFrameTransport.kR24Step1 d M N P) := by
  unfold kR24Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR24Brick1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((XrsFrameTransport.kR24Aux1 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR24` is a cast (kit). -/
theorem kR24Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (XrsFrameTransport.kR24Step3 d M N P) := by
  unfold kR24Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR24Brick3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ ((((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assocInv (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR25` is a cast (kit). -/
theorem kR25Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (XrsFrameTransport.kR25Step2 d M N P) := by
  unfold kR25Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR29` is a cast (kit). -/
theorem kR29Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (XrsFrameTransport.kR29Step4 d M N P) := by
  unfold kR29Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR29Brick4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (((((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR32` is a cast (kit). -/
theorem kR32Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (XrsFrameTransport.kR32Step3 d M N P) := by
  unfold kR32Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR32` is a cast (kit). -/
theorem kR32Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (XrsFrameTransport.kR32Step4 d M N P) := by
  unfold kR32Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR32Brick4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual)))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR33` is a cast (kit). -/
theorem kR33Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (XrsFrameTransport.kR33Step3 d M N P) := by
  unfold kR33Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR36` is a cast (kit). -/
theorem kR36Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (XrsFrameTransport.kR36Step1 d M N P) := by
  unfold kR36Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR36Brick1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((XrsFrameTransport.kR36Aux1 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR36` is a cast (kit). -/
theorem kR36Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (XrsFrameTransport.kR36Step3 d M N P) := by
  unfold kR36Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR36Brick3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((XrsFrameTransport.kR36Aux2 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR36` is a cast (kit). -/
theorem kR36Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (XrsFrameTransport.kR36Step4 d M N P) := by
  unfold kR36Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR36Brick4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (sinkBottomPast d.coevDual ((((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR37` is a cast (kit). -/
theorem kR37Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (XrsFrameTransport.kR37Step2 d M N P) := by
  unfold kR37Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR37Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((XrsFrameTransport.kR37Aux1 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR37` is a cast (kit). -/
theorem kR37Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (XrsFrameTransport.kR37Step3 d M N P) := by
  unfold kR37Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR38` is a cast (kit). -/
theorem kR38Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (XrsFrameTransport.kR38Step2 d M N P) := by
  unfold kR38Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR40` is a cast (kit). -/
theorem kR40Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (XrsFrameTransport.kR40Step2 d M N P) := by
  unfold kR40Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR40Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual))) ≫ (assocInv d.dual A ((d.dual ⊗ A) ⊗ d.dual))) ≫ (assocInv (d.dual ⊗ A) (d.dual ⊗ A) d.dual)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc (d.dual ⊗ A) (d.dual ⊗ A) d.dual) ≫ ((assoc d.dual A ((d.dual ⊗ A) ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR43` is a cast (kit). -/
theorem kR43Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (XrsFrameTransport.kR43Step1 d M N P) := by
  unfold kR43Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR43Brick1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((XrsFrameTransport.kR43Aux1 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR43` is a cast (kit). -/
theorem kR43Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (XrsFrameTransport.kR43Step2 d M N P) := by
  unfold kR43Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR43Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ ((((assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (assocInv (A ⊗ d.dual) d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR44` is a cast (kit). -/
theorem kR44Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (XrsFrameTransport.kR44Step1 d M N P) := by
  unfold kR44Step1
  kit_closure


end

end XrsFrameTransport

end TwoDualizableData

end Cattrace
