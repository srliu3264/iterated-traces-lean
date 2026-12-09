import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.KC.P54

/-!
# rcR_sideA_leaf: the cast facts of the κ-runs, part 55 (G4 erase+sort emitter, es_fold.py)
`<run>Step<k>_isCast`, `<run>Brick<k>_isCast` for every cast step of every κ-run (kit_closure); the squares use them.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcRSideALeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR109` is a cast (kit). -/
theorem kR109Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR109Step8 d M N P) := by
  unfold kR109Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR109` is a cast (kit). -/
theorem kR109Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR109Step9 d M N P) := by
  unfold kR109Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR109` is a cast (kit). -/
theorem kR109Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR109Step10 d M N P) := by
  unfold kR109Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR109` is a cast (kit). -/
theorem kR109Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR109Step11 d M N P) := by
  unfold kR109Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR109Brick11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR109Aux1 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR110` is a cast (kit). -/
theorem kR110Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR110Step7 d M N P) := by
  unfold kR110Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR110` is a cast (kit). -/
theorem kR110Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR110Step8 d M N P) := by
  unfold kR110Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR110` is a cast (kit). -/
theorem kR110Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR110Step9 d M N P) := by
  unfold kR110Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR110` is a cast (kit). -/
theorem kR110Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR110Step10 d M N P) := by
  unfold kR110Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR110Brick10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR110Aux1 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR111` is a cast (kit). -/
theorem kR111Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR111Step6 d M N P) := by
  unfold kR111Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR111` is a cast (kit). -/
theorem kR111Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR111Step7 d M N P) := by
  unfold kR111Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR111` is a cast (kit). -/
theorem kR111Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR111Step8 d M N P) := by
  unfold kR111Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR111` is a cast (kit). -/
theorem kR111Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR111Step9 d M N P) := by
  unfold kR111Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR111Brick9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR111Aux1 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR112` is a cast (kit). -/
theorem kR112Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR112Step5 d M N P) := by
  unfold kR112Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR112` is a cast (kit). -/
theorem kR112Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR112Step6 d M N P) := by
  unfold kR112Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR112` is a cast (kit). -/
theorem kR112Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR112Step7 d M N P) := by
  unfold kR112Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR112` is a cast (kit). -/
theorem kR112Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR112Step8 d M N P) := by
  unfold kR112Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR112Brick8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR112Aux1 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR113` is a cast (kit). -/
theorem kR113Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR113Step4 d M N P) := by
  unfold kR113Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR113` is a cast (kit). -/
theorem kR113Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR113Step5 d M N P) := by
  unfold kR113Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR113` is a cast (kit). -/
theorem kR113Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR113Step6 d M N P) := by
  unfold kR113Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR113` is a cast (kit). -/
theorem kR113Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR113Step7 d M N P) := by
  unfold kR113Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR113Brick7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR113Aux1 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR114` is a cast (kit). -/
theorem kR114Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR114Step3 d M N P) := by
  unfold kR114Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR114` is a cast (kit). -/
theorem kR114Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR114Step4 d M N P) := by
  unfold kR114Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR114` is a cast (kit). -/
theorem kR114Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR114Step5 d M N P) := by
  unfold kR114Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR114` is a cast (kit). -/
theorem kR114Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR114Step6 d M N P) := by
  unfold kR114Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR114Brick6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR114Aux1 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR115` is a cast (kit). -/
theorem kR115Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR115Step2 d M N P) := by
  unfold kR115Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR115` is a cast (kit). -/
theorem kR115Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR115Step3 d M N P) := by
  unfold kR115Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR115` is a cast (kit). -/
theorem kR115Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR115Step4 d M N P) := by
  unfold kR115Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR115` is a cast (kit). -/
theorem kR115Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR115Step5 d M N P) := by
  unfold kR115Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR115Brick5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR115Aux1 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR116` is a cast (kit). -/
theorem kR116Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR116Step1 d M N P) := by
  unfold kR116Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR116` is a cast (kit). -/
theorem kR116Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR116Step2 d M N P) := by
  unfold kR116Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR116` is a cast (kit). -/
theorem kR116Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR116Step3 d M N P) := by
  unfold kR116Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR116` is a cast (kit). -/
theorem kR116Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR116Step4 d M N P) := by
  unfold kR116Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR116Brick4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR116Aux1 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR117` is a cast (kit). -/
theorem kR117Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR117Step1 d M N P) := by
  unfold kR117Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR117` is a cast (kit). -/
theorem kR117Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR117Step2 d M N P) := by
  unfold kR117Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR117` is a cast (kit). -/
theorem kR117Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR117Step3 d M N P) := by
  unfold kR117Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR117Brick3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR117Aux1 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR118` is a cast (kit). -/
theorem kR118Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR118Step1 d M N P) := by
  unfold kR118Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR118` is a cast (kit). -/
theorem kR118Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR118Step2 d M N P) := by
  unfold kR118Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR118Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR118Aux1 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR119` is a cast (kit). -/
theorem kR119Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR119Step1 d M N P) := by
  unfold kR119Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR119Brick1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR119Aux1 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR121` is a cast (kit). -/
theorem kR121Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR121Step1 d M N P) := by
  unfold kR121Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR121Brick1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ d.dual))) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ ((assoc (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR121` is a cast (kit). -/
theorem kR121Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR121Step2 d M N P) := by
  unfold kR121Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR121Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual)))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR121` is a cast (kit). -/
theorem kR121Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR121Step3 d M N P) := by
  unfold kR121Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR121Brick3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR122` is a cast (kit). -/
theorem kR122Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR122Step1 d M N P) := by
  unfold kR122Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR122` is a cast (kit). -/
theorem kR122Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR122Step2 d M N P) := by
  unfold kR122Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR123` is a cast (kit). -/
theorem kR123Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR123Step1 d M N P) := by
  unfold kR123Step1
  kit_closure


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
