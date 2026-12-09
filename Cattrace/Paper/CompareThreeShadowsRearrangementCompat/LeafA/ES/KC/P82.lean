import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA.ES.KC.P81

/-!
# rcL_sideA_leaf: the cast facts of the κ-runs, part 82 (G4 erase+sort emitter, es_fold.py)
`<run>Step<k>_isCast`, `<run>Brick<k>_isCast` for every cast step of every κ-run (kit_closure); the squares use them.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcLSideALeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR96` is a cast (kit). -/
theorem kR96Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR96Step3 d M N P) := by
  unfold kR96Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR96` is a cast (kit). -/
theorem kR96Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR96Step4 d M N P) := by
  unfold kR96Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR97` is a cast (kit). -/
theorem kR97Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR97Step2 d M N P) := by
  unfold kR97Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR97Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR97Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR97` is a cast (kit). -/
theorem kR97Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR97Step3 d M N P) := by
  unfold kR97Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR97Brick3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR97Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR97` is a cast (kit). -/
theorem kR97Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR97Step5 d M N P) := by
  unfold kR97Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR97` is a cast (kit). -/
theorem kR97Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR97Step6 d M N P) := by
  unfold kR97Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR98` is a cast (kit). -/
theorem kR98Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR98Step2 d M N P) := by
  unfold kR98Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR98Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR98Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR98` is a cast (kit). -/
theorem kR98Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR98Step4 d M N P) := by
  unfold kR98Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR98` is a cast (kit). -/
theorem kR98Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR98Step5 d M N P) := by
  unfold kR98Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR99` is a cast (kit). -/
theorem kR99Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR99Step3 d M N P) := by
  unfold kR99Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR99` is a cast (kit). -/
theorem kR99Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR99Step4 d M N P) := by
  unfold kR99Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR100` is a cast (kit). -/
theorem kR100Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR100Step2 d M N P) := by
  unfold kR100Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR100` is a cast (kit). -/
theorem kR100Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR100Step3 d M N P) := by
  unfold kR100Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR101` is a cast (kit). -/
theorem kR101Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR101Step3 d M N P) := by
  unfold kR101Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR101` is a cast (kit). -/
theorem kR101Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR101Step4 d M N P) := by
  unfold kR101Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR102` is a cast (kit). -/
theorem kR102Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR102Step3 d M N P) := by
  unfold kR102Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR103` is a cast (kit). -/
theorem kR103Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR103Step4 d M N P) := by
  unfold kR103Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR104` is a cast (kit). -/
theorem kR104Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR104Step3 d M N P) := by
  unfold kR104Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR105` is a cast (kit). -/
theorem kR105Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR105Step2 d M N P) := by
  unfold kR105Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR106` is a cast (kit). -/
theorem kR106Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR106Step3 d M N P) := by
  unfold kR106Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR107` is a cast (kit). -/
theorem kR107Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR107Step3 d M N P) := by
  unfold kR107Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR107Brick3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideALeaf.kR107Aux1 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR107` is a cast (kit). -/
theorem kR107Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR107Step4 d M N P) := by
  unfold kR107Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR107` is a cast (kit). -/
theorem kR107Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR107Step5 d M N P) := by
  unfold kR107Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR107Brick5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideALeaf.kR107Aux2 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR108` is a cast (kit). -/
theorem kR108Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR108Step3 d M N P) := by
  unfold kR108Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR108Brick3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideALeaf.kR108Aux1 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR108` is a cast (kit). -/
theorem kR108Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR108Step4 d M N P) := by
  unfold kR108Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR108` is a cast (kit). -/
theorem kR108Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR108Step5 d M N P) := by
  unfold kR108Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR108Brick5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideALeaf.kR108Aux2 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR109` is a cast (kit). -/
theorem kR109Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR109Step3 d M N P) := by
  unfold kR109Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR109` is a cast (kit). -/
theorem kR109Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR109Step4 d M N P) := by
  unfold kR109Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR109Brick4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideALeaf.kR109Aux1 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR110` is a cast (kit). -/
theorem kR110Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR110Step3 d M N P) := by
  unfold kR110Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR110` is a cast (kit). -/
theorem kR110Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR110Step5 d M N P) := by
  unfold kR110Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR110` is a cast (kit). -/
theorem kR110Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR110Step6 d M N P) := by
  unfold kR110Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR110Brick6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideALeaf.kR110Aux1 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR110` is a cast (kit). -/
theorem kR110Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR110Step7 d M N P) := by
  unfold kR110Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR110Brick7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideALeaf.kR110Aux2 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR111` is a cast (kit). -/
theorem kR111Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR111Step4 d M N P) := by
  unfold kR111Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR111` is a cast (kit). -/
theorem kR111Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR111Step5 d M N P) := by
  unfold kR111Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR111Brick5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideALeaf.kR111Aux1 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR111` is a cast (kit). -/
theorem kR111Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR111Step6 d M N P) := by
  unfold kR111Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR111Brick6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideALeaf.kR111Aux2 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR112` is a cast (kit). -/
theorem kR112Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR112Step4 d M N P) := by
  unfold kR112Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR112` is a cast (kit). -/
theorem kR112Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR112Step5 d M N P) := by
  unfold kR112Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR112Brick5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideALeaf.kR112Aux1 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR113` is a cast (kit). -/
theorem kR113Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR113Step4 d M N P) := by
  unfold kR113Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR114` is a cast (kit). -/
theorem kR114Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR114Step4 d M N P) := by
  unfold kR114Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR115` is a cast (kit). -/
theorem kR115Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR115Step3 d M N P) := by
  unfold kR115Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR116` is a cast (kit). -/
theorem kR116Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR116Step2 d M N P) := by
  unfold kR116Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR117` is a cast (kit). -/
theorem kR117Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR117Step2 d M N P) := by
  unfold kR117Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR118` is a cast (kit). -/
theorem kR118Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR118Step2 d M N P) := by
  unfold kR118Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR119` is a cast (kit). -/
theorem kR119Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR119Step2 d M N P) := by
  unfold kR119Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR120` is a cast (kit). -/
theorem kR120Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR120Step2 d M N P) := by
  unfold kR120Step2
  kit_closure


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
