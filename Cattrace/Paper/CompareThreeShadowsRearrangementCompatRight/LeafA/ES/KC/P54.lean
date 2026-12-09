import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.KC.P53

/-!
# rcR_sideA_leaf: the cast facts of the κ-runs, part 54 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 7 of `kR97` is a cast (kit). -/
theorem kR97Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR97Step7 d M N P) := by
  unfold kR97Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR97` is a cast (kit). -/
theorem kR97Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR97Step8 d M N P) := by
  unfold kR97Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR97` is a cast (kit). -/
theorem kR97Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR97Step9 d M N P) := by
  unfold kR97Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR97` is a cast (kit). -/
theorem kR97Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR97Step10 d M N P) := by
  unfold kR97Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR97Brick10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR97Aux1 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR98` is a cast (kit). -/
theorem kR98Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR98Step6 d M N P) := by
  unfold kR98Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR98` is a cast (kit). -/
theorem kR98Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR98Step7 d M N P) := by
  unfold kR98Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR98` is a cast (kit). -/
theorem kR98Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR98Step8 d M N P) := by
  unfold kR98Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR98` is a cast (kit). -/
theorem kR98Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR98Step9 d M N P) := by
  unfold kR98Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR98Brick9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR98Aux1 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR99` is a cast (kit). -/
theorem kR99Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR99Step6 d M N P) := by
  unfold kR99Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR99` is a cast (kit). -/
theorem kR99Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR99Step7 d M N P) := by
  unfold kR99Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR99` is a cast (kit). -/
theorem kR99Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR99Step8 d M N P) := by
  unfold kR99Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR99` is a cast (kit). -/
theorem kR99Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR99Step9 d M N P) := by
  unfold kR99Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR99Brick9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR99Aux1 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR100` is a cast (kit). -/
theorem kR100Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR100Step5 d M N P) := by
  unfold kR100Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR100` is a cast (kit). -/
theorem kR100Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR100Step6 d M N P) := by
  unfold kR100Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR100` is a cast (kit). -/
theorem kR100Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR100Step7 d M N P) := by
  unfold kR100Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR100` is a cast (kit). -/
theorem kR100Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR100Step8 d M N P) := by
  unfold kR100Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR100Brick8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR100Aux1 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR101` is a cast (kit). -/
theorem kR101Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR101Step5 d M N P) := by
  unfold kR101Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR101` is a cast (kit). -/
theorem kR101Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR101Step6 d M N P) := by
  unfold kR101Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR101` is a cast (kit). -/
theorem kR101Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR101Step7 d M N P) := by
  unfold kR101Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR101` is a cast (kit). -/
theorem kR101Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR101Step8 d M N P) := by
  unfold kR101Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR101Brick8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR101Aux1 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR102` is a cast (kit). -/
theorem kR102Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR102Step6 d M N P) := by
  unfold kR102Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR102` is a cast (kit). -/
theorem kR102Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR102Step7 d M N P) := by
  unfold kR102Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR102` is a cast (kit). -/
theorem kR102Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR102Step8 d M N P) := by
  unfold kR102Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR102` is a cast (kit). -/
theorem kR102Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR102Step9 d M N P) := by
  unfold kR102Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR102Brick9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR102Aux1 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR103` is a cast (kit). -/
theorem kR103Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR103Step7 d M N P) := by
  unfold kR103Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR103` is a cast (kit). -/
theorem kR103Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR103Step8 d M N P) := by
  unfold kR103Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR103` is a cast (kit). -/
theorem kR103Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR103Step9 d M N P) := by
  unfold kR103Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR103` is a cast (kit). -/
theorem kR103Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR103Step10 d M N P) := by
  unfold kR103Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR103Brick10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR103Aux1 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR104` is a cast (kit). -/
theorem kR104Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR104Step8 d M N P) := by
  unfold kR104Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR104` is a cast (kit). -/
theorem kR104Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR104Step9 d M N P) := by
  unfold kR104Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR104` is a cast (kit). -/
theorem kR104Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR104Step10 d M N P) := by
  unfold kR104Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR104` is a cast (kit). -/
theorem kR104Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR104Step11 d M N P) := by
  unfold kR104Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR104Brick11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR104Aux1 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR105` is a cast (kit). -/
theorem kR105Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR105Step7 d M N P) := by
  unfold kR105Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR105` is a cast (kit). -/
theorem kR105Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR105Step8 d M N P) := by
  unfold kR105Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR105` is a cast (kit). -/
theorem kR105Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR105Step9 d M N P) := by
  unfold kR105Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR105` is a cast (kit). -/
theorem kR105Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR105Step10 d M N P) := by
  unfold kR105Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR105Brick10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR105Aux1 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR106` is a cast (kit). -/
theorem kR106Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR106Step7 d M N P) := by
  unfold kR106Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR106` is a cast (kit). -/
theorem kR106Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR106Step8 d M N P) := by
  unfold kR106Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR106` is a cast (kit). -/
theorem kR106Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR106Step9 d M N P) := by
  unfold kR106Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR106` is a cast (kit). -/
theorem kR106Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR106Step10 d M N P) := by
  unfold kR106Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR106Brick10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR106Aux1 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR107` is a cast (kit). -/
theorem kR107Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR107Step8 d M N P) := by
  unfold kR107Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR107` is a cast (kit). -/
theorem kR107Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR107Step9 d M N P) := by
  unfold kR107Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR107` is a cast (kit). -/
theorem kR107Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR107Step10 d M N P) := by
  unfold kR107Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR107` is a cast (kit). -/
theorem kR107Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR107Step11 d M N P) := by
  unfold kR107Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR107Brick11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR107Aux1 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR108` is a cast (kit). -/
theorem kR108Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR108Step9 d M N P) := by
  unfold kR108Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR108` is a cast (kit). -/
theorem kR108Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR108Step10 d M N P) := by
  unfold kR108Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR108` is a cast (kit). -/
theorem kR108Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR108Step11 d M N P) := by
  unfold kR108Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR108` is a cast (kit). -/
theorem kR108Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR108Step12 d M N P) := by
  unfold kR108Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR108Brick12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcRSideALeaf.kR108Aux1 d M N P)) := by
  kit_closure


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
