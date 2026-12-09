import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.KC.P26

/-!
# rcR_sideA_leaf: the cast facts of the κ-runs, part 27 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 3 of `kL74` is a cast (kit). -/
theorem kL74Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL74Step3 d M N P) := by
  unfold kL74Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL74` is a cast (kit). -/
theorem kL74Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL74Step4 d M N P) := by
  unfold kL74Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL74Brick4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL74Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL74` is a cast (kit). -/
theorem kL74Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL74Step5 d M N P) := by
  unfold kL74Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL74` is a cast (kit). -/
theorem kL74Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL74Step6 d M N P) := by
  unfold kL74Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL74` is a cast (kit). -/
theorem kL74Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL74Step7 d M N P) := by
  unfold kL74Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL74` is a cast (kit). -/
theorem kL74Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL74Step8 d M N P) := by
  unfold kL74Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kL74` is a cast (kit). -/
theorem kL74Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL74Step9 d M N P) := by
  unfold kL74Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kL74` is a cast (kit). -/
theorem kL74Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL74Step10 d M N P) := by
  unfold kL74Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kL74` is a cast (kit). -/
theorem kL74Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL74Step11 d M N P) := by
  unfold kL74Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL75` is a cast (kit). -/
theorem kL75Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL75Step2 d M N P) := by
  unfold kL75Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL75` is a cast (kit). -/
theorem kL75Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL75Step3 d M N P) := by
  unfold kL75Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL75Brick3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL75Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL75` is a cast (kit). -/
theorem kL75Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL75Step4 d M N P) := by
  unfold kL75Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL75` is a cast (kit). -/
theorem kL75Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL75Step5 d M N P) := by
  unfold kL75Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL75` is a cast (kit). -/
theorem kL75Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL75Step6 d M N P) := by
  unfold kL75Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL75` is a cast (kit). -/
theorem kL75Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL75Step7 d M N P) := by
  unfold kL75Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL75` is a cast (kit). -/
theorem kL75Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL75Step8 d M N P) := by
  unfold kL75Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kL75` is a cast (kit). -/
theorem kL75Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL75Step9 d M N P) := by
  unfold kL75Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kL75` is a cast (kit). -/
theorem kL75Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL75Step10 d M N P) := by
  unfold kL75Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kL76` is a cast (kit). -/
theorem kL76Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL76Step1 d M N P) := by
  unfold kL76Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL76` is a cast (kit). -/
theorem kL76Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL76Step2 d M N P) := by
  unfold kL76Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL76Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL76Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL76` is a cast (kit). -/
theorem kL76Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL76Step3 d M N P) := by
  unfold kL76Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL76` is a cast (kit). -/
theorem kL76Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL76Step4 d M N P) := by
  unfold kL76Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL76` is a cast (kit). -/
theorem kL76Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL76Step5 d M N P) := by
  unfold kL76Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL76` is a cast (kit). -/
theorem kL76Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL76Step6 d M N P) := by
  unfold kL76Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL76` is a cast (kit). -/
theorem kL76Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL76Step7 d M N P) := by
  unfold kL76Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL76` is a cast (kit). -/
theorem kL76Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL76Step8 d M N P) := by
  unfold kL76Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kL76` is a cast (kit). -/
theorem kL76Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL76Step9 d M N P) := by
  unfold kL76Step9
  kit_closure


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
