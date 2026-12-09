import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.KC.P57

/-!
# rcR_sideA_leaf: the cast facts of the κ-runs, part 58 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 1 of `kL77` is a cast (kit). -/
theorem kL77Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL77Step1 d M N P) := by
  unfold kL77Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL77Brick1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL77Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL77` is a cast (kit). -/
theorem kL77Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL77Step2 d M N P) := by
  unfold kL77Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL77` is a cast (kit). -/
theorem kL77Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL77Step3 d M N P) := by
  unfold kL77Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL77` is a cast (kit). -/
theorem kL77Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL77Step4 d M N P) := by
  unfold kL77Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL77` is a cast (kit). -/
theorem kL77Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL77Step5 d M N P) := by
  unfold kL77Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL77` is a cast (kit). -/
theorem kL77Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL77Step6 d M N P) := by
  unfold kL77Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL77` is a cast (kit). -/
theorem kL77Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL77Step7 d M N P) := by
  unfold kL77Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL77` is a cast (kit). -/
theorem kL77Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL77Step8 d M N P) := by
  unfold kL77Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kL78` is a cast (kit). -/
theorem kL78Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL78Step1 d M N P) := by
  unfold kL78Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL78` is a cast (kit). -/
theorem kL78Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL78Step2 d M N P) := by
  unfold kL78Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL78` is a cast (kit). -/
theorem kL78Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL78Step3 d M N P) := by
  unfold kL78Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL78` is a cast (kit). -/
theorem kL78Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL78Step4 d M N P) := by
  unfold kL78Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL78` is a cast (kit). -/
theorem kL78Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL78Step5 d M N P) := by
  unfold kL78Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL78` is a cast (kit). -/
theorem kL78Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL78Step6 d M N P) := by
  unfold kL78Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL78` is a cast (kit). -/
theorem kL78Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL78Step7 d M N P) := by
  unfold kL78Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kL79` is a cast (kit). -/
theorem kL79Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL79Step1 d M N P) := by
  unfold kL79Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL79` is a cast (kit). -/
theorem kL79Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL79Step2 d M N P) := by
  unfold kL79Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL79` is a cast (kit). -/
theorem kL79Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL79Step3 d M N P) := by
  unfold kL79Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL79` is a cast (kit). -/
theorem kL79Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL79Step4 d M N P) := by
  unfold kL79Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL79` is a cast (kit). -/
theorem kL79Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL79Step5 d M N P) := by
  unfold kL79Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL79` is a cast (kit). -/
theorem kL79Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL79Step6 d M N P) := by
  unfold kL79Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kL80` is a cast (kit). -/
theorem kL80Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL80Step1 d M N P) := by
  unfold kL80Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL80` is a cast (kit). -/
theorem kL80Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL80Step2 d M N P) := by
  unfold kL80Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL80` is a cast (kit). -/
theorem kL80Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL80Step3 d M N P) := by
  unfold kL80Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL80` is a cast (kit). -/
theorem kL80Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL80Step4 d M N P) := by
  unfold kL80Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL80` is a cast (kit). -/
theorem kL80Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL80Step5 d M N P) := by
  unfold kL80Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kL81` is a cast (kit). -/
theorem kL81Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL81Step1 d M N P) := by
  unfold kL81Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL81` is a cast (kit). -/
theorem kL81Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL81Step2 d M N P) := by
  unfold kL81Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL81` is a cast (kit). -/
theorem kL81Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL81Step3 d M N P) := by
  unfold kL81Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL81` is a cast (kit). -/
theorem kL81Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL81Step4 d M N P) := by
  unfold kL81Step4
  kit_closure


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
