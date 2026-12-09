import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA.ES.KC.P83

/-!
# rcL_sideA_leaf: the cast facts of the κ-runs, part 84 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 1 of `kR141` is a cast (kit). -/
theorem kR141Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR141Step1 d M N P) := by
  unfold kR141Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR141` is a cast (kit). -/
theorem kR141Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR141Step2 d M N P) := by
  unfold kR141Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR141` is a cast (kit). -/
theorem kR141Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR141Step4 d M N P) := by
  unfold kR141Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR141` is a cast (kit). -/
theorem kR141Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR141Step5 d M N P) := by
  unfold kR141Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR141` is a cast (kit). -/
theorem kR141Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR141Step6 d M N P) := by
  unfold kR141Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR141` is a cast (kit). -/
theorem kR141Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR141Step7 d M N P) := by
  unfold kR141Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR141` is a cast (kit). -/
theorem kR141Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR141Step8 d M N P) := by
  unfold kR141Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR142` is a cast (kit). -/
theorem kR142Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR142Step1 d M N P) := by
  unfold kR142Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR142` is a cast (kit). -/
theorem kR142Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR142Step2 d M N P) := by
  unfold kR142Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR142` is a cast (kit). -/
theorem kR142Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR142Step3 d M N P) := by
  unfold kR142Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR142` is a cast (kit). -/
theorem kR142Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR142Step5 d M N P) := by
  unfold kR142Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR142` is a cast (kit). -/
theorem kR142Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR142Step6 d M N P) := by
  unfold kR142Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR142` is a cast (kit). -/
theorem kR142Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR142Step7 d M N P) := by
  unfold kR142Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR142` is a cast (kit). -/
theorem kR142Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR142Step8 d M N P) := by
  unfold kR142Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR142` is a cast (kit). -/
theorem kR142Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR142Step9 d M N P) := by
  unfold kR142Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR143` is a cast (kit). -/
theorem kR143Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR143Step2 d M N P) := by
  unfold kR143Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR143` is a cast (kit). -/
theorem kR143Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR143Step3 d M N P) := by
  unfold kR143Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR143` is a cast (kit). -/
theorem kR143Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR143Step4 d M N P) := by
  unfold kR143Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR143` is a cast (kit). -/
theorem kR143Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR143Step6 d M N P) := by
  unfold kR143Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR143` is a cast (kit). -/
theorem kR143Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR143Step7 d M N P) := by
  unfold kR143Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR143` is a cast (kit). -/
theorem kR143Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR143Step8 d M N P) := by
  unfold kR143Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR143` is a cast (kit). -/
theorem kR143Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR143Step9 d M N P) := by
  unfold kR143Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR143` is a cast (kit). -/
theorem kR143Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR143Step10 d M N P) := by
  unfold kR143Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR144` is a cast (kit). -/
theorem kR144Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR144Step3 d M N P) := by
  unfold kR144Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR144` is a cast (kit). -/
theorem kR144Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR144Step4 d M N P) := by
  unfold kR144Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR144` is a cast (kit). -/
theorem kR144Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR144Step5 d M N P) := by
  unfold kR144Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR144` is a cast (kit). -/
theorem kR144Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR144Step7 d M N P) := by
  unfold kR144Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR144` is a cast (kit). -/
theorem kR144Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR144Step8 d M N P) := by
  unfold kR144Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR144` is a cast (kit). -/
theorem kR144Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR144Step9 d M N P) := by
  unfold kR144Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR144` is a cast (kit). -/
theorem kR144Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR144Step10 d M N P) := by
  unfold kR144Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR144` is a cast (kit). -/
theorem kR144Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR144Step11 d M N P) := by
  unfold kR144Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR145` is a cast (kit). -/
theorem kR145Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR145Step3 d M N P) := by
  unfold kR145Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR145` is a cast (kit). -/
theorem kR145Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR145Step4 d M N P) := by
  unfold kR145Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR145` is a cast (kit). -/
theorem kR145Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR145Step6 d M N P) := by
  unfold kR145Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR145` is a cast (kit). -/
theorem kR145Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR145Step7 d M N P) := by
  unfold kR145Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR145` is a cast (kit). -/
theorem kR145Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR145Step8 d M N P) := by
  unfold kR145Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR145` is a cast (kit). -/
theorem kR145Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR145Step9 d M N P) := by
  unfold kR145Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR145` is a cast (kit). -/
theorem kR145Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR145Step10 d M N P) := by
  unfold kR145Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR146` is a cast (kit). -/
theorem kR146Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR146Step3 d M N P) := by
  unfold kR146Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR146` is a cast (kit). -/
theorem kR146Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR146Step5 d M N P) := by
  unfold kR146Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR146` is a cast (kit). -/
theorem kR146Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR146Step6 d M N P) := by
  unfold kR146Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR146` is a cast (kit). -/
theorem kR146Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR146Step7 d M N P) := by
  unfold kR146Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR146` is a cast (kit). -/
theorem kR146Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR146Step8 d M N P) := by
  unfold kR146Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR146` is a cast (kit). -/
theorem kR146Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR146Step9 d M N P) := by
  unfold kR146Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR147` is a cast (kit). -/
theorem kR147Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR147Step4 d M N P) := by
  unfold kR147Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR147` is a cast (kit). -/
theorem kR147Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR147Step5 d M N P) := by
  unfold kR147Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR147` is a cast (kit). -/
theorem kR147Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR147Step6 d M N P) := by
  unfold kR147Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR147` is a cast (kit). -/
theorem kR147Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR147Step7 d M N P) := by
  unfold kR147Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR147` is a cast (kit). -/
theorem kR147Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR147Step8 d M N P) := by
  unfold kR147Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR148` is a cast (kit). -/
theorem kR148Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR148Step4 d M N P) := by
  unfold kR148Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR148` is a cast (kit). -/
theorem kR148Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR148Step5 d M N P) := by
  unfold kR148Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR148` is a cast (kit). -/
theorem kR148Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR148Step6 d M N P) := by
  unfold kR148Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR148` is a cast (kit). -/
theorem kR148Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR148Step7 d M N P) := by
  unfold kR148Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR148` is a cast (kit). -/
theorem kR148Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR148Step8 d M N P) := by
  unfold kR148Step8
  kit_closure


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
