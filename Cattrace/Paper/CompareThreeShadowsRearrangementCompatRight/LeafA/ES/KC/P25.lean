import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.KC.P24

/-!
# rcR_sideA_leaf: the cast facts of the κ-runs, part 25 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 2 of `kL58` is a cast (kit). -/
theorem kL58Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL58Step2 d M N P) := by
  unfold kL58Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL58Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL58Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL58` is a cast (kit). -/
theorem kL58Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL58Step4 d M N P) := by
  unfold kL58Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL58` is a cast (kit). -/
theorem kL58Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL58Step5 d M N P) := by
  unfold kL58Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL58` is a cast (kit). -/
theorem kL58Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL58Step6 d M N P) := by
  unfold kL58Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL58` is a cast (kit). -/
theorem kL58Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL58Step7 d M N P) := by
  unfold kL58Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL58` is a cast (kit). -/
theorem kL58Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL58Step8 d M N P) := by
  unfold kL58Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL59` is a cast (kit). -/
theorem kL59Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL59Step2 d M N P) := by
  unfold kL59Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL59Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL59Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL59` is a cast (kit). -/
theorem kL59Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL59Step4 d M N P) := by
  unfold kL59Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL59` is a cast (kit). -/
theorem kL59Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL59Step5 d M N P) := by
  unfold kL59Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL59` is a cast (kit). -/
theorem kL59Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL59Step6 d M N P) := by
  unfold kL59Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL59` is a cast (kit). -/
theorem kL59Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL59Step7 d M N P) := by
  unfold kL59Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL59` is a cast (kit). -/
theorem kL59Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL59Step8 d M N P) := by
  unfold kL59Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kL59` is a cast (kit). -/
theorem kL59Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL59Step9 d M N P) := by
  unfold kL59Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL60` is a cast (kit). -/
theorem kL60Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL60Step2 d M N P) := by
  unfold kL60Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL60Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL60Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL60` is a cast (kit). -/
theorem kL60Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL60Step4 d M N P) := by
  unfold kL60Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL60` is a cast (kit). -/
theorem kL60Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL60Step5 d M N P) := by
  unfold kL60Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL60` is a cast (kit). -/
theorem kL60Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL60Step6 d M N P) := by
  unfold kL60Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL60` is a cast (kit). -/
theorem kL60Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL60Step7 d M N P) := by
  unfold kL60Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL60` is a cast (kit). -/
theorem kL60Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL60Step8 d M N P) := by
  unfold kL60Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kL60` is a cast (kit). -/
theorem kL60Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL60Step9 d M N P) := by
  unfold kL60Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL61` is a cast (kit). -/
theorem kL61Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL61Step2 d M N P) := by
  unfold kL61Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL61Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL61Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL61` is a cast (kit). -/
theorem kL61Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL61Step4 d M N P) := by
  unfold kL61Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL61` is a cast (kit). -/
theorem kL61Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL61Step5 d M N P) := by
  unfold kL61Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL61` is a cast (kit). -/
theorem kL61Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL61Step6 d M N P) := by
  unfold kL61Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL61` is a cast (kit). -/
theorem kL61Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL61Step7 d M N P) := by
  unfold kL61Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL61` is a cast (kit). -/
theorem kL61Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL61Step8 d M N P) := by
  unfold kL61Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kL61` is a cast (kit). -/
theorem kL61Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL61Step9 d M N P) := by
  unfold kL61Step9
  kit_closure


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
