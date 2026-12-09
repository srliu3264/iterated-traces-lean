import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.KC.P55

/-!
# rcR_sideA_leaf: the cast facts of the κ-runs, part 56 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 2 of `kL62` is a cast (kit). -/
theorem kL62Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL62Step2 d M N P) := by
  unfold kL62Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL62Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL62Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL62` is a cast (kit). -/
theorem kL62Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL62Step4 d M N P) := by
  unfold kL62Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL62` is a cast (kit). -/
theorem kL62Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL62Step5 d M N P) := by
  unfold kL62Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL62` is a cast (kit). -/
theorem kL62Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL62Step6 d M N P) := by
  unfold kL62Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL62` is a cast (kit). -/
theorem kL62Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL62Step7 d M N P) := by
  unfold kL62Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL62` is a cast (kit). -/
theorem kL62Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL62Step8 d M N P) := by
  unfold kL62Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kL62` is a cast (kit). -/
theorem kL62Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL62Step9 d M N P) := by
  unfold kL62Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL63` is a cast (kit). -/
theorem kL63Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL63Step2 d M N P) := by
  unfold kL63Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL63Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL63Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL63` is a cast (kit). -/
theorem kL63Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL63Step4 d M N P) := by
  unfold kL63Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL63` is a cast (kit). -/
theorem kL63Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL63Step5 d M N P) := by
  unfold kL63Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL63` is a cast (kit). -/
theorem kL63Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL63Step6 d M N P) := by
  unfold kL63Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL63` is a cast (kit). -/
theorem kL63Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL63Step7 d M N P) := by
  unfold kL63Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL63` is a cast (kit). -/
theorem kL63Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL63Step8 d M N P) := by
  unfold kL63Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kL63` is a cast (kit). -/
theorem kL63Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL63Step9 d M N P) := by
  unfold kL63Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kL64` is a cast (kit). -/
theorem kL64Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL64Step1 d M N P) := by
  unfold kL64Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL64Brick1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL64Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL64` is a cast (kit). -/
theorem kL64Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL64Step3 d M N P) := by
  unfold kL64Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL64` is a cast (kit). -/
theorem kL64Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL64Step4 d M N P) := by
  unfold kL64Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL64` is a cast (kit). -/
theorem kL64Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL64Step5 d M N P) := by
  unfold kL64Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL64` is a cast (kit). -/
theorem kL64Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL64Step6 d M N P) := by
  unfold kL64Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL64` is a cast (kit). -/
theorem kL64Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL64Step7 d M N P) := by
  unfold kL64Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL64` is a cast (kit). -/
theorem kL64Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL64Step8 d M N P) := by
  unfold kL64Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL65` is a cast (kit). -/
theorem kL65Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL65Step2 d M N P) := by
  unfold kL65Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL65` is a cast (kit). -/
theorem kL65Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL65Step3 d M N P) := by
  unfold kL65Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL65` is a cast (kit). -/
theorem kL65Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL65Step4 d M N P) := by
  unfold kL65Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL65` is a cast (kit). -/
theorem kL65Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL65Step5 d M N P) := by
  unfold kL65Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL65` is a cast (kit). -/
theorem kL65Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL65Step6 d M N P) := by
  unfold kL65Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL65` is a cast (kit). -/
theorem kL65Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL65Step7 d M N P) := by
  unfold kL65Step7
  kit_closure


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
