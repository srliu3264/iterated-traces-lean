import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafB.ES.KC.P32

/-!
# rcR_sideB_leaf: the cast facts of the κ-runs, part 33 (G4 erase+sort emitter, es_fold.py)
`<run>Step<k>_isCast`, `<run>Brick<k>_isCast` for every cast step of every κ-run (kit_closure); the squares use them.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcRSideBLeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR38` is a cast (kit). -/
theorem kR38Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR38Step5 d M N P) := by
  unfold kR38Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR38` is a cast (kit). -/
theorem kR38Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR38Step6 d M N P) := by
  unfold kR38Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR38` is a cast (kit). -/
theorem kR38Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR38Step7 d M N P) := by
  unfold kR38Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR39` is a cast (kit). -/
theorem kR39Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR39Step4 d M N P) := by
  unfold kR39Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR39` is a cast (kit). -/
theorem kR39Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR39Step5 d M N P) := by
  unfold kR39Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR39` is a cast (kit). -/
theorem kR39Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR39Step6 d M N P) := by
  unfold kR39Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR40` is a cast (kit). -/
theorem kR40Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR40Step3 d M N P) := by
  unfold kR40Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR40` is a cast (kit). -/
theorem kR40Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR40Step4 d M N P) := by
  unfold kR40Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR40` is a cast (kit). -/
theorem kR40Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR40Step5 d M N P) := by
  unfold kR40Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR41` is a cast (kit). -/
theorem kR41Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR41Step2 d M N P) := by
  unfold kR41Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR41` is a cast (kit). -/
theorem kR41Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR41Step3 d M N P) := by
  unfold kR41Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR41` is a cast (kit). -/
theorem kR41Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR41Step4 d M N P) := by
  unfold kR41Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR42` is a cast (kit). -/
theorem kR42Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR42Step1 d M N P) := by
  unfold kR42Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR42` is a cast (kit). -/
theorem kR42Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR42Step2 d M N P) := by
  unfold kR42Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR42` is a cast (kit). -/
theorem kR42Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR42Step3 d M N P) := by
  unfold kR42Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR43` is a cast (kit). -/
theorem kR43Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR43Step1 d M N P) := by
  unfold kR43Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR43` is a cast (kit). -/
theorem kR43Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR43Step2 d M N P) := by
  unfold kR43Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR44` is a cast (kit). -/
theorem kR44Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR44Step1 d M N P) := by
  unfold kR44Step1
  kit_closure


end

end RcRSideBLeaf

end TwoDualizableData

end Cattrace
