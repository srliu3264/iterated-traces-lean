import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.KC.P31

/-!
# rcR_sideA_leaf: the cast facts of the κ-runs, part 32 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 4 of `kR34` is a cast (kit). -/
theorem kR34Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR34Step4 d M N P) := by
  unfold kR34Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR34` is a cast (kit). -/
theorem kR34Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR34Step10 d M N P) := by
  unfold kR34Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kR34` is a cast (kit). -/
theorem kR34Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR34Step20 d M N P) := by
  unfold kR34Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kR34` is a cast (kit). -/
theorem kR34Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR34Step25 d M N P) := by
  unfold kR34Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR34` is a cast (kit). -/
theorem kR34Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR34Step27 d M N P) := by
  unfold kR34Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR34Brick27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual)))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kR34` is a cast (kit). -/
theorem kR34Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR34Step29 d M N P) := by
  unfold kR34Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR35` is a cast (kit). -/
theorem kR35Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR35Step4 d M N P) := by
  unfold kR35Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR35` is a cast (kit). -/
theorem kR35Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR35Step10 d M N P) := by
  unfold kR35Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR35` is a cast (kit). -/
theorem kR35Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR35Step21 d M N P) := by
  unfold kR35Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kR35` is a cast (kit). -/
theorem kR35Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR35Step26 d M N P) := by
  unfold kR35Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kR35` is a cast (kit). -/
theorem kR35Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR35Step28 d M N P) := by
  unfold kR35Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 30 of `kR35` is a cast (kit). -/
theorem kR35Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR35Step30 d M N P) := by
  unfold kR35Step30
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR36` is a cast (kit). -/
theorem kR36Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR36Step4 d M N P) := by
  unfold kR36Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR36` is a cast (kit). -/
theorem kR36Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR36Step10 d M N P) := by
  unfold kR36Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kR36` is a cast (kit). -/
theorem kR36Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR36Step22 d M N P) := by
  unfold kR36Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR36` is a cast (kit). -/
theorem kR36Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR36Step27 d M N P) := by
  unfold kR36Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kR36` is a cast (kit). -/
theorem kR36Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR36Step29 d M N P) := by
  unfold kR36Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 31 of `kR36` is a cast (kit). -/
theorem kR36Step31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR36Step31 d M N P) := by
  unfold kR36Step31
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR37` is a cast (kit). -/
theorem kR37Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR37Step4 d M N P) := by
  unfold kR37Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR37` is a cast (kit). -/
theorem kR37Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR37Step10 d M N P) := by
  unfold kR37Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR37` is a cast (kit). -/
theorem kR37Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR37Step21 d M N P) := by
  unfold kR37Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kR37` is a cast (kit). -/
theorem kR37Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR37Step26 d M N P) := by
  unfold kR37Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kR37` is a cast (kit). -/
theorem kR37Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR37Step28 d M N P) := by
  unfold kR37Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 30 of `kR37` is a cast (kit). -/
theorem kR37Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR37Step30 d M N P) := by
  unfold kR37Step30
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR38` is a cast (kit). -/
theorem kR38Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR38Step4 d M N P) := by
  unfold kR38Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR38` is a cast (kit). -/
theorem kR38Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR38Step10 d M N P) := by
  unfold kR38Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kR38` is a cast (kit). -/
theorem kR38Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR38Step25 d M N P) := by
  unfold kR38Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR38` is a cast (kit). -/
theorem kR38Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR38Step27 d M N P) := by
  unfold kR38Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kR38` is a cast (kit). -/
theorem kR38Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR38Step29 d M N P) := by
  unfold kR38Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR39` is a cast (kit). -/
theorem kR39Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR39Step4 d M N P) := by
  unfold kR39Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR39` is a cast (kit). -/
theorem kR39Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR39Step10 d M N P) := by
  unfold kR39Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kR39` is a cast (kit). -/
theorem kR39Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR39Step26 d M N P) := by
  unfold kR39Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kR39` is a cast (kit). -/
theorem kR39Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR39Step28 d M N P) := by
  unfold kR39Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 30 of `kR39` is a cast (kit). -/
theorem kR39Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR39Step30 d M N P) := by
  unfold kR39Step30
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR40` is a cast (kit). -/
theorem kR40Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR40Step4 d M N P) := by
  unfold kR40Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR40` is a cast (kit). -/
theorem kR40Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR40Step10 d M N P) := by
  unfold kR40Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR40` is a cast (kit). -/
theorem kR40Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR40Step27 d M N P) := by
  unfold kR40Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kR40` is a cast (kit). -/
theorem kR40Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR40Step29 d M N P) := by
  unfold kR40Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 31 of `kR40` is a cast (kit). -/
theorem kR40Step31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR40Step31 d M N P) := by
  unfold kR40Step31
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR41` is a cast (kit). -/
theorem kR41Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR41Step4 d M N P) := by
  unfold kR41Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR41` is a cast (kit). -/
theorem kR41Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR41Step10 d M N P) := by
  unfold kR41Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kR41` is a cast (kit). -/
theorem kR41Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR41Step28 d M N P) := by
  unfold kR41Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 30 of `kR41` is a cast (kit). -/
theorem kR41Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR41Step30 d M N P) := by
  unfold kR41Step30
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 32 of `kR41` is a cast (kit). -/
theorem kR41Step32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR41Step32 d M N P) := by
  unfold kR41Step32
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR42` is a cast (kit). -/
theorem kR42Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR42Step4 d M N P) := by
  unfold kR42Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR42` is a cast (kit). -/
theorem kR42Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR42Step10 d M N P) := by
  unfold kR42Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kR42` is a cast (kit). -/
theorem kR42Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR42Step26 d M N P) := by
  unfold kR42Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kR42` is a cast (kit). -/
theorem kR42Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR42Step29 d M N P) := by
  unfold kR42Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 31 of `kR42` is a cast (kit). -/
theorem kR42Step31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR42Step31 d M N P) := by
  unfold kR42Step31
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 33 of `kR42` is a cast (kit). -/
theorem kR42Step33_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR42Step33 d M N P) := by
  unfold kR42Step33
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR43` is a cast (kit). -/
theorem kR43Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR43Step4 d M N P) := by
  unfold kR43Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR43` is a cast (kit). -/
theorem kR43Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR43Step10 d M N P) := by
  unfold kR43Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR43` is a cast (kit). -/
theorem kR43Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR43Step27 d M N P) := by
  unfold kR43Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 30 of `kR43` is a cast (kit). -/
theorem kR43Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR43Step30 d M N P) := by
  unfold kR43Step30
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 32 of `kR43` is a cast (kit). -/
theorem kR43Step32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR43Step32 d M N P) := by
  unfold kR43Step32
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 34 of `kR43` is a cast (kit). -/
theorem kR43Step34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR43Step34 d M N P) := by
  unfold kR43Step34
  kit_closure


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
