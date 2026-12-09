import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.KC.P30

/-!
# rcR_sideA_leaf: the cast facts of the κ-runs, part 31 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 5 of `kR23` is a cast (kit). -/
theorem kR23Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR23Step5 d M N P) := by
  unfold kR23Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR23` is a cast (kit). -/
theorem kR23Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR23Step9 d M N P) := by
  unfold kR23Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR23` is a cast (kit). -/
theorem kR23Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR23Step15 d M N P) := by
  unfold kR23Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kR23` is a cast (kit). -/
theorem kR23Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR23Step25 d M N P) := by
  unfold kR23Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR23` is a cast (kit). -/
theorem kR23Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR23Step27 d M N P) := by
  unfold kR23Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR24` is a cast (kit). -/
theorem kR24Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR24Step4 d M N P) := by
  unfold kR24Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR24` is a cast (kit). -/
theorem kR24Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR24Step8 d M N P) := by
  unfold kR24Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR24` is a cast (kit). -/
theorem kR24Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR24Step14 d M N P) := by
  unfold kR24Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kR24` is a cast (kit). -/
theorem kR24Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR24Step24 d M N P) := by
  unfold kR24Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kR24` is a cast (kit). -/
theorem kR24Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR24Step26 d M N P) := by
  unfold kR24Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR25` is a cast (kit). -/
theorem kR25Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR25Step4 d M N P) := by
  unfold kR25Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR25` is a cast (kit). -/
theorem kR25Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR25Step8 d M N P) := by
  unfold kR25Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR25` is a cast (kit). -/
theorem kR25Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR25Step14 d M N P) := by
  unfold kR25Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kR25` is a cast (kit). -/
theorem kR25Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR25Step24 d M N P) := by
  unfold kR25Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kR25` is a cast (kit). -/
theorem kR25Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR25Step26 d M N P) := by
  unfold kR25Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR26` is a cast (kit). -/
theorem kR26Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR26Step4 d M N P) := by
  unfold kR26Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR26` is a cast (kit). -/
theorem kR26Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR26Step7 d M N P) := by
  unfold kR26Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR26` is a cast (kit). -/
theorem kR26Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR26Step14 d M N P) := by
  unfold kR26Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kR26` is a cast (kit). -/
theorem kR26Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR26Step23 d M N P) := by
  unfold kR26Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kR26` is a cast (kit). -/
theorem kR26Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR26Step26 d M N P) := by
  unfold kR26Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kR26` is a cast (kit). -/
theorem kR26Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR26Step29 d M N P) := by
  unfold kR26Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR27` is a cast (kit). -/
theorem kR27Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR27Step4 d M N P) := by
  unfold kR27Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR27` is a cast (kit). -/
theorem kR27Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR27Step7 d M N P) := by
  unfold kR27Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR27` is a cast (kit). -/
theorem kR27Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR27Step14 d M N P) := by
  unfold kR27Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kR27` is a cast (kit). -/
theorem kR27Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR27Step24 d M N P) := by
  unfold kR27Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR27` is a cast (kit). -/
theorem kR27Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR27Step27 d M N P) := by
  unfold kR27Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 30 of `kR27` is a cast (kit). -/
theorem kR27Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR27Step30 d M N P) := by
  unfold kR27Step30
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR28` is a cast (kit). -/
theorem kR28Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR28Step4 d M N P) := by
  unfold kR28Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR28` is a cast (kit). -/
theorem kR28Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR28Step7 d M N P) := by
  unfold kR28Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR28` is a cast (kit). -/
theorem kR28Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR28Step14 d M N P) := by
  unfold kR28Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kR28` is a cast (kit). -/
theorem kR28Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR28Step25 d M N P) := by
  unfold kR28Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kR28` is a cast (kit). -/
theorem kR28Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR28Step28 d M N P) := by
  unfold kR28Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 31 of `kR28` is a cast (kit). -/
theorem kR28Step31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR28Step31 d M N P) := by
  unfold kR28Step31
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR29` is a cast (kit). -/
theorem kR29Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR29Step4 d M N P) := by
  unfold kR29Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR29` is a cast (kit). -/
theorem kR29Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR29Step6 d M N P) := by
  unfold kR29Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR29` is a cast (kit). -/
theorem kR29Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR29Step13 d M N P) := by
  unfold kR29Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kR29` is a cast (kit). -/
theorem kR29Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR29Step24 d M N P) := by
  unfold kR29Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR29` is a cast (kit). -/
theorem kR29Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR29Step27 d M N P) := by
  unfold kR29Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 30 of `kR29` is a cast (kit). -/
theorem kR29Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR29Step30 d M N P) := by
  unfold kR29Step30
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR30` is a cast (kit). -/
theorem kR30Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR30Step4 d M N P) := by
  unfold kR30Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR30` is a cast (kit). -/
theorem kR30Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR30Step12 d M N P) := by
  unfold kR30Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kR30` is a cast (kit). -/
theorem kR30Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR30Step23 d M N P) := by
  unfold kR30Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kR30` is a cast (kit). -/
theorem kR30Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR30Step26 d M N P) := by
  unfold kR30Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kR30` is a cast (kit). -/
theorem kR30Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR30Step29 d M N P) := by
  unfold kR30Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR31` is a cast (kit). -/
theorem kR31Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR31Step4 d M N P) := by
  unfold kR31Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR31` is a cast (kit). -/
theorem kR31Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR31Step11 d M N P) := by
  unfold kR31Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kR31` is a cast (kit). -/
theorem kR31Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR31Step22 d M N P) := by
  unfold kR31Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kR31` is a cast (kit). -/
theorem kR31Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR31Step25 d M N P) := by
  unfold kR31Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kR31` is a cast (kit). -/
theorem kR31Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR31Step28 d M N P) := by
  unfold kR31Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR32` is a cast (kit). -/
theorem kR32Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR32Step4 d M N P) := by
  unfold kR32Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR32` is a cast (kit). -/
theorem kR32Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR32Step10 d M N P) := by
  unfold kR32Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR32` is a cast (kit). -/
theorem kR32Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR32Step21 d M N P) := by
  unfold kR32Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kR32` is a cast (kit). -/
theorem kR32Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR32Step24 d M N P) := by
  unfold kR32Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR32` is a cast (kit). -/
theorem kR32Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR32Step27 d M N P) := by
  unfold kR32Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR33` is a cast (kit). -/
theorem kR33Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR33Step4 d M N P) := by
  unfold kR33Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR33` is a cast (kit). -/
theorem kR33Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR33Step10 d M N P) := by
  unfold kR33Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR33` is a cast (kit). -/
theorem kR33Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR33Step21 d M N P) := by
  unfold kR33Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kR33` is a cast (kit). -/
theorem kR33Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR33Step24 d M N P) := by
  unfold kR33Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kR33` is a cast (kit). -/
theorem kR33Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR33Step28 d M N P) := by
  unfold kR33Step28
  kit_closure


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
