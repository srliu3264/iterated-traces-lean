import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.KC.P25

/-!
# rcR_sideA_leaf: the cast facts of the κ-runs, part 26 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 2 of `kL66` is a cast (kit). -/
theorem kL66Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL66Step2 d M N P) := by
  unfold kL66Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL66` is a cast (kit). -/
theorem kL66Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL66Step3 d M N P) := by
  unfold kL66Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL66` is a cast (kit). -/
theorem kL66Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL66Step4 d M N P) := by
  unfold kL66Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL66` is a cast (kit). -/
theorem kL66Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL66Step5 d M N P) := by
  unfold kL66Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL66` is a cast (kit). -/
theorem kL66Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL66Step6 d M N P) := by
  unfold kL66Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL66` is a cast (kit). -/
theorem kL66Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL66Step7 d M N P) := by
  unfold kL66Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kL67` is a cast (kit). -/
theorem kL67Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL67Step1 d M N P) := by
  unfold kL67Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL67Brick1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL67Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL67` is a cast (kit). -/
theorem kL67Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL67Step2 d M N P) := by
  unfold kL67Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL67Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL67Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kL67` is a cast (kit). -/
theorem kL67Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL67Step9 d M N P) := by
  unfold kL67Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kL67` is a cast (kit). -/
theorem kL67Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL67Step10 d M N P) := by
  unfold kL67Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kL67` is a cast (kit). -/
theorem kL67Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL67Step11 d M N P) := by
  unfold kL67Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kL67` is a cast (kit). -/
theorem kL67Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL67Step12 d M N P) := by
  unfold kL67Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kL67` is a cast (kit). -/
theorem kL67Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL67Step13 d M N P) := by
  unfold kL67Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kL67` is a cast (kit). -/
theorem kL67Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL67Step14 d M N P) := by
  unfold kL67Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kL68` is a cast (kit). -/
theorem kL68Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL68Step1 d M N P) := by
  unfold kL68Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL68Brick1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL68Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL68` is a cast (kit). -/
theorem kL68Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL68Step8 d M N P) := by
  unfold kL68Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kL68` is a cast (kit). -/
theorem kL68Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL68Step9 d M N P) := by
  unfold kL68Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kL68` is a cast (kit). -/
theorem kL68Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL68Step10 d M N P) := by
  unfold kL68Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kL68` is a cast (kit). -/
theorem kL68Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL68Step11 d M N P) := by
  unfold kL68Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kL68` is a cast (kit). -/
theorem kL68Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL68Step12 d M N P) := by
  unfold kL68Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kL68` is a cast (kit). -/
theorem kL68Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL68Step13 d M N P) := by
  unfold kL68Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL69` is a cast (kit). -/
theorem kL69Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL69Step7 d M N P) := by
  unfold kL69Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL69` is a cast (kit). -/
theorem kL69Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL69Step8 d M N P) := by
  unfold kL69Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kL69` is a cast (kit). -/
theorem kL69Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL69Step9 d M N P) := by
  unfold kL69Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kL69` is a cast (kit). -/
theorem kL69Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL69Step10 d M N P) := by
  unfold kL69Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kL69` is a cast (kit). -/
theorem kL69Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL69Step11 d M N P) := by
  unfold kL69Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kL69` is a cast (kit). -/
theorem kL69Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL69Step12 d M N P) := by
  unfold kL69Step12
  kit_closure


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
