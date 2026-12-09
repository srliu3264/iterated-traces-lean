import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.KC.P29

/-!
# rcR_sideA_leaf: the cast facts of the κ-runs, part 30 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 3 of `kR14` is a cast (kit). -/
theorem kR14Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR14Step3 d M N P) := by
  unfold kR14Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR14` is a cast (kit). -/
theorem kR14Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR14Step8 d M N P) := by
  unfold kR14Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR14` is a cast (kit). -/
theorem kR14Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR14Step13 d M N P) := by
  unfold kR14Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR14` is a cast (kit). -/
theorem kR14Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR14Step18 d M N P) := by
  unfold kR14Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR14` is a cast (kit). -/
theorem kR14Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR14Step21 d M N P) := by
  unfold kR14Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kR14` is a cast (kit). -/
theorem kR14Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR14Step26 d M N P) := by
  unfold kR14Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR14Brick26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (blockInterchange P (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kR14` is a cast (kit). -/
theorem kR14Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR14Step28 d M N P) := by
  unfold kR14Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR14Brick28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR15` is a cast (kit). -/
theorem kR15Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR15Step3 d M N P) := by
  unfold kR15Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR15` is a cast (kit). -/
theorem kR15Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR15Step8 d M N P) := by
  unfold kR15Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR15` is a cast (kit). -/
theorem kR15Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR15Step13 d M N P) := by
  unfold kR15Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR15` is a cast (kit). -/
theorem kR15Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR15Step18 d M N P) := by
  unfold kR15Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kR15` is a cast (kit). -/
theorem kR15Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR15Step22 d M N P) := by
  unfold kR15Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR15` is a cast (kit). -/
theorem kR15Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR15Step27 d M N P) := by
  unfold kR15Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kR15` is a cast (kit). -/
theorem kR15Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR15Step29 d M N P) := by
  unfold kR15Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR16` is a cast (kit). -/
theorem kR16Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR16Step3 d M N P) := by
  unfold kR16Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR16` is a cast (kit). -/
theorem kR16Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR16Step8 d M N P) := by
  unfold kR16Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR16` is a cast (kit). -/
theorem kR16Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR16Step13 d M N P) := by
  unfold kR16Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR16` is a cast (kit). -/
theorem kR16Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR16Step18 d M N P) := by
  unfold kR16Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kR16` is a cast (kit). -/
theorem kR16Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR16Step23 d M N P) := by
  unfold kR16Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kR16` is a cast (kit). -/
theorem kR16Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR16Step28 d M N P) := by
  unfold kR16Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 30 of `kR16` is a cast (kit). -/
theorem kR16Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR16Step30 d M N P) := by
  unfold kR16Step30
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR17` is a cast (kit). -/
theorem kR17Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR17Step3 d M N P) := by
  unfold kR17Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR17` is a cast (kit). -/
theorem kR17Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR17Step8 d M N P) := by
  unfold kR17Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR17` is a cast (kit). -/
theorem kR17Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR17Step13 d M N P) := by
  unfold kR17Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR17` is a cast (kit). -/
theorem kR17Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR17Step18 d M N P) := by
  unfold kR17Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kR17` is a cast (kit). -/
theorem kR17Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR17Step22 d M N P) := by
  unfold kR17Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR17` is a cast (kit). -/
theorem kR17Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR17Step27 d M N P) := by
  unfold kR17Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kR17` is a cast (kit). -/
theorem kR17Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR17Step29 d M N P) := by
  unfold kR17Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR18` is a cast (kit). -/
theorem kR18Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR18Step2 d M N P) := by
  unfold kR18Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR18` is a cast (kit). -/
theorem kR18Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR18Step8 d M N P) := by
  unfold kR18Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR18` is a cast (kit). -/
theorem kR18Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR18Step12 d M N P) := by
  unfold kR18Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR18` is a cast (kit). -/
theorem kR18Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR18Step18 d M N P) := by
  unfold kR18Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kR18` is a cast (kit). -/
theorem kR18Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR18Step26 d M N P) := by
  unfold kR18Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kR18` is a cast (kit). -/
theorem kR18Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR18Step28 d M N P) := by
  unfold kR18Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR19` is a cast (kit). -/
theorem kR19Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR19Step2 d M N P) := by
  unfold kR19Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR19` is a cast (kit). -/
theorem kR19Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR19Step8 d M N P) := by
  unfold kR19Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR19` is a cast (kit). -/
theorem kR19Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR19Step12 d M N P) := by
  unfold kR19Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR19` is a cast (kit). -/
theorem kR19Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR19Step18 d M N P) := by
  unfold kR19Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR19` is a cast (kit). -/
theorem kR19Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR19Step27 d M N P) := by
  unfold kR19Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kR19` is a cast (kit). -/
theorem kR19Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR19Step29 d M N P) := by
  unfold kR19Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR20` is a cast (kit). -/
theorem kR20Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR20Step2 d M N P) := by
  unfold kR20Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR20` is a cast (kit). -/
theorem kR20Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR20Step8 d M N P) := by
  unfold kR20Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR20` is a cast (kit). -/
theorem kR20Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR20Step12 d M N P) := by
  unfold kR20Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR20` is a cast (kit). -/
theorem kR20Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR20Step18 d M N P) := by
  unfold kR20Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kR20` is a cast (kit). -/
theorem kR20Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR20Step28 d M N P) := by
  unfold kR20Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 30 of `kR20` is a cast (kit). -/
theorem kR20Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR20Step30 d M N P) := by
  unfold kR20Step30
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR21` is a cast (kit). -/
theorem kR21Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR21Step1 d M N P) := by
  unfold kR21Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR21` is a cast (kit). -/
theorem kR21Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR21Step7 d M N P) := by
  unfold kR21Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR21` is a cast (kit). -/
theorem kR21Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR21Step11 d M N P) := by
  unfold kR21Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR21` is a cast (kit). -/
theorem kR21Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR21Step17 d M N P) := by
  unfold kR21Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR21` is a cast (kit). -/
theorem kR21Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR21Step27 d M N P) := by
  unfold kR21Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kR21` is a cast (kit). -/
theorem kR21Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR21Step29 d M N P) := by
  unfold kR21Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR22` is a cast (kit). -/
theorem kR22Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR22Step6 d M N P) := by
  unfold kR22Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR22` is a cast (kit). -/
theorem kR22Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR22Step10 d M N P) := by
  unfold kR22Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR22` is a cast (kit). -/
theorem kR22Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR22Step16 d M N P) := by
  unfold kR22Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kR22` is a cast (kit). -/
theorem kR22Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR22Step26 d M N P) := by
  unfold kR22Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kR22` is a cast (kit). -/
theorem kR22Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR22Step28 d M N P) := by
  unfold kR22Step28
  kit_closure


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
