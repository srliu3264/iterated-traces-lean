import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafB.ES.KC.P31

/-!
# rcR_sideB_leaf: the cast facts of the κ-runs, part 32 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 2 of `kR30` is a cast (kit). -/
theorem kR30Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR30Step2 d M N P) := by
  unfold kR30Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR30Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR30Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR30` is a cast (kit). -/
theorem kR30Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR30Step3 d M N P) := by
  unfold kR30Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR30Brick3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR30Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR30` is a cast (kit). -/
theorem kR30Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR30Step4 d M N P) := by
  unfold kR30Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR30Brick4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR30Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR30` is a cast (kit). -/
theorem kR30Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR30Step5 d M N P) := by
  unfold kR30Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR30Brick5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR30Aux4 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR30` is a cast (kit). -/
theorem kR30Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR30Step12 d M N P) := by
  unfold kR30Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR30` is a cast (kit). -/
theorem kR30Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR30Step13 d M N P) := by
  unfold kR30Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR30Brick13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (sinkBottomPast d.ev (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual d.dual A) ≫ ((braid d.dual d.dual) ⊗ₘ 𝟙 A)) ≫ (assoc d.dual d.dual A))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR30` is a cast (kit). -/
theorem kR30Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR30Step14 d M N P) := by
  unfold kR30Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR31` is a cast (kit). -/
theorem kR31Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR31Step2 d M N P) := by
  unfold kR31Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR31Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR31Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR31` is a cast (kit). -/
theorem kR31Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR31Step3 d M N P) := by
  unfold kR31Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR31Brick3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR31Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR31` is a cast (kit). -/
theorem kR31Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR31Step4 d M N P) := by
  unfold kR31Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR31Brick4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR31Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR31` is a cast (kit). -/
theorem kR31Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR31Step5 d M N P) := by
  unfold kR31Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR31Brick5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR31Aux4 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR31` is a cast (kit). -/
theorem kR31Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR31Step12 d M N P) := by
  unfold kR31Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR31` is a cast (kit). -/
theorem kR31Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR31Step13 d M N P) := by
  unfold kR31Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR31` is a cast (kit). -/
theorem kR31Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR31Step14 d M N P) := by
  unfold kR31Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR32` is a cast (kit). -/
theorem kR32Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR32Step1 d M N P) := by
  unfold kR32Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR32Brick1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR32Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR32` is a cast (kit). -/
theorem kR32Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR32Step2 d M N P) := by
  unfold kR32Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR32Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR32Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR32` is a cast (kit). -/
theorem kR32Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR32Step3 d M N P) := by
  unfold kR32Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR32Brick3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR32Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR32` is a cast (kit). -/
theorem kR32Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR32Step4 d M N P) := by
  unfold kR32Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR32Brick4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR32Aux4 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR32` is a cast (kit). -/
theorem kR32Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR32Step11 d M N P) := by
  unfold kR32Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR32` is a cast (kit). -/
theorem kR32Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR32Step12 d M N P) := by
  unfold kR32Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR32` is a cast (kit). -/
theorem kR32Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR32Step13 d M N P) := by
  unfold kR32Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR33` is a cast (kit). -/
theorem kR33Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR33Step1 d M N P) := by
  unfold kR33Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR33Brick1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR33Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR33` is a cast (kit). -/
theorem kR33Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR33Step2 d M N P) := by
  unfold kR33Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR33Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR33Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR33` is a cast (kit). -/
theorem kR33Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR33Step3 d M N P) := by
  unfold kR33Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR33Brick3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR33Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR33` is a cast (kit). -/
theorem kR33Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR33Step10 d M N P) := by
  unfold kR33Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR33` is a cast (kit). -/
theorem kR33Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR33Step11 d M N P) := by
  unfold kR33Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR33` is a cast (kit). -/
theorem kR33Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR33Step12 d M N P) := by
  unfold kR33Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR34` is a cast (kit). -/
theorem kR34Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR34Step1 d M N P) := by
  unfold kR34Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR34Brick1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR34Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR34` is a cast (kit). -/
theorem kR34Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR34Step2 d M N P) := by
  unfold kR34Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR34Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR34Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR34` is a cast (kit). -/
theorem kR34Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR34Step9 d M N P) := by
  unfold kR34Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR34` is a cast (kit). -/
theorem kR34Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR34Step10 d M N P) := by
  unfold kR34Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR34` is a cast (kit). -/
theorem kR34Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR34Step11 d M N P) := by
  unfold kR34Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR35` is a cast (kit). -/
theorem kR35Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR35Step1 d M N P) := by
  unfold kR35Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR35Brick1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR35Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR35` is a cast (kit). -/
theorem kR35Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR35Step8 d M N P) := by
  unfold kR35Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR35` is a cast (kit). -/
theorem kR35Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR35Step9 d M N P) := by
  unfold kR35Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR35` is a cast (kit). -/
theorem kR35Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR35Step10 d M N P) := by
  unfold kR35Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR36` is a cast (kit). -/
theorem kR36Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR36Step7 d M N P) := by
  unfold kR36Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR36` is a cast (kit). -/
theorem kR36Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR36Step8 d M N P) := by
  unfold kR36Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kR36` is a cast (kit). -/
theorem kR36Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR36Step9 d M N P) := by
  unfold kR36Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR37` is a cast (kit). -/
theorem kR37Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR37Step6 d M N P) := by
  unfold kR37Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR37` is a cast (kit). -/
theorem kR37Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR37Step7 d M N P) := by
  unfold kR37Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR37` is a cast (kit). -/
theorem kR37Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideBLeaf.kR37Step8 d M N P) := by
  unfold kR37Step8
  kit_closure


end

end RcRSideBLeaf

end TwoDualizableData

end Cattrace
