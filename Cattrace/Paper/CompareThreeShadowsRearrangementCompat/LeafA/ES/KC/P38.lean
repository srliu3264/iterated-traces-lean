import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA.ES.KC.P37

/-!
# rcL_sideA_leaf: the cast facts of the κ-runs, part 38 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 1 of `kL122` is a cast (kit). -/
theorem kL122Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL122Step1 d M N P) := by
  unfold kL122Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL122Brick1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.coev (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ ((braid d.dual (d.dual ⊗ A)) ⊗ₘ 𝟙 A)) ≫ ((assoc (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A (d.dual ⊗ A))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL122` is a cast (kit). -/
theorem kL122Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL122Step2 d M N P) := by
  unfold kL122Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL122` is a cast (kit). -/
theorem kL122Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL122Step3 d M N P) := by
  unfold kL122Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL122` is a cast (kit). -/
theorem kL122Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL122Step4 d M N P) := by
  unfold kL122Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL122` is a cast (kit). -/
theorem kL122Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL122Step5 d M N P) := by
  unfold kL122Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL122` is a cast (kit). -/
theorem kL122Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL122Step6 d M N P) := by
  unfold kL122Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL122` is a cast (kit). -/
theorem kL122Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL122Step7 d M N P) := by
  unfold kL122Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL122` is a cast (kit). -/
theorem kL122Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL122Step8 d M N P) := by
  unfold kL122Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kL122` is a cast (kit). -/
theorem kL122Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL122Step9 d M N P) := by
  unfold kL122Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kL122` is a cast (kit). -/
theorem kL122Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL122Step10 d M N P) := by
  unfold kL122Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kL122` is a cast (kit). -/
theorem kL122Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL122Step11 d M N P) := by
  unfold kL122Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kL123` is a cast (kit). -/
theorem kL123Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL123Step1 d M N P) := by
  unfold kL123Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL123Brick1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.coev (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ A))) ≫ (assocInv d.dual (d.dual ⊗ A) (d.dual ⊗ A))) ≫ ((braid d.dual (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (d.dual ⊗ A) d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL123` is a cast (kit). -/
theorem kL123Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL123Step2 d M N P) := by
  unfold kL123Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL123` is a cast (kit). -/
theorem kL123Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL123Step3 d M N P) := by
  unfold kL123Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL123` is a cast (kit). -/
theorem kL123Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL123Step4 d M N P) := by
  unfold kL123Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL123` is a cast (kit). -/
theorem kL123Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL123Step5 d M N P) := by
  unfold kL123Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL123` is a cast (kit). -/
theorem kL123Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL123Step6 d M N P) := by
  unfold kL123Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL123` is a cast (kit). -/
theorem kL123Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL123Step7 d M N P) := by
  unfold kL123Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL123` is a cast (kit). -/
theorem kL123Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL123Step8 d M N P) := by
  unfold kL123Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kL123` is a cast (kit). -/
theorem kL123Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL123Step9 d M N P) := by
  unfold kL123Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kL123` is a cast (kit). -/
theorem kL123Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL123Step10 d M N P) := by
  unfold kL123Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kL123` is a cast (kit). -/
theorem kL123Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL123Step11 d M N P) := by
  unfold kL123Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kL123` is a cast (kit). -/
theorem kL123Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL123Step12 d M N P) := by
  unfold kL123Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL124` is a cast (kit). -/
theorem kL124Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL124Step2 d M N P) := by
  unfold kL124Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL124` is a cast (kit). -/
theorem kL124Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL124Step3 d M N P) := by
  unfold kL124Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL124` is a cast (kit). -/
theorem kL124Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL124Step4 d M N P) := by
  unfold kL124Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL124` is a cast (kit). -/
theorem kL124Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL124Step5 d M N P) := by
  unfold kL124Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL124` is a cast (kit). -/
theorem kL124Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL124Step6 d M N P) := by
  unfold kL124Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL124` is a cast (kit). -/
theorem kL124Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL124Step7 d M N P) := by
  unfold kL124Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL124` is a cast (kit). -/
theorem kL124Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL124Step8 d M N P) := by
  unfold kL124Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kL124` is a cast (kit). -/
theorem kL124Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL124Step9 d M N P) := by
  unfold kL124Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kL124` is a cast (kit). -/
theorem kL124Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL124Step10 d M N P) := by
  unfold kL124Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kL124` is a cast (kit). -/
theorem kL124Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL124Step11 d M N P) := by
  unfold kL124Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kL124` is a cast (kit). -/
theorem kL124Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL124Step12 d M N P) := by
  unfold kL124Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kL124` is a cast (kit). -/
theorem kL124Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL124Step13 d M N P) := by
  unfold kL124Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL125` is a cast (kit). -/
theorem kL125Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL125Step3 d M N P) := by
  unfold kL125Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL125` is a cast (kit). -/
theorem kL125Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL125Step4 d M N P) := by
  unfold kL125Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL125` is a cast (kit). -/
theorem kL125Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL125Step5 d M N P) := by
  unfold kL125Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL125` is a cast (kit). -/
theorem kL125Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL125Step6 d M N P) := by
  unfold kL125Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL125` is a cast (kit). -/
theorem kL125Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL125Step7 d M N P) := by
  unfold kL125Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL125` is a cast (kit). -/
theorem kL125Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL125Step8 d M N P) := by
  unfold kL125Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kL125` is a cast (kit). -/
theorem kL125Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL125Step9 d M N P) := by
  unfold kL125Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kL125` is a cast (kit). -/
theorem kL125Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL125Step10 d M N P) := by
  unfold kL125Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kL125` is a cast (kit). -/
theorem kL125Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL125Step11 d M N P) := by
  unfold kL125Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kL125` is a cast (kit). -/
theorem kL125Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL125Step12 d M N P) := by
  unfold kL125Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kL125` is a cast (kit). -/
theorem kL125Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL125Step13 d M N P) := by
  unfold kL125Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kL125` is a cast (kit). -/
theorem kL125Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL125Step14 d M N P) := by
  unfold kL125Step14
  kit_closure


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
