import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.KC.P56

/-!
# rcR_sideA_leaf: the cast facts of the κ-runs, part 57 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 6 of `kL70` is a cast (kit). -/
theorem kL70Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL70Step6 d M N P) := by
  unfold kL70Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL70` is a cast (kit). -/
theorem kL70Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL70Step7 d M N P) := by
  unfold kL70Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL70` is a cast (kit). -/
theorem kL70Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL70Step8 d M N P) := by
  unfold kL70Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kL70` is a cast (kit). -/
theorem kL70Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL70Step9 d M N P) := by
  unfold kL70Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kL70` is a cast (kit). -/
theorem kL70Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL70Step10 d M N P) := by
  unfold kL70Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kL70` is a cast (kit). -/
theorem kL70Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL70Step11 d M N P) := by
  unfold kL70Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL71` is a cast (kit). -/
theorem kL71Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL71Step5 d M N P) := by
  unfold kL71Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL71` is a cast (kit). -/
theorem kL71Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL71Step6 d M N P) := by
  unfold kL71Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL71` is a cast (kit). -/
theorem kL71Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL71Step7 d M N P) := by
  unfold kL71Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL71` is a cast (kit). -/
theorem kL71Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL71Step8 d M N P) := by
  unfold kL71Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kL71` is a cast (kit). -/
theorem kL71Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL71Step9 d M N P) := by
  unfold kL71Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kL71` is a cast (kit). -/
theorem kL71Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL71Step10 d M N P) := by
  unfold kL71Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL72` is a cast (kit). -/
theorem kL72Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL72Step4 d M N P) := by
  unfold kL72Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL72` is a cast (kit). -/
theorem kL72Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL72Step5 d M N P) := by
  unfold kL72Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL72` is a cast (kit). -/
theorem kL72Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL72Step6 d M N P) := by
  unfold kL72Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL72` is a cast (kit). -/
theorem kL72Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL72Step7 d M N P) := by
  unfold kL72Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL72` is a cast (kit). -/
theorem kL72Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL72Step8 d M N P) := by
  unfold kL72Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kL72` is a cast (kit). -/
theorem kL72Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL72Step9 d M N P) := by
  unfold kL72Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL73` is a cast (kit). -/
theorem kL73Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL73Step4 d M N P) := by
  unfold kL73Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL73Brick4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (blockInterchange M (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assocInv (d.dual ⊗ A) d.dual (d.dual ⊗ A)) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL73` is a cast (kit). -/
theorem kL73Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL73Step5 d M N P) := by
  unfold kL73Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL73Brick5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL73Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL73` is a cast (kit). -/
theorem kL73Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL73Step6 d M N P) := by
  unfold kL73Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL73Brick6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (blockInterchange P ((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assocInv (d.dual ⊗ A) d.dual (d.dual ⊗ A)) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL73` is a cast (kit). -/
theorem kL73Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL73Step7 d M N P) := by
  unfold kL73Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL73` is a cast (kit). -/
theorem kL73Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL73Step8 d M N P) := by
  unfold kL73Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kL73` is a cast (kit). -/
theorem kL73Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL73Step9 d M N P) := by
  unfold kL73Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kL73` is a cast (kit). -/
theorem kL73Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL73Step10 d M N P) := by
  unfold kL73Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kL73` is a cast (kit). -/
theorem kL73Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL73Step11 d M N P) := by
  unfold kL73Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kL73` is a cast (kit). -/
theorem kL73Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL73Step12 d M N P) := by
  unfold kL73Step12
  kit_closure


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
