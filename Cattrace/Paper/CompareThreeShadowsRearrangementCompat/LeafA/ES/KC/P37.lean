import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA.ES.KC.P36

/-!
# rcL_sideA_leaf: the cast facts of the κ-runs, part 37 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 1 of `kL116` is a cast (kit). -/
theorem kL116Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL116Step1 d M N P) := by
  unfold kL116Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL116Brick1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.coev (𝟙 A ⊗ₘ (((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assoc (A ⊗ d.dual) d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL116` is a cast (kit). -/
theorem kL116Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL116Step2 d M N P) := by
  unfold kL116Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL116` is a cast (kit). -/
theorem kL116Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL116Step3 d M N P) := by
  unfold kL116Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL116` is a cast (kit). -/
theorem kL116Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL116Step4 d M N P) := by
  unfold kL116Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL116` is a cast (kit). -/
theorem kL116Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL116Step5 d M N P) := by
  unfold kL116Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kL117` is a cast (kit). -/
theorem kL117Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL117Step1 d M N P) := by
  unfold kL117Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL117Brick1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.coev (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ d.dual))) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ ((assoc (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL117` is a cast (kit). -/
theorem kL117Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL117Step2 d M N P) := by
  unfold kL117Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL117` is a cast (kit). -/
theorem kL117Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL117Step3 d M N P) := by
  unfold kL117Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL117` is a cast (kit). -/
theorem kL117Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL117Step4 d M N P) := by
  unfold kL117Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL117` is a cast (kit). -/
theorem kL117Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL117Step5 d M N P) := by
  unfold kL117Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL117` is a cast (kit). -/
theorem kL117Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL117Step6 d M N P) := by
  unfold kL117Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kL118` is a cast (kit). -/
theorem kL118Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL118Step1 d M N P) := by
  unfold kL118Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL118Brick1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.coev (((𝟙 A ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (assocInv A (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (((braid A (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ ((assoc (A ⊗ d.dual) A (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (assoc A d.dual (A ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL118` is a cast (kit). -/
theorem kL118Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL118Step2 d M N P) := by
  unfold kL118Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL118` is a cast (kit). -/
theorem kL118Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL118Step3 d M N P) := by
  unfold kL118Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL118` is a cast (kit). -/
theorem kL118Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL118Step4 d M N P) := by
  unfold kL118Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL118` is a cast (kit). -/
theorem kL118Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL118Step5 d M N P) := by
  unfold kL118Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL118` is a cast (kit). -/
theorem kL118Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL118Step6 d M N P) := by
  unfold kL118Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL118` is a cast (kit). -/
theorem kL118Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL118Step7 d M N P) := by
  unfold kL118Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kL119` is a cast (kit). -/
theorem kL119Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL119Step1 d M N P) := by
  unfold kL119Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL119Brick1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.coev (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((𝟙 A ⊗ₘ (assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual)))) ≫ (assocInv A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid A (A ⊗ d.dual)) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assoc (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL119` is a cast (kit). -/
theorem kL119Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL119Step2 d M N P) := by
  unfold kL119Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL119` is a cast (kit). -/
theorem kL119Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL119Step3 d M N P) := by
  unfold kL119Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL119` is a cast (kit). -/
theorem kL119Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL119Step4 d M N P) := by
  unfold kL119Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL119` is a cast (kit). -/
theorem kL119Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL119Step5 d M N P) := by
  unfold kL119Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL119` is a cast (kit). -/
theorem kL119Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL119Step6 d M N P) := by
  unfold kL119Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL119` is a cast (kit). -/
theorem kL119Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL119Step7 d M N P) := by
  unfold kL119Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL119` is a cast (kit). -/
theorem kL119Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL119Step8 d M N P) := by
  unfold kL119Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kL120` is a cast (kit). -/
theorem kL120Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL120Step1 d M N P) := by
  unfold kL120Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL120Brick1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.coev (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((braid A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL120` is a cast (kit). -/
theorem kL120Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL120Step2 d M N P) := by
  unfold kL120Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL120` is a cast (kit). -/
theorem kL120Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL120Step3 d M N P) := by
  unfold kL120Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL120` is a cast (kit). -/
theorem kL120Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL120Step4 d M N P) := by
  unfold kL120Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL120` is a cast (kit). -/
theorem kL120Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL120Step5 d M N P) := by
  unfold kL120Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL120` is a cast (kit). -/
theorem kL120Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL120Step6 d M N P) := by
  unfold kL120Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL120` is a cast (kit). -/
theorem kL120Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL120Step7 d M N P) := by
  unfold kL120Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL120` is a cast (kit). -/
theorem kL120Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL120Step8 d M N P) := by
  unfold kL120Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kL120` is a cast (kit). -/
theorem kL120Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL120Step9 d M N P) := by
  unfold kL120Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kL121` is a cast (kit). -/
theorem kL121Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL121Step1 d M N P) := by
  unfold kL121Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL121Brick1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.coev (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ ((braid A (d.dual ⊗ A)) ≫ (assoc d.dual A A)))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL121` is a cast (kit). -/
theorem kL121Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL121Step2 d M N P) := by
  unfold kL121Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL121` is a cast (kit). -/
theorem kL121Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL121Step3 d M N P) := by
  unfold kL121Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL121` is a cast (kit). -/
theorem kL121Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL121Step4 d M N P) := by
  unfold kL121Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL121` is a cast (kit). -/
theorem kL121Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL121Step5 d M N P) := by
  unfold kL121Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL121` is a cast (kit). -/
theorem kL121Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL121Step6 d M N P) := by
  unfold kL121Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL121` is a cast (kit). -/
theorem kL121Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL121Step7 d M N P) := by
  unfold kL121Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL121` is a cast (kit). -/
theorem kL121Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL121Step8 d M N P) := by
  unfold kL121Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kL121` is a cast (kit). -/
theorem kL121Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL121Step9 d M N P) := by
  unfold kL121Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kL121` is a cast (kit). -/
theorem kL121Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kL121Step10 d M N P) := by
  unfold kL121Step10
  kit_closure


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
