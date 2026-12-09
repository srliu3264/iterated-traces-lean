import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA.ES.KC.P82

/-!
# rcL_sideA_leaf: the cast facts of the κ-runs, part 83 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 1 of `kR121` is a cast (kit). -/
theorem kR121Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR121Step1 d M N P) := by
  unfold kR121Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR121` is a cast (kit). -/
theorem kR121Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR121Step3 d M N P) := by
  unfold kR121Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR122` is a cast (kit). -/
theorem kR122Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR122Step2 d M N P) := by
  unfold kR122Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR123` is a cast (kit). -/
theorem kR123Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR123Step2 d M N P) := by
  unfold kR123Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR124` is a cast (kit). -/
theorem kR124Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR124Step2 d M N P) := by
  unfold kR124Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR125` is a cast (kit). -/
theorem kR125Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR125Step2 d M N P) := by
  unfold kR125Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR128` is a cast (kit). -/
theorem kR128Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR128Step2 d M N P) := by
  unfold kR128Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR128Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ d.dual))) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ ((assoc (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR129` is a cast (kit). -/
theorem kR129Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR129Step1 d M N P) := by
  unfold kR129Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR129Brick1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.coev ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ d.dual))) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ ((assoc (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR129` is a cast (kit). -/
theorem kR129Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR129Step3 d M N P) := by
  unfold kR129Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR130` is a cast (kit). -/
theorem kR130Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR130Step2 d M N P) := by
  unfold kR130Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR131` is a cast (kit). -/
theorem kR131Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR131Step2 d M N P) := by
  unfold kR131Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR132` is a cast (kit). -/
theorem kR132Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR132Step2 d M N P) := by
  unfold kR132Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR135` is a cast (kit). -/
theorem kR135Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR135Step2 d M N P) := by
  unfold kR135Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR135Brick2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((𝟙 A ⊗ₘ (assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual)))) ≫ (assocInv A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid A (A ⊗ d.dual)) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assoc (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR135` is a cast (kit). -/
theorem kR135Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR135Step3 d M N P) := by
  unfold kR135Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR135Brick3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((braid A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR135` is a cast (kit). -/
theorem kR135Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR135Step4 d M N P) := by
  unfold kR135Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR135Brick4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ ((braid A (d.dual ⊗ A)) ≫ (assoc d.dual A A)))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR135` is a cast (kit). -/
theorem kR135Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR135Step5 d M N P) := by
  unfold kR135Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR135Brick5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ ((braid d.dual (d.dual ⊗ A)) ⊗ₘ 𝟙 A)) ≫ ((assoc (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A (d.dual ⊗ A))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR135` is a cast (kit). -/
theorem kR135Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR135Step6 d M N P) := by
  unfold kR135Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR135Brick6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ A))) ≫ (assocInv d.dual (d.dual ⊗ A) (d.dual ⊗ A))) ≫ ((braid d.dual (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (d.dual ⊗ A) d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A))))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR136` is a cast (kit). -/
theorem kR136Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR136Step1 d M N P) := by
  unfold kR136Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR136` is a cast (kit). -/
theorem kR136Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR136Step3 d M N P) := by
  unfold kR136Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR136` is a cast (kit). -/
theorem kR136Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR136Step4 d M N P) := by
  unfold kR136Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR136` is a cast (kit). -/
theorem kR136Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR136Step5 d M N P) := by
  unfold kR136Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR136` is a cast (kit). -/
theorem kR136Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR136Step6 d M N P) := by
  unfold kR136Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR136` is a cast (kit). -/
theorem kR136Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR136Step7 d M N P) := by
  unfold kR136Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR137` is a cast (kit). -/
theorem kR137Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR137Step2 d M N P) := by
  unfold kR137Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR137` is a cast (kit). -/
theorem kR137Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR137Step3 d M N P) := by
  unfold kR137Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR137` is a cast (kit). -/
theorem kR137Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR137Step4 d M N P) := by
  unfold kR137Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR137` is a cast (kit). -/
theorem kR137Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR137Step5 d M N P) := by
  unfold kR137Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR137` is a cast (kit). -/
theorem kR137Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR137Step6 d M N P) := by
  unfold kR137Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR138` is a cast (kit). -/
theorem kR138Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR138Step1 d M N P) := by
  unfold kR138Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR138` is a cast (kit). -/
theorem kR138Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR138Step3 d M N P) := by
  unfold kR138Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR138` is a cast (kit). -/
theorem kR138Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR138Step4 d M N P) := by
  unfold kR138Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR138` is a cast (kit). -/
theorem kR138Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR138Step5 d M N P) := by
  unfold kR138Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR138` is a cast (kit). -/
theorem kR138Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR138Step6 d M N P) := by
  unfold kR138Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR138` is a cast (kit). -/
theorem kR138Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR138Step7 d M N P) := by
  unfold kR138Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR139` is a cast (kit). -/
theorem kR139Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR139Step2 d M N P) := by
  unfold kR139Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR139` is a cast (kit). -/
theorem kR139Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR139Step3 d M N P) := by
  unfold kR139Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR139` is a cast (kit). -/
theorem kR139Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR139Step4 d M N P) := by
  unfold kR139Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR139` is a cast (kit). -/
theorem kR139Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR139Step5 d M N P) := by
  unfold kR139Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR139` is a cast (kit). -/
theorem kR139Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR139Step6 d M N P) := by
  unfold kR139Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kR140` is a cast (kit). -/
theorem kR140Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR140Step1 d M N P) := by
  unfold kR140Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR140` is a cast (kit). -/
theorem kR140Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR140Step3 d M N P) := by
  unfold kR140Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR140` is a cast (kit). -/
theorem kR140Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR140Step4 d M N P) := by
  unfold kR140Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR140` is a cast (kit). -/
theorem kR140Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR140Step5 d M N P) := by
  unfold kR140Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR140` is a cast (kit). -/
theorem kR140Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR140Step6 d M N P) := by
  unfold kR140Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR140` is a cast (kit). -/
theorem kR140Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR140Step7 d M N P) := by
  unfold kR140Step7
  kit_closure


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
