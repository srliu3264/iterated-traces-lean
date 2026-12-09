import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.KC.P28

/-!
# rcR_sideA_leaf: the cast facts of the κ-runs, part 29 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 5 of `kR6` is a cast (kit). -/
theorem kR6Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR6Step5 d M N P) := by
  unfold kR6Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR6Brick5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.coev (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR6` is a cast (kit). -/
theorem kR6Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR6Step6 d M N P) := by
  unfold kR6Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR6Brick6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.coev (((assocInv d.dual A (A ⊗ d.dual)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR6` is a cast (kit). -/
theorem kR6Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR6Step15 d M N P) := by
  unfold kR6Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR6Brick15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR6` is a cast (kit). -/
theorem kR6Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR6Step16 d M N P) := by
  unfold kR6Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR6Brick16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (A ⊗ d.dual)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR6` is a cast (kit). -/
theorem kR6Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR6Step21 d M N P) := by
  unfold kR6Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kR6` is a cast (kit). -/
theorem kR6Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR6Step24 d M N P) := by
  unfold kR6Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR6Brick24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (blockInterchange N (𝟙 d.dual ⊗ₘ (braid A d.dual))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kR6` is a cast (kit). -/
theorem kR6Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR6Step29 d M N P) := by
  unfold kR6Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR6Brick29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (blockInterchange P (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR7` is a cast (kit). -/
theorem kR7Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR7Step5 d M N P) := by
  unfold kR7Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kR7` is a cast (kit). -/
theorem kR7Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR7Step7 d M N P) := by
  unfold kR7Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR7` is a cast (kit). -/
theorem kR7Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR7Step15 d M N P) := by
  unfold kR7Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR7` is a cast (kit). -/
theorem kR7Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR7Step17 d M N P) := by
  unfold kR7Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR7` is a cast (kit). -/
theorem kR7Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR7Step21 d M N P) := by
  unfold kR7Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kR7` is a cast (kit). -/
theorem kR7Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR7Step25 d M N P) := by
  unfold kR7Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 30 of `kR7` is a cast (kit). -/
theorem kR7Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR7Step30 d M N P) := by
  unfold kR7Step30
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR8` is a cast (kit). -/
theorem kR8Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR8Step5 d M N P) := by
  unfold kR8Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR8` is a cast (kit). -/
theorem kR8Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR8Step8 d M N P) := by
  unfold kR8Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR8` is a cast (kit). -/
theorem kR8Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR8Step15 d M N P) := by
  unfold kR8Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR8` is a cast (kit). -/
theorem kR8Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR8Step18 d M N P) := by
  unfold kR8Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR8` is a cast (kit). -/
theorem kR8Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR8Step21 d M N P) := by
  unfold kR8Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kR8` is a cast (kit). -/
theorem kR8Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR8Step26 d M N P) := by
  unfold kR8Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 31 of `kR8` is a cast (kit). -/
theorem kR8Step31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR8Step31 d M N P) := by
  unfold kR8Step31
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR9` is a cast (kit). -/
theorem kR9Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR9Step5 d M N P) := by
  unfold kR9Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR9` is a cast (kit). -/
theorem kR9Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR9Step8 d M N P) := by
  unfold kR9Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR9` is a cast (kit). -/
theorem kR9Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR9Step15 d M N P) := by
  unfold kR9Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR9` is a cast (kit). -/
theorem kR9Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR9Step18 d M N P) := by
  unfold kR9Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kR9` is a cast (kit). -/
theorem kR9Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR9Step20 d M N P) := by
  unfold kR9Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kR9` is a cast (kit). -/
theorem kR9Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR9Step25 d M N P) := by
  unfold kR9Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 30 of `kR9` is a cast (kit). -/
theorem kR9Step30_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR9Step30 d M N P) := by
  unfold kR9Step30
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR10` is a cast (kit). -/
theorem kR10Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR10Step4 d M N P) := by
  unfold kR10Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR10Brick4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.coev (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual)))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR10` is a cast (kit). -/
theorem kR10Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR10Step8 d M N P) := by
  unfold kR10Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR10` is a cast (kit). -/
theorem kR10Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR10Step14 d M N P) := by
  unfold kR10Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR10Brick14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR10` is a cast (kit). -/
theorem kR10Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR10Step18 d M N P) := by
  unfold kR10Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kR10` is a cast (kit). -/
theorem kR10Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR10Step24 d M N P) := by
  unfold kR10Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kR10` is a cast (kit). -/
theorem kR10Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR10Step29 d M N P) := by
  unfold kR10Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR11` is a cast (kit). -/
theorem kR11Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR11Step4 d M N P) := by
  unfold kR11Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR11` is a cast (kit). -/
theorem kR11Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR11Step8 d M N P) := by
  unfold kR11Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR11` is a cast (kit). -/
theorem kR11Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR11Step14 d M N P) := by
  unfold kR11Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR11` is a cast (kit). -/
theorem kR11Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR11Step18 d M N P) := by
  unfold kR11Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kR11` is a cast (kit). -/
theorem kR11Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR11Step23 d M N P) := by
  unfold kR11Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kR11` is a cast (kit). -/
theorem kR11Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR11Step28 d M N P) := by
  unfold kR11Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR12` is a cast (kit). -/
theorem kR12Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR12Step4 d M N P) := by
  unfold kR12Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR12` is a cast (kit). -/
theorem kR12Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR12Step8 d M N P) := by
  unfold kR12Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR12` is a cast (kit). -/
theorem kR12Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR12Step14 d M N P) := by
  unfold kR12Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR12` is a cast (kit). -/
theorem kR12Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR12Step18 d M N P) := by
  unfold kR12Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kR12` is a cast (kit). -/
theorem kR12Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR12Step22 d M N P) := by
  unfold kR12Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR12` is a cast (kit). -/
theorem kR12Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR12Step27 d M N P) := by
  unfold kR12Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR13` is a cast (kit). -/
theorem kR13Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR13Step4 d M N P) := by
  unfold kR13Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kR13` is a cast (kit). -/
theorem kR13Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR13Step8 d M N P) := by
  unfold kR13Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR13` is a cast (kit). -/
theorem kR13Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR13Step14 d M N P) := by
  unfold kR13Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR13` is a cast (kit). -/
theorem kR13Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR13Step18 d M N P) := by
  unfold kR13Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kR13` is a cast (kit). -/
theorem kR13Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR13Step22 d M N P) := by
  unfold kR13Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR13` is a cast (kit). -/
theorem kR13Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kR13Step27 d M N P) := by
  unfold kR13Step27
  kit_closure


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
