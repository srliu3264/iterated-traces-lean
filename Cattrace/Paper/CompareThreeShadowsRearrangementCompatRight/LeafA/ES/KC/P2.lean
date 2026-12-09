import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.KC.P1

/-!
# rcR_sideA_leaf: the cast facts of the κ-runs, part 2 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 1 of `kL6` is a cast (kit). -/
theorem kL6Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL6Step1 d M N P) := by
  unfold kL6Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL6` is a cast (kit). -/
theorem kL6Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL6Step8 d M N P) := by
  unfold kL6Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kL6` is a cast (kit). -/
theorem kL6Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL6Step11 d M N P) := by
  unfold kL6Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kL6` is a cast (kit). -/
theorem kL6Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL6Step15 d M N P) := by
  unfold kL6Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL6Brick15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (braid A d.dual) (topInsertUnnest d.dual A d.evDual) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality (braid A d.dual)) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (assoc d.dual A (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (A ⊗ d.dual)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.evDual).symm (assoc d.dual A (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) (RcRSideALeaf.kL6Aux1 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest A d.dual d.evDual).symm (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kL6` is a cast (kit). -/
theorem kL6Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL6Step23 d M N P) := by
  unfold kL6Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL7` is a cast (kit). -/
theorem kL7Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL7Step7 d M N P) := by
  unfold kL7Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kL7` is a cast (kit). -/
theorem kL7Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL7Step10 d M N P) := by
  unfold kL7Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kL7` is a cast (kit). -/
theorem kL7Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL7Step14 d M N P) := by
  unfold kL7Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL7Brick14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (braid A d.dual) (topInsertUnnest d.dual A d.evDual) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality (braid A d.dual)) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (assoc d.dual A (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (A ⊗ d.dual)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.evDual).symm (assoc d.dual A (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) (RcRSideALeaf.kL7Aux1 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest A d.dual d.evDual).symm (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kL7` is a cast (kit). -/
theorem kL7Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL7Step22 d M N P) := by
  unfold kL7Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL8` is a cast (kit). -/
theorem kL8Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL8Step6 d M N P) := by
  unfold kL8Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kL8` is a cast (kit). -/
theorem kL8Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL8Step9 d M N P) := by
  unfold kL8Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kL8` is a cast (kit). -/
theorem kL8Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL8Step13 d M N P) := by
  unfold kL8Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL8Brick13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (braid A d.dual) (topInsertUnnest d.dual A d.evDual) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality (braid A d.dual)) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (assoc d.dual A (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (A ⊗ d.dual)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.evDual).symm (assoc d.dual A (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) (RcRSideALeaf.kL8Aux1 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest A d.dual d.evDual).symm (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kL8` is a cast (kit). -/
theorem kL8Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL8Step21 d M N P) := by
  unfold kL8Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL9` is a cast (kit). -/
theorem kL9Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL9Step5 d M N P) := by
  unfold kL9Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL9` is a cast (kit). -/
theorem kL9Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL9Step8 d M N P) := by
  unfold kL9Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kL9` is a cast (kit). -/
theorem kL9Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL9Step12 d M N P) := by
  unfold kL9Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL9Brick12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (braid A d.dual) (topInsertUnnest d.dual A d.evDual) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality (braid A d.dual)) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (assoc d.dual A (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (A ⊗ d.dual)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.evDual).symm (assoc d.dual A (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) (RcRSideALeaf.kL9Aux1 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest A d.dual d.evDual).symm (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kL9` is a cast (kit). -/
theorem kL9Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL9Step20 d M N P) := by
  unfold kL9Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL10` is a cast (kit). -/
theorem kL10Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL10Step4 d M N P) := by
  unfold kL10Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 7 of `kL10` is a cast (kit). -/
theorem kL10Step7_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL10Step7 d M N P) := by
  unfold kL10Step7
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kL10` is a cast (kit). -/
theorem kL10Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL10Step11 d M N P) := by
  unfold kL10Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL10Brick11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (braid A d.dual) (topInsertUnnest d.dual A d.evDual) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality (braid A d.dual)) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (assoc d.dual A (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (A ⊗ d.dual)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.evDual).symm (assoc d.dual A (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) (RcRSideALeaf.kL10Aux1 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest A d.dual d.evDual).symm (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kL10` is a cast (kit). -/
theorem kL10Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL10Step19 d M N P) := by
  unfold kL10Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kL11` is a cast (kit). -/
theorem kL11Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL11Step3 d M N P) := by
  unfold kL11Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kL11` is a cast (kit). -/
theorem kL11Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL11Step6 d M N P) := by
  unfold kL11Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kL11` is a cast (kit). -/
theorem kL11Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL11Step10 d M N P) := by
  unfold kL11Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL11Brick10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (braid A d.dual) (topInsertUnnest d.dual A d.evDual) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality (braid A d.dual)) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (assoc d.dual A (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (A ⊗ d.dual)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.evDual).symm (assoc d.dual A (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) (RcRSideALeaf.kL11Aux1 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest A d.dual d.evDual).symm (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kL11` is a cast (kit). -/
theorem kL11Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL11Step18 d M N P) := by
  unfold kL11Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kL12` is a cast (kit). -/
theorem kL12Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL12Step2 d M N P) := by
  unfold kL12Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kL12` is a cast (kit). -/
theorem kL12Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL12Step5 d M N P) := by
  unfold kL12Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 9 of `kL12` is a cast (kit). -/
theorem kL12Step9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL12Step9 d M N P) := by
  unfold kL12Step9
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL12Brick9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (braid A d.dual) (topInsertUnnest d.dual A d.evDual) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality (braid A d.dual)) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (assoc d.dual A (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (A ⊗ d.dual)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.evDual).symm (assoc d.dual A (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) (RcRSideALeaf.kL12Aux1 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest A d.dual d.evDual).symm (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kL12` is a cast (kit). -/
theorem kL12Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL12Step17 d M N P) := by
  unfold kL12Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 1 of `kL13` is a cast (kit). -/
theorem kL13Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL13Step1 d M N P) := by
  unfold kL13Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kL13` is a cast (kit). -/
theorem kL13Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL13Step4 d M N P) := by
  unfold kL13Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 8 of `kL13` is a cast (kit). -/
theorem kL13Step8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL13Step8 d M N P) := by
  unfold kL13Step8
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kL13Brick8_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (braid A d.dual) (topInsertUnnest d.dual A d.evDual) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality (braid A d.dual)) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (assoc d.dual A (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (A ⊗ d.dual)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.evDual).symm (assoc d.dual A (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) (RcRSideALeaf.kL13Aux1 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest A d.dual d.evDual).symm (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kL13` is a cast (kit). -/
theorem kL13Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcRSideALeaf.kL13Step16 d M N P) := by
  unfold kL13Step16
  kit_closure


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
