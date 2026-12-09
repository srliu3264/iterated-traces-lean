import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA.ES.KC.P56

/-!
# rcL_sideA_leaf: the cast facts of the κ-runs, part 57 (G4 erase+sort emitter, es_fold.py)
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
/-- The cast step 1 of `kR55` is a cast (kit). -/
theorem kR55Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR55Step1 d M N P) := by
  unfold kR55Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR55` is a cast (kit). -/
theorem kR55Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR55Step6 d M N P) := by
  unfold kR55Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR55Brick6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (braid d.dual A) (topInsertUnnest A d.dual d.coev) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality (braid d.dual A)) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (assoc A d.dual (A ⊗ d.dual))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ A)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.coev).symm (assoc A d.dual (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.coev) (RcLSideALeaf.kR55Aux1 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual A d.coev).symm (((assocInv d.dual A (A ⊗ d.dual)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR55` is a cast (kit). -/
theorem kR55Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR55Step12 d M N P) := by
  unfold kR55Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR55Brick12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR55Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR55` is a cast (kit). -/
theorem kR55Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR55Step15 d M N P) := by
  unfold kR55Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR55Brick15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))) ≪≫ (RcLSideALeaf.kR55Aux3 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))).symm (((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kR55` is a cast (kit). -/
theorem kR55Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR55Step19 d M N P) := by
  unfold kR55Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR55Brick19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR55Aux4 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR55` is a cast (kit). -/
theorem kR55Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR55Step21 d M N P) := by
  unfold kR55Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR55Brick21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR55Aux5 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kR55` is a cast (kit). -/
theorem kR55Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR55Step23 d M N P) := by
  unfold kR55Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR55Brick23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR55Aux6 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR56` is a cast (kit). -/
theorem kR56Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR56Step5 d M N P) := by
  unfold kR56Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR56Brick5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (braid d.dual A) (topInsertUnnest A d.dual d.coev) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality (braid d.dual A)) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (assoc A d.dual (A ⊗ d.dual))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ A)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.coev).symm (assoc A d.dual (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.coev) (RcLSideALeaf.kR56Aux1 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual A d.coev).symm (((assocInv d.dual A (A ⊗ d.dual)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR56` is a cast (kit). -/
theorem kR56Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR56Step11 d M N P) := by
  unfold kR56Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR56Brick11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR56Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 14 of `kR56` is a cast (kit). -/
theorem kR56Step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR56Step14 d M N P) := by
  unfold kR56Step14
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR56Brick14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))) ≪≫ (RcLSideALeaf.kR56Aux3 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))).symm (((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR56` is a cast (kit). -/
theorem kR56Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR56Step18 d M N P) := by
  unfold kR56Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR56Brick18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR56Aux4 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kR56` is a cast (kit). -/
theorem kR56Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR56Step20 d M N P) := by
  unfold kR56Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR56Brick20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR56Aux5 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 22 of `kR56` is a cast (kit). -/
theorem kR56Step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR56Step22 d M N P) := by
  unfold kR56Step22
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR56Brick22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR56Aux6 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 4 of `kR57` is a cast (kit). -/
theorem kR57Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR57Step4 d M N P) := by
  unfold kR57Step4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR57Brick4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (braid d.dual A) (topInsertUnnest A d.dual d.coev) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality (braid d.dual A)) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (assoc A d.dual (A ⊗ d.dual))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ A)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.coev).symm (assoc A d.dual (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.coev) (RcLSideALeaf.kR57Aux1 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual A d.coev).symm (((assocInv d.dual A (A ⊗ d.dual)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual)))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 10 of `kR57` is a cast (kit). -/
theorem kR57Step10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR57Step10 d M N P) := by
  unfold kR57Step10
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR57Brick10_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR57Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR57` is a cast (kit). -/
theorem kR57Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR57Step13 d M N P) := by
  unfold kR57Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR57Brick13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))) ≪≫ (RcLSideALeaf.kR57Aux3 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))).symm (((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 17 of `kR57` is a cast (kit). -/
theorem kR57Step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR57Step17 d M N P) := by
  unfold kR57Step17
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR57Brick17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR57Aux4 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kR57` is a cast (kit). -/
theorem kR57Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR57Step19 d M N P) := by
  unfold kR57Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR57Brick19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR57Aux5 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR57` is a cast (kit). -/
theorem kR57Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR57Step21 d M N P) := by
  unfold kR57Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR57Brick21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideALeaf.kR57Aux6 d M N P) := by
  kit_closure


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
