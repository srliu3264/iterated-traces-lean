import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafB.ES.KC.P5

/-!
# rcL_sideB_leaf: the cast facts of the κ-runs, part 6 (G4 erase+sort emitter, es_fold.py)
`<run>Step<k>_isCast`, `<run>Brick<k>_isCast` for every cast step of every κ-run (kit_closure); the squares use them.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcLSideBLeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

set_option maxHeartbeats 1000000 in
/-- The cast step 2 of `kR3` is a cast (kit). -/
theorem kR3Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR3Step2 d M N P) := by
  unfold kR3Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 3 of `kR3` is a cast (kit). -/
theorem kR3Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR3Step3 d M N P) := by
  unfold kR3Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 5 of `kR3` is a cast (kit). -/
theorem kR3Step5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR3Step5 d M N P) := by
  unfold kR3Step5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR3Aux1 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 6 of `kR3` is a cast (kit). -/
theorem kR3Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR3Step6 d M N P) := by
  unfold kR3Step6
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR3Aux2 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 11 of `kR3` is a cast (kit). -/
theorem kR3Step11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR3Step11 d M N P) := by
  unfold kR3Step11
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 12 of `kR3` is a cast (kit). -/
theorem kR3Step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR3Step12 d M N P) := by
  unfold kR3Step12
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 13 of `kR3` is a cast (kit). -/
theorem kR3Step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR3Step13 d M N P) := by
  unfold kR3Step13
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 15 of `kR3` is a cast (kit). -/
theorem kR3Step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR3Step15 d M N P) := by
  unfold kR3Step15
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 16 of `kR3` is a cast (kit). -/
theorem kR3Step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR3Step16 d M N P) := by
  unfold kR3Step16
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 18 of `kR3` is a cast (kit). -/
theorem kR3Step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR3Step18 d M N P) := by
  unfold kR3Step18
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 19 of `kR3` is a cast (kit). -/
theorem kR3Step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR3Step19 d M N P) := by
  unfold kR3Step19
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 20 of `kR3` is a cast (kit). -/
theorem kR3Step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR3Step20 d M N P) := by
  unfold kR3Step20
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 21 of `kR3` is a cast (kit). -/
theorem kR3Step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR3Step21 d M N P) := by
  unfold kR3Step21
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 23 of `kR3` is a cast (kit). -/
theorem kR3Step23_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR3Step23 d M N P) := by
  unfold kR3Step23
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 24 of `kR3` is a cast (kit). -/
theorem kR3Step24_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR3Step24 d M N P) := by
  unfold kR3Step24
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 25 of `kR3` is a cast (kit). -/
theorem kR3Step25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR3Step25 d M N P) := by
  unfold kR3Step25
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick25_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR3Aux3 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 26 of `kR3` is a cast (kit). -/
theorem kR3Step26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR3Step26 d M N P) := by
  unfold kR3Step26
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick26_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR3Aux4 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 27 of `kR3` is a cast (kit). -/
theorem kR3Step27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR3Step27 d M N P) := by
  unfold kR3Step27
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR3Aux5 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 28 of `kR3` is a cast (kit). -/
theorem kR3Step28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR3Step28 d M N P) := by
  unfold kR3Step28
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick28_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR3Aux6 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 29 of `kR3` is a cast (kit). -/
theorem kR3Step29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR3Step29 d M N P) := by
  unfold kR3Step29
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR3Aux7 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 31 of `kR3` is a cast (kit). -/
theorem kR3Step31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR3Step31 d M N P) := by
  unfold kR3Step31
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick31_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR3Aux8 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 32 of `kR3` is a cast (kit). -/
theorem kR3Step32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR3Step32 d M N P) := by
  unfold kR3Step32
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick32_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR3Aux9 d M N P) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 34 of `kR3` is a cast (kit). -/
theorem kR3Step34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR3Step34 d M N P) := by
  unfold kR3Step34
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick34_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))) ≪≫ (RcLSideBLeaf.kR3Aux10 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))).symm (((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 35 of `kR3` is a cast (kit). -/
theorem kR3Step35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR3Step35 d M N P) := by
  unfold kR3Step35
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso ((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))) ≪≫ (RcLSideBLeaf.kR3Aux11 d M N P).symm ≪≫ whiskerRightIso (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))).symm ((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 36 of `kR3` is a cast (kit). -/
theorem kR3Step36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR3Step36 d M N P) := by
  unfold kR3Step36
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 37 of `kR3` is a cast (kit). -/
theorem kR3Step37_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR3Step37 d M N P) := by
  unfold kR3Step37
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick37_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A)))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))) ≪≫ (RcLSideBLeaf.kR3Aux12 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))).symm (((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 38 of `kR3` is a cast (kit). -/
theorem kR3Step38_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR3Step38 d M N P) := by
  unfold kR3Step38
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick38_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A)))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))) ≪≫ (RcLSideBLeaf.kR3Aux13 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))).symm (((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A))))) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 40 of `kR3` is a cast (kit). -/
theorem kR3Step40_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR3Step40 d M N P) := by
  unfold kR3Step40
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 41 of `kR3` is a cast (kit). -/
theorem kR3Step41_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR3Step41 d M N P) := by
  unfold kR3Step41
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 42 of `kR3` is a cast (kit). -/
theorem kR3Step42_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR3Step42 d M N P) := by
  unfold kR3Step42
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick42_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideBLeaf.kR3Aux14 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 43 of `kR3` is a cast (kit). -/
theorem kR3Step43_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR3Step43 d M N P) := by
  unfold kR3Step43
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick43_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideBLeaf.kR3Aux15 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 44 of `kR3` is a cast (kit). -/
theorem kR3Step44_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR3Step44 d M N P) := by
  unfold kR3Step44
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 45 of `kR3` is a cast (kit). -/
theorem kR3Step45_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR3Step45 d M N P) := by
  unfold kR3Step45
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick45_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideBLeaf.kR3Aux16 d M N P)) := by
  kit_closure

set_option maxHeartbeats 1000000 in
/-- The cast step 46 of `kR3` is a cast (kit). -/
theorem kR3Step46_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (RcLSideBLeaf.kR3Step46 d M N P) := by
  unfold kR3Step46
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Its brick is a cast (kit); `.choose` is the brick's 1-cell equation. -/
theorem kR3Brick46_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso ((RcLSideBLeaf.kR3Aux17 d M N P)) := by
  kit_closure


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
