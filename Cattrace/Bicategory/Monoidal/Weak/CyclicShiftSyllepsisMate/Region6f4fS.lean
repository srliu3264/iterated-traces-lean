import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillYangBaxterSecond
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3FBz
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f1a

/-!
# Region 6f₄f-S: BRK-K' (`braid_kill_through_yangBaxter_second_eq`) read in the slot `W ⊗ −`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand RB, 2026-11-18; item (C) `reduce₅_eq_red`). The two sides of BRK-K' at
`(X, Y, Z)` are named `kybSecondLeft`/`kybSecondRight` (`kybSecondLeft_eq_right` is the brick). In the slot `W ⊗ −` the LEFT side reads as
`(W ⊗ (X ⊗ b_{Z,Y})) ◁ tensorLeftIso₆₆ W (breenFramedIsoMirror X Y Z)` followed by the nested kill `whiskerLeftEquivCounit W (whiskerLeftEquivCounit X ν)`
(s3's and s5's cells of `cyclicShiftReduce₅`), the RIGHT side as `tensorLeftIso₆₆ W (breenFramedIsoMirror X Z Y).symm ▷ (W ⊗ (b_{Y,Z} ⊗ X))` followed by
`whiskerLeftEquivCounit W (whiskerRightEquivCounit ν X)` (the cells of `cyclicShiftRedMiddle₅`); both are `kybSecondSlotFuse₇ ≫ (tensorFun B).map₂ (𝟙 ×ₘ side) ≫
kybSecondSlotFuse₅⁻¹` (SU2's FBz kit `map₂_id_prod_*_weak` and the inverses of its unitor/counit lemmas added here), so **`kybSecond_slot_eq`** is the brick
transported. Binder `[SymmetricMonoidalBicategoryWeak B]` (the kit inverses: `[MonoidalBicategoryWeak B]`).
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

section Kit
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] (W : B)

/-- `U_W ⊗ ε` for a counit `ε : s' ≫ s ≅ 𝟙`: the inverse form of `map₂_id_prod_counit_inv_weak`. -/
theorem map₂_id_prod_counit_hom_weak {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (ε : s' ≫ s ≅ 𝟙 Z) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ ε.hom) =
      (tensorLeftComp W s' s).inv ≫ (whiskerLeftEquivCounit W ε).hom ≫ ((tensorFun B).mapId (W, Z)).inv := by
  simp [whiskerLeftEquivCounit]

/-- `U_W ⊗ λ`: the inverse form of `map₂_id_prod_leftUnitor_inv_weak`. -/
theorem map₂_id_prod_leftUnitor_hom_weak {Y Z : B} (f : Y ⟶ Z) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (λ_ f).hom) = (tensorLeftComp W (𝟙 Y) f).inv ≫ ((tensorFun B).mapId (W, Y)).hom ▷ (𝟙 W ⊗ₘ f) ≫ (λ_ (𝟙 W ⊗ₘ f)).hom := by
  have h := map₂_id_prod_leftUnitor_inv_weak W f
  have hb : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (λ_ f).inv) ≫ ((tensorLeftComp W (𝟙 Y) f).inv ≫ ((tensorFun B).mapId (W, Y)).hom ▷ (𝟙 W ⊗ₘ f) ≫ (λ_ (𝟙 W ⊗ₘ f)).hom) = 𝟙 _ := by
    rw [h]; simp
  have hab : (tensorFun B).map₂ ((𝟙 (𝟙 W) ×ₘ (λ_ f).hom : (𝟙 W ×ₘ (𝟙 Y ≫ f)) ⟶ (𝟙 W ×ₘ f))) ≫
      (tensorFun B).map₂ ((𝟙 (𝟙 W) ×ₘ (λ_ f).inv : (𝟙 W ×ₘ f) ⟶ (𝟙 W ×ₘ (𝟙 Y ≫ f)))) = 𝟙 _ := by
    rw [← map₂_id_prod_comp_weak, Iso.hom_inv_id, ← CategoryTheory.prod_id, PrelaxFunctor.map₂_id]
  calc (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (λ_ f).hom)
      = (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (λ_ f).hom) ≫ ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (λ_ f).inv) ≫ ((tensorLeftComp W (𝟙 Y) f).inv ≫ ((tensorFun B).mapId (W, Y)).hom ▷ (𝟙 W ⊗ₘ f) ≫ (λ_ (𝟙 W ⊗ₘ f)).hom)) := by
        rw [hb, Category.comp_id]
    _ = _ := by rw [← Category.assoc, hab, Category.id_comp]

/-- `U_W ⊗ ρ`: the inverse form of `map₂_id_prod_rightUnitor_inv_weak`. -/
theorem map₂_id_prod_rightUnitor_hom_weak {Y Z : B} (f : Y ⟶ Z) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (ρ_ f).hom) = (tensorLeftComp W f (𝟙 Z)).inv ≫ (𝟙 W ⊗ₘ f) ◁ ((tensorFun B).mapId (W, Z)).hom ≫ (ρ_ (𝟙 W ⊗ₘ f)).hom := by
  have h := map₂_id_prod_rightUnitor_inv_weak W f
  have hb : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (ρ_ f).inv) ≫ ((tensorLeftComp W f (𝟙 Z)).inv ≫ (𝟙 W ⊗ₘ f) ◁ ((tensorFun B).mapId (W, Z)).hom ≫ (ρ_ (𝟙 W ⊗ₘ f)).hom) = 𝟙 _ := by
    rw [h]; simp
  have hab : (tensorFun B).map₂ ((𝟙 (𝟙 W) ×ₘ (ρ_ f).hom : (𝟙 W ×ₘ (f ≫ 𝟙 Z)) ⟶ (𝟙 W ×ₘ f))) ≫
      (tensorFun B).map₂ ((𝟙 (𝟙 W) ×ₘ (ρ_ f).inv : (𝟙 W ×ₘ f) ⟶ (𝟙 W ×ₘ (f ≫ 𝟙 Z)))) = 𝟙 _ := by
    rw [← map₂_id_prod_comp_weak, Iso.hom_inv_id, ← CategoryTheory.prod_id, PrelaxFunctor.map₂_id]
  calc (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (ρ_ f).hom)
      = (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (ρ_ f).hom) ≫ ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (ρ_ f).inv) ≫ ((tensorLeftComp W f (𝟙 Z)).inv ≫ (𝟙 W ⊗ₘ f) ◁ ((tensorFun B).mapId (W, Z)).hom ≫ (ρ_ (𝟙 W ⊗ₘ f)).hom)) := by
        rw [hb, Category.comp_id]
    _ = _ := by rw [← Category.assoc, hab, Category.id_comp]

end Kit

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The LEFT side of BRK-K' at `(X, Y, Z)`: `(X ⊗ b_{Z,Y}) ◁ breenFramedIsoMirror X Y Z`, then the kill `whiskerLeftEquivCounit X (syllepsis Z Y)`. -/
def kybSecondLeft (X Y Z : B) : (𝟙 X ⊗ₘ braid Z Y) ≫ assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X) ≅ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (𝟙 X ⊗ₘ braid Z Y) (breenFramedIsoMirror X Y Z) ≪⊗≫
    whiskerRightIso (whiskerLeftEquivCounit X (syllepsis Z Y)) (assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X) ≪⊗≫
    Iso.refl _

/-- The RIGHT side of BRK-K' at `(X, Y, Z)`: `(breenFramedIsoMirror X Z Y).symm ▷ (b_{Y,Z} ⊗ X)`, then the kill `whiskerRightEquivCounit (syllepsis Z Y) X`. -/
def kybSecondRight (X Y Z : B) : (𝟙 X ⊗ₘ braid Z Y) ≫ assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X) ≅ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (breenFramedIsoMirror X Z Y).symm (braid Y Z ⊗ₘ 𝟙 X) ≪⊗≫
    whiskerLeftIso (assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X) (whiskerRightEquivCounit (syllepsis Z Y) X) ≪⊗≫
    Iso.refl _

/-- BRK-K' (`braid_kill_through_yangBaxter_second_eq`) as an equality of the two named sides. -/
theorem kybSecondLeft_eq_right (X Y Z : B) : kybSecondLeft X Y Z = kybSecondRight X Y Z := braid_kill_through_yangBaxter_second_eq X Y Z

/-- The fusion of the seven letters of BRK-K' at `(X, Y, Z)` in the slot `W ⊗ −` into `W ⊗ (the word)`: the first letter, then `tensorLeftComp₆` of the other six. -/
def kybSecondSlotFuse₇ (W X Y Z : B) : (𝟙 W ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ≫ (𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ assoc Y X Z) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 W ⊗ₘ assocInv Y Z X) ≫ (𝟙 W ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ≅ 𝟙 W ⊗ₘ ((𝟙 X ⊗ₘ braid Z Y) ≫ assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X)) :=
  whiskerLeftIso (𝟙 W ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) (tensorLeftComp₆ W (assocInv X Y Z) (braid X Y ⊗ₘ 𝟙 Z) (assoc Y X Z) (𝟙 Y ⊗ₘ braid X Z) (assocInv Y Z X) (braid Y Z ⊗ₘ 𝟙 X)) ≪≫
    tensorLeftComp W (𝟙 X ⊗ₘ braid Z Y) (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X))

/-- The fusion of the five letters of BRK-K''s target word in the slot `W ⊗ −` into `W ⊗ (the word)` (right-nested `tensorLeftComp`s). -/
def kybSecondSlotFuse₅ (W X Y Z : B) : (𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≅ 𝟙 W ⊗ₘ (assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X) :=
  whiskerLeftIso (𝟙 W ⊗ₘ assocInv X Z Y) (whiskerLeftIso (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) (tensorLeftComp₃ W (assoc Z X Y) (𝟙 Z ⊗ₘ braid X Y) (assocInv Z Y X))) ≪≫
    whiskerLeftIso (𝟙 W ⊗ₘ assocInv X Z Y) (tensorLeftComp W (braid X Z ⊗ₘ 𝟙 Y) (assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X)) ≪≫
    tensorLeftComp W (assocInv X Z Y) ((braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X)

/-- The LEFT side of BRK-K' in the slot `W ⊗ −` (s3's `tensorLeftIso₆₆ W (breenFramedIsoMirror X Y Z)` on the last six letters, then s5's nested kill) is
`kybSecondSlotFuse₇ ≫ U_W ⊗ kybSecondLeft ≫ kybSecondSlotFuse₅⁻¹`. -/
theorem kybSecond_slot_left_eq (W X Y Z : B) :
    (𝟙 ((𝟙 W ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ≫ (𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ assoc Y X Z) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 W ⊗ₘ assocInv Y Z X) ≫ (𝟙 W ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X))) ⊗≫
        (𝟙 W ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ◁ (tensorLeftIso₆₆ W (breenFramedIsoMirror X Y Z)).hom ⊗≫
        (whiskerLeftEquivCounit W (whiskerLeftEquivCounit X (syllepsis Z Y))).hom ▷ ((𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 W ⊗ₘ assocInv Z Y X)) ⊗≫
        𝟙 ((𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 W ⊗ₘ assocInv Z Y X)) : (𝟙 W ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ≫ (𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ assoc Y X Z) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 W ⊗ₘ assocInv Y Z X) ≫ (𝟙 W ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ⟶ (𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 W ⊗ₘ assocInv Z Y X)) =
      (kybSecondSlotFuse₇ W X Y Z).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (kybSecondLeft X Y Z).hom) ≫ (kybSecondSlotFuse₅ W X Y Z).inv := by
  simp only [kybSecondLeft, bicategoricalIsoComp,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso,
    
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    
    Category.id_comp, Category.comp_id, id_whiskerRight]
  rw [map₂_id_prod_comp_weak, map₂_id_prod_comp_weak, map₂_id_prod_comp_weak]
  rw [map₂_id_prod_whiskerLeft_weak, map₂_id_prod_associator_inv_weak, map₂_id_prod_whiskerRight_weak,
    map₂_id_prod_counit_hom_weak, map₂_id_prod_leftUnitor_hom_weak]
  simp only [kybSecondSlotFuse₇, kybSecondSlotFuse₅, tensorLeftIso₆₆, tensorLeftComp₆, tensorLeftComp₃, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight,
    Iso.hom_inv_id_assoc,
    hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc]
  calc _ = 𝟙 _ ⊗≫ ((𝟙 W ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ◁ (𝟙 W ⊗ₘ assocInv X Y Z) ◁ (𝟙 W ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ◁ (𝟙 W ⊗ₘ assoc Y X Z) ◁ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ◁ (tensorLeftComp W (assocInv Y Z X) (braid Y Z ⊗ₘ 𝟙 X)).hom ≫
        (𝟙 W ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ◁ (𝟙 W ⊗ₘ assocInv X Y Z) ◁ (𝟙 W ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ◁ (𝟙 W ⊗ₘ assoc Y X Z) ◁ (tensorLeftComp W (𝟙 Y ⊗ₘ braid X Z) (assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X))).hom ≫
        (𝟙 W ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ◁ (𝟙 W ⊗ₘ assocInv X Y Z) ◁ (𝟙 W ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ◁ (tensorLeftComp W (assoc Y X Z) ((𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X))).hom ≫
        (𝟙 W ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ◁ (𝟙 W ⊗ₘ assocInv X Y Z) ◁ (tensorLeftComp W (braid X Y ⊗ₘ 𝟙 Z) (assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X))).hom ≫
        (𝟙 W ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ◁ (tensorLeftComp W (assocInv X Y Z) ((braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X))).hom ≫
        (𝟙 W ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ◁ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (breenFramedIsoMirror X Y Z).hom) ≫
        (𝟙 W ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ◁ (tensorLeftComp W (𝟙 X ⊗ₘ braid Y Z) (assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X)).inv) ⊗≫
        (((𝟙 W ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ≫ (𝟙 W ⊗ₘ (𝟙 X ⊗ₘ braid Y Z))) ◁ ((tensorLeftComp W (assocInv X Z Y) ((braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X)).inv ≫
        (𝟙 W ⊗ₘ assocInv X Z Y) ◁ (tensorLeftComp W (braid X Z ⊗ₘ 𝟙 Y) (assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X)).inv ≫
        (𝟙 W ⊗ₘ assocInv X Z Y) ◁ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ◁ (tensorLeftComp W (assoc Z X Y) ((𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X)).inv ≫
        (𝟙 W ⊗ₘ assocInv X Z Y) ◁ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ◁ (𝟙 W ⊗ₘ assoc Z X Y) ◁ (tensorLeftComp W (𝟙 Z ⊗ₘ braid X Y) (assocInv Z Y X)).inv) ≫ (whiskerLeftEquivCounit W (whiskerLeftEquivCounit X (syllepsis Z Y))).hom ▷ ((𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 W ⊗ₘ assocInv Z Y X))) ⊗≫ 𝟙 _ := by
          bicategory
    _ = 𝟙 _ ⊗≫ ((𝟙 W ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ◁ (𝟙 W ⊗ₘ assocInv X Y Z) ◁ (𝟙 W ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ◁ (𝟙 W ⊗ₘ assoc Y X Z) ◁ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ◁ (tensorLeftComp W (assocInv Y Z X) (braid Y Z ⊗ₘ 𝟙 X)).hom ≫
        (𝟙 W ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ◁ (𝟙 W ⊗ₘ assocInv X Y Z) ◁ (𝟙 W ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ◁ (𝟙 W ⊗ₘ assoc Y X Z) ◁ (tensorLeftComp W (𝟙 Y ⊗ₘ braid X Z) (assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X))).hom ≫
        (𝟙 W ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ◁ (𝟙 W ⊗ₘ assocInv X Y Z) ◁ (𝟙 W ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ◁ (tensorLeftComp W (assoc Y X Z) ((𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X))).hom ≫
        (𝟙 W ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ◁ (𝟙 W ⊗ₘ assocInv X Y Z) ◁ (tensorLeftComp W (braid X Y ⊗ₘ 𝟙 Z) (assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X))).hom ≫
        (𝟙 W ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ◁ (tensorLeftComp W (assocInv X Y Z) ((braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X))).hom ≫
        (𝟙 W ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ◁ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (breenFramedIsoMirror X Y Z).hom) ≫
        (𝟙 W ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ◁ (tensorLeftComp W (𝟙 X ⊗ₘ braid Y Z) (assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X)).inv) ⊗≫
        ((whiskerLeftEquivCounit W (whiskerLeftEquivCounit X (syllepsis Z Y))).hom ▷ (𝟙 W ⊗ₘ (assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X)) ≫ 𝟙 _ ◁ ((tensorLeftComp W (assocInv X Z Y) ((braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X)).inv ≫
        (𝟙 W ⊗ₘ assocInv X Z Y) ◁ (tensorLeftComp W (braid X Z ⊗ₘ 𝟙 Y) (assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X)).inv ≫
        (𝟙 W ⊗ₘ assocInv X Z Y) ◁ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ◁ (tensorLeftComp W (assoc Z X Y) ((𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X)).inv ≫
        (𝟙 W ⊗ₘ assocInv X Z Y) ◁ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ◁ (𝟙 W ⊗ₘ assoc Z X Y) ◁ (tensorLeftComp W (𝟙 Z ⊗ₘ braid X Y) (assocInv Z Y X)).inv)) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
    _ = _ := by
          bicategory

/-- The RIGHT side of BRK-K' in the slot `W ⊗ −` (`tensorLeftIso₆₆ W (breenFramedIsoMirror X Z Y).symm` on the first six letters, then the kill
`whiskerLeftEquivCounit W (whiskerRightEquivCounit ν X)`) is `kybSecondSlotFuse₇ ≫ U_W ⊗ kybSecondRight ≫ kybSecondSlotFuse₅⁻¹`. -/
theorem kybSecond_slot_right_eq (W X Y Z : B) :
    (𝟙 ((𝟙 W ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ≫ (𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ assoc Y X Z) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 W ⊗ₘ assocInv Y Z X) ≫ (𝟙 W ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X))) ⊗≫
        (tensorLeftIso₆₆ W (breenFramedIsoMirror X Z Y).symm).hom ▷ (𝟙 W ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ⊗≫
        ((𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 W ⊗ₘ assocInv Z Y X)) ◁ (whiskerLeftEquivCounit W (whiskerRightEquivCounit (syllepsis Z Y) X)).hom ⊗≫
        𝟙 ((𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 W ⊗ₘ assocInv Z Y X)) : (𝟙 W ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ≫ (𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ assoc Y X Z) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 W ⊗ₘ assocInv Y Z X) ≫ (𝟙 W ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ⟶ (𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 W ⊗ₘ assocInv Z Y X)) =
      (kybSecondSlotFuse₇ W X Y Z).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (kybSecondRight X Y Z).hom) ≫ (kybSecondSlotFuse₅ W X Y Z).inv := by
  simp only [kybSecondRight, bicategoricalIsoComp,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.right_iso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    
    Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp, id_whiskerRight]
  simp only [map₂_id_prod_comp_weak W, map₂_id_prod_whiskerLeft_weak W, map₂_id_prod_whiskerRight_weak W,
    map₂_id_prod_associator_inv_weak W, map₂_id_prod_associator_hom_weak W, map₂_id_prod_counit_hom_weak W,
    map₂_id_prod_rightUnitor_hom_weak W]
  simp only [kybSecondSlotFuse₇, kybSecondSlotFuse₅, tensorLeftIso₆₆, tensorLeftComp₆, tensorLeftComp₃, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, Category.assoc]
  simp only [Category.assoc, ← whiskerLeft_comp, ← whiskerLeft_comp_assoc, ← comp_whiskerRight_assoc,
    Iso.hom_inv_id, Iso.hom_inv_id_assoc, whiskerLeft_id,
    Category.id_comp, Category.comp_id]
  symm
  calc _ = 𝟙 ((𝟙 W ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ≫ (𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ assoc Y X Z) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 W ⊗ₘ assocInv Y Z X) ≫ (𝟙 W ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X))) ⊗≫ (tensorLeftComp₆ W (𝟙 X ⊗ₘ braid Z Y) (assocInv X Y Z) (braid X Y ⊗ₘ 𝟙 Z) (assoc Y X Z) (𝟙 Y ⊗ₘ braid X Z) (assocInv Y Z X)).hom ▷ (𝟙 W ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ≫
        (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (breenFramedIsoMirror X Z Y).inv) ▷ (𝟙 W ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ≫
        (tensorLeftComp₆ W (assocInv X Z Y) (braid X Z ⊗ₘ 𝟙 Y) (assoc Z X Y) (𝟙 Z ⊗ₘ braid X Y) (assocInv Z Y X) (braid Z Y ⊗ₘ 𝟙 X)).inv ▷ (𝟙 W ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ⊗≫
        ((𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 W ⊗ₘ assocInv Z Y X)) ◁ (tensorLeftComp W (braid Z Y ⊗ₘ 𝟙 X) (braid Y Z ⊗ₘ 𝟙 X)).hom ⊗≫
        ((kybSecondSlotFuse₅ W X Y Z).hom ▷ (𝟙 W ⊗ₘ ((braid Z Y ⊗ₘ 𝟙 X) ≫ (braid Y Z ⊗ₘ 𝟙 X))) ≫ (𝟙 W ⊗ₘ (assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X)) ◁ ((tensorLeftComp W (braid Z Y ⊗ₘ 𝟙 X) (braid Y Z ⊗ₘ 𝟙 X)).inv ≫ (whiskerLeftEquivCounit W (whiskerRightEquivCounit (syllepsis Z Y) X)).hom ≫ ((tensorFun B).mapId (W, (Z ⊗ Y) ⊗ X)).inv)) ⊗≫
        (kybSecondSlotFuse₅ W X Y Z).inv ▷ (𝟙 W ⊗ₘ 𝟙 ((Z ⊗ Y) ⊗ X)) ⊗≫ ((𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 W ⊗ₘ assocInv Z Y X)) ◁ ((tensorFun B).mapId (W, (Z ⊗ Y) ⊗ X)).hom ⊗≫ ((𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid X Y))) ◁ (ρ_ (𝟙 W ⊗ₘ assocInv Z Y X)).hom ⊗≫ 𝟙 ((𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 W ⊗ₘ assocInv Z Y X)) := by
          simp only [tensorLeftComp₆, tensorLeftComp₃, kybSecondSlotFuse₅, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Category.assoc]
          bicategory
    _ = 𝟙 ((𝟙 W ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ≫ (𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ assoc Y X Z) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 W ⊗ₘ assocInv Y Z X) ≫ (𝟙 W ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X))) ⊗≫ (tensorLeftComp₆ W (𝟙 X ⊗ₘ braid Z Y) (assocInv X Y Z) (braid X Y ⊗ₘ 𝟙 Z) (assoc Y X Z) (𝟙 Y ⊗ₘ braid X Z) (assocInv Y Z X)).hom ▷ (𝟙 W ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ≫
        (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (breenFramedIsoMirror X Z Y).inv) ▷ (𝟙 W ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ≫
        (tensorLeftComp₆ W (assocInv X Z Y) (braid X Z ⊗ₘ 𝟙 Y) (assoc Z X Y) (𝟙 Z ⊗ₘ braid X Y) (assocInv Z Y X) (braid Z Y ⊗ₘ 𝟙 X)).inv ▷ (𝟙 W ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ⊗≫
        ((𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 W ⊗ₘ assocInv Z Y X)) ◁ (tensorLeftComp W (braid Z Y ⊗ₘ 𝟙 X) (braid Y Z ⊗ₘ 𝟙 X)).hom ⊗≫
        (((𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 W ⊗ₘ assocInv Z Y X)) ◁ ((tensorLeftComp W (braid Z Y ⊗ₘ 𝟙 X) (braid Y Z ⊗ₘ 𝟙 X)).inv ≫ (whiskerLeftEquivCounit W (whiskerRightEquivCounit (syllepsis Z Y) X)).hom ≫ ((tensorFun B).mapId (W, (Z ⊗ Y) ⊗ X)).inv) ≫ (kybSecondSlotFuse₅ W X Y Z).hom ▷ (tensorFun B).map (𝟙 (W, (Z ⊗ Y) ⊗ X))) ⊗≫
        (kybSecondSlotFuse₅ W X Y Z).inv ▷ (𝟙 W ⊗ₘ 𝟙 ((Z ⊗ Y) ⊗ X)) ⊗≫ ((𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 W ⊗ₘ assocInv Z Y X)) ◁ ((tensorFun B).mapId (W, (Z ⊗ Y) ⊗ X)).hom ⊗≫ ((𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid X Y))) ◁ (ρ_ (𝟙 W ⊗ₘ assocInv Z Y X)).hom ⊗≫ 𝟙 ((𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 W ⊗ₘ assocInv Z Y X)) := by
          rw [← whisker_exchange]
    _ = 𝟙 ((𝟙 W ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ≫ (𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ assoc Y X Z) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 W ⊗ₘ assocInv Y Z X) ≫ (𝟙 W ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X))) ⊗≫ (tensorLeftComp₆ W (𝟙 X ⊗ₘ braid Z Y) (assocInv X Y Z) (braid X Y ⊗ₘ 𝟙 Z) (assoc Y X Z) (𝟙 Y ⊗ₘ braid X Z) (assocInv Y Z X)).hom ▷ (𝟙 W ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ≫
        (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (breenFramedIsoMirror X Z Y).inv) ▷ (𝟙 W ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ≫
        (tensorLeftComp₆ W (assocInv X Z Y) (braid X Z ⊗ₘ 𝟙 Y) (assoc Z X Y) (𝟙 Z ⊗ₘ braid X Y) (assocInv Z Y X) (braid Z Y ⊗ₘ 𝟙 X)).inv ▷ (𝟙 W ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ⊗≫
        ((𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 W ⊗ₘ assocInv Z Y X)) ◁ (tensorLeftComp W (braid Z Y ⊗ₘ 𝟙 X) (braid Y Z ⊗ₘ 𝟙 X)).hom ⊗≫
        (((𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 W ⊗ₘ assocInv Z Y X)) ◁ ((tensorLeftComp W (braid Z Y ⊗ₘ 𝟙 X) (braid Y Z ⊗ₘ 𝟙 X)).inv ≫ (whiskerLeftEquivCounit W (whiskerRightEquivCounit (syllepsis Z Y) X)).hom ≫ ((tensorFun B).mapId (W, (Z ⊗ Y) ⊗ X)).inv) ≫ (kybSecondSlotFuse₅ W X Y Z).hom ▷ (𝟙 W ⊗ₘ 𝟙 ((Z ⊗ Y) ⊗ X))) ⊗≫
        (kybSecondSlotFuse₅ W X Y Z).inv ▷ (𝟙 W ⊗ₘ 𝟙 ((Z ⊗ Y) ⊗ X)) ⊗≫ ((𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 W ⊗ₘ assocInv Z Y X)) ◁ ((tensorFun B).mapId (W, (Z ⊗ Y) ⊗ X)).hom ⊗≫ ((𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid X Y))) ◁ (ρ_ (𝟙 W ⊗ₘ assocInv Z Y X)).hom ⊗≫ 𝟙 ((𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 W ⊗ₘ assocInv Z Y X)) := by
          rfl
    _ = 𝟙 ((𝟙 W ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ≫ (𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ assoc Y X Z) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 W ⊗ₘ assocInv Y Z X) ≫ (𝟙 W ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X))) ⊗≫ (tensorLeftComp₆ W (𝟙 X ⊗ₘ braid Z Y) (assocInv X Y Z) (braid X Y ⊗ₘ 𝟙 Z) (assoc Y X Z) (𝟙 Y ⊗ₘ braid X Z) (assocInv Y Z X)).hom ▷ (𝟙 W ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ≫
        (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (breenFramedIsoMirror X Z Y).inv) ▷ (𝟙 W ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ≫
        (tensorLeftComp₆ W (assocInv X Z Y) (braid X Z ⊗ₘ 𝟙 Y) (assoc Z X Y) (𝟙 Z ⊗ₘ braid X Y) (assocInv Z Y X) (braid Z Y ⊗ₘ 𝟙 X)).inv ▷ (𝟙 W ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ⊗≫
        ((𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 W ⊗ₘ assocInv Z Y X)) ◁ (tensorLeftComp W (braid Z Y ⊗ₘ 𝟙 X) (braid Y Z ⊗ₘ 𝟙 X)).hom ⊗≫
        ((𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 W ⊗ₘ assocInv Z Y X)) ◁ ((tensorLeftComp W (braid Z Y ⊗ₘ 𝟙 X) (braid Y Z ⊗ₘ 𝟙 X)).inv ≫ (whiskerLeftEquivCounit W (whiskerRightEquivCounit (syllepsis Z Y) X)).hom ≫ ((tensorFun B).mapId (W, (Z ⊗ Y) ⊗ X)).inv) ⊗≫ ((kybSecondSlotFuse₅ W X Y Z).hom ≫ (kybSecondSlotFuse₅ W X Y Z).inv) ▷ (𝟙 W ⊗ₘ 𝟙 ((Z ⊗ Y) ⊗ X)) ⊗≫ ((𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 W ⊗ₘ assocInv Z Y X)) ◁ ((tensorFun B).mapId (W, (Z ⊗ Y) ⊗ X)).hom ⊗≫ ((𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid X Y))) ◁ (ρ_ (𝟙 W ⊗ₘ assocInv Z Y X)).hom ⊗≫ 𝟙 ((𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 W ⊗ₘ assocInv Z Y X)) := by
          bicategory
    _ = 𝟙 ((𝟙 W ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ≫ (𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ assoc Y X Z) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 W ⊗ₘ assocInv Y Z X) ≫ (𝟙 W ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X))) ⊗≫ (tensorLeftComp₆ W (𝟙 X ⊗ₘ braid Z Y) (assocInv X Y Z) (braid X Y ⊗ₘ 𝟙 Z) (assoc Y X Z) (𝟙 Y ⊗ₘ braid X Z) (assocInv Y Z X)).hom ▷ (𝟙 W ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ≫
        (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (breenFramedIsoMirror X Z Y).inv) ▷ (𝟙 W ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ≫
        (tensorLeftComp₆ W (assocInv X Z Y) (braid X Z ⊗ₘ 𝟙 Y) (assoc Z X Y) (𝟙 Z ⊗ₘ braid X Y) (assocInv Z Y X) (braid Z Y ⊗ₘ 𝟙 X)).inv ▷ (𝟙 W ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ⊗≫
        ((𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 W ⊗ₘ assocInv Z Y X)) ◁ (tensorLeftComp W (braid Z Y ⊗ₘ 𝟙 X) (braid Y Z ⊗ₘ 𝟙 X)).hom ⊗≫
        ((𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 W ⊗ₘ assocInv Z Y X)) ◁ ((tensorLeftComp W (braid Z Y ⊗ₘ 𝟙 X) (braid Y Z ⊗ₘ 𝟙 X)).inv ≫ (whiskerLeftEquivCounit W (whiskerRightEquivCounit (syllepsis Z Y) X)).hom ≫ ((tensorFun B).mapId (W, (Z ⊗ Y) ⊗ X)).inv) ⊗≫ 𝟙 _ ⊗≫ ((𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 W ⊗ₘ assocInv Z Y X)) ◁ ((tensorFun B).mapId (W, (Z ⊗ Y) ⊗ X)).hom ⊗≫ ((𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid X Y))) ◁ (ρ_ (𝟙 W ⊗ₘ assocInv Z Y X)).hom ⊗≫ 𝟙 ((𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 W ⊗ₘ assocInv Z Y X)) := by
          rw [Iso.hom_inv_id, id_whiskerRight]
    _ = 𝟙 ((𝟙 W ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ≫ (𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ assoc Y X Z) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 W ⊗ₘ assocInv Y Z X) ≫ (𝟙 W ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X))) ⊗≫ (tensorLeftComp₆ W (𝟙 X ⊗ₘ braid Z Y) (assocInv X Y Z) (braid X Y ⊗ₘ 𝟙 Z) (assoc Y X Z) (𝟙 Y ⊗ₘ braid X Z) (assocInv Y Z X)).hom ▷ (𝟙 W ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ≫
        (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (breenFramedIsoMirror X Z Y).inv) ▷ (𝟙 W ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ≫
        (tensorLeftComp₆ W (assocInv X Z Y) (braid X Z ⊗ₘ 𝟙 Y) (assoc Z X Y) (𝟙 Z ⊗ₘ braid X Y) (assocInv Z Y X) (braid Z Y ⊗ₘ 𝟙 X)).inv ▷ (𝟙 W ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ⊗≫
        ((𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 W ⊗ₘ assocInv Z Y X)) ◁ ((tensorLeftComp W (braid Z Y ⊗ₘ 𝟙 X) (braid Y Z ⊗ₘ 𝟙 X)).hom ≫ (tensorLeftComp W (braid Z Y ⊗ₘ 𝟙 X) (braid Y Z ⊗ₘ 𝟙 X)).inv ≫ (whiskerLeftEquivCounit W (whiskerRightEquivCounit (syllepsis Z Y) X)).hom ≫ ((tensorFun B).mapId (W, (Z ⊗ Y) ⊗ X)).inv ≫ ((tensorFun B).mapId (W, (Z ⊗ Y) ⊗ X)).hom) ⊗≫ ((𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid X Y))) ◁ (ρ_ (𝟙 W ⊗ₘ assocInv Z Y X)).hom ⊗≫ 𝟙 ((𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 W ⊗ₘ assocInv Z Y X)) := by
          bicategory
    _ = 𝟙 ((𝟙 W ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ≫ (𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ assoc Y X Z) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 W ⊗ₘ assocInv Y Z X) ≫ (𝟙 W ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X))) ⊗≫ (tensorLeftComp₆ W (𝟙 X ⊗ₘ braid Z Y) (assocInv X Y Z) (braid X Y ⊗ₘ 𝟙 Z) (assoc Y X Z) (𝟙 Y ⊗ₘ braid X Z) (assocInv Y Z X)).hom ▷ (𝟙 W ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ≫
        (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (breenFramedIsoMirror X Z Y).inv) ▷ (𝟙 W ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ≫
        (tensorLeftComp₆ W (assocInv X Z Y) (braid X Z ⊗ₘ 𝟙 Y) (assoc Z X Y) (𝟙 Z ⊗ₘ braid X Y) (assocInv Z Y X) (braid Z Y ⊗ₘ 𝟙 X)).inv ▷ (𝟙 W ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ⊗≫
        ((𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 W ⊗ₘ assocInv Z Y X)) ◁ (whiskerLeftEquivCounit W (whiskerRightEquivCounit (syllepsis Z Y) X)).hom ⊗≫ ((𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid X Y))) ◁ (ρ_ (𝟙 W ⊗ₘ assocInv Z Y X)).hom ⊗≫ 𝟙 ((𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 W ⊗ₘ assocInv Z Y X)) := by
          simp only [Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
    _ = _ := by
          simp only [tensorLeftComp₆, tensorLeftComp₃, Iso.trans_hom, Iso.trans_inv,
            whiskerLeftIso_hom, whiskerLeftIso_inv, Category.assoc]
          bicategory

/-- **BRK-K' in the slot `W ⊗ −`.** `[(W ⊗ (X ⊗ b_{Z,Y})) ◁ tensorLeftIso₆₆ W (breenFramedIsoMirror X Y Z) ; whiskerLeftEquivCounit W (whiskerLeftEquivCounit X ν) ▷ …]`
(the Yang–Baxter move on letters 2–7 then the nested kill of letters 1–2) equals
`[tensorLeftIso₆₆ W (breenFramedIsoMirror X Z Y).symm ▷ (W ⊗ (b_{Y,Z} ⊗ X)) ; … ◁ whiskerLeftEquivCounit W (whiskerRightEquivCounit ν X)]`
(the inverse Yang–Baxter move on letters 1–6 then the kill of letters 6–7), as 2-cells from the seven slotted letters to the five. -/
theorem kybSecond_slot_eq (W X Y Z : B) :
    (𝟙 ((𝟙 W ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ≫ (𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ assoc Y X Z) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 W ⊗ₘ assocInv Y Z X) ≫ (𝟙 W ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X))) ⊗≫
        (𝟙 W ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ◁ (tensorLeftIso₆₆ W (breenFramedIsoMirror X Y Z)).hom ⊗≫
        (whiskerLeftEquivCounit W (whiskerLeftEquivCounit X (syllepsis Z Y))).hom ▷ ((𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 W ⊗ₘ assocInv Z Y X)) ⊗≫
        𝟙 ((𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 W ⊗ₘ assocInv Z Y X)) : (𝟙 W ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ≫ (𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ assoc Y X Z) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 W ⊗ₘ assocInv Y Z X) ≫ (𝟙 W ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ⟶ (𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 W ⊗ₘ assocInv Z Y X)) =
      𝟙 ((𝟙 W ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ≫ (𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ assoc Y X Z) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 W ⊗ₘ assocInv Y Z X) ≫ (𝟙 W ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X))) ⊗≫
        (tensorLeftIso₆₆ W (breenFramedIsoMirror X Z Y).symm).hom ▷ (𝟙 W ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ⊗≫
        ((𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 W ⊗ₘ assocInv Z Y X)) ◁ (whiskerLeftEquivCounit W (whiskerRightEquivCounit (syllepsis Z Y) X)).hom ⊗≫
        𝟙 ((𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 W ⊗ₘ assocInv Z Y X)) := by
  rw [kybSecond_slot_left_eq, kybSecond_slot_right_eq, kybSecondLeft_eq_right]

end BraidedMonoidalBicategory
end Cattrace
