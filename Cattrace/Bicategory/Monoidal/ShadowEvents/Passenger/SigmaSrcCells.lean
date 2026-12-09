import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotComp
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided

/-!
# The cells of the swap `σ` against a SOURCE passenger: the generic facts (no datum)

Four theorems, proved, no `sorry` (proved by SHEAF G4 hand PS, 2026-12-02); typed over and bound to
`BraidedMonoidalBicategoryStructWeak`. Companion of `Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.SigmaCells` for a passenger
that comes from a source:

* `braidNat_inv_compTensorLeftId`, `braidNat_inv_compTensorRightId`: `b⁻¹` at the pair of SOURCES, one of them a composite `g ⊙ h`:
  the pasting of `b⁻¹` at the sources and at the passenger letter, the tensorators `compTensorRightId` / `compTensorLeftId` of the
  source factor exchanged — the landed `braidNat_compTensorLeftId_hom` / `braidNat_compTensorRightId_hom`, inverted;
* `braidNat_inv_tensorIdComp_second`, `braidNat_inv_tensorIdComp_first`: `b⁻¹` at the pair of BOXES, one of them a composite
  `g ⊙ h ≅ k` with the passenger letter `g` FIRST: the pasting of `b⁻¹` at the passenger letter and at the boxes, the merges
  `tensorIdCompRight` / `tensorIdCompLeft` (then `τ`) exchanged — the landed `braidNat_tensorIdCompLeft_hom` /
  `braidNat_tensorIdCompRight_hom` and `braidNat_natural`, inverted: the shape of the hypothesis of `Passenger.passHead_absorb`.

**Source.** No document states it; it is the agents' (the passenger calculus of G4's direct route for the weak big square).
No syllepsis, no datum.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B] {X X' Y Y' Y'' : B}

/-- **`b⁻¹` at a pair of sources, the composite `g ⊙ h` in the SECOND slot.** -/
theorem braidNat_inv_compTensorLeftId (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    (braidNat f (g ≫ h)).inv =
      braid X Y ◁ (compTensorRightId f g h).inv ≫ (α_ _ _ _).inv ≫ (braidNat f g).inv ▷ (h ⊗ₘ 𝟙 X') ≫ (α_ _ _ _).hom ≫
        (f ⊗ₘ g) ◁ (braidNat (𝟙 X') h).inv ≫ (α_ _ _ _).inv ≫ (compTensorLeftId f g h).hom ▷ braid X' Y'' := by
  have c := braidNat_compTensorLeftId_hom f g h
  have E : braidNat f (g ≫ h) =
      whiskerRightIso (compTensorLeftId f g h).symm (braid X' Y'') ≪≫
        squarePaste (braidNat f g) (braidNat (𝟙 X') h) ≪≫ whiskerLeftIso (braid X Y) (compTensorRightId f g h) := by
    ext
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
    exact c
  rw [E]
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv, squarePaste, Category.assoc]

/-- **`b⁻¹` at a pair of sources, the composite `g ⊙ h` in the FIRST slot.** -/
theorem braidNat_inv_compTensorRightId (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    (braidNat (g ≫ h) f).inv =
      braid Y X ◁ (compTensorLeftId f g h).inv ≫ (α_ _ _ _).inv ≫ (braidNat g f).inv ▷ (𝟙 X' ⊗ₘ h) ≫ (α_ _ _ _).hom ≫
        (g ⊗ₘ f) ◁ (braidNat h (𝟙 X')).inv ≫ (α_ _ _ _).inv ≫ (compTensorRightId f g h).hom ▷ braid Y'' X' := by
  have c := braidNat_compTensorRightId_hom f g h
  have E : braidNat (g ≫ h) f =
      whiskerRightIso (compTensorRightId f g h).symm (braid Y'' X') ≪≫
        squarePaste (braidNat g f) (braidNat h (𝟙 X')) ≪≫ whiskerLeftIso (braid Y X) (compTensorLeftId f g h) := by
    ext
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
    exact c
  rw [E]
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv, squarePaste, Category.assoc]

/-- **`b⁻¹` at a pair of boxes, the composite `g ⊙ h ≅ k` in the SECOND slot, the passenger letter `g` first.** -/
theorem braidNat_inv_tensorIdComp_second (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') {k : Y ⟶ Y''} (τ : g ≫ h ≅ k) :
    (braidNat f k).inv =
      braid X Y ◁ (tensorIdCompRight f g h ≪≫ (tensorFun B).map₂Iso (Iso.prod τ (Iso.refl f))).inv ≫ (α_ _ _ _).inv ≫
        (braidNat (𝟙 X) g).inv ▷ (h ⊗ₘ f) ≫ (α_ _ _ _).hom ≫ (𝟙 X ⊗ₘ g) ◁ (braidNat f h).inv ≫ (α_ _ _ _).inv ≫
        (tensorIdCompLeft f g h ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl f) τ)).hom ▷ braid X' Y'' := by
  have c := braidNat_tensorIdCompLeft_hom f g h
  have n := braidNat_natural (𝟙 f) τ.hom
  have E : braidNat f k =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) τ)).symm (braid X' Y'') ≪≫
        (whiskerRightIso (tensorIdCompLeft f g h).symm (braid X' Y'') ≪≫
          squarePaste (braidNat (𝟙 X) g) (braidNat f h) ≪≫ whiskerLeftIso (braid X Y) (tensorIdCompRight f g h)) ≪≫
        whiskerLeftIso (braid X Y) ((tensorFun B).map₂Iso (Iso.prod τ (Iso.refl f))) := by
    ext
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
      PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv]
    rw [← c, ← n, ← Category.assoc, ← comp_whiskerRight, ← PrelaxFunctor.map₂_comp, prod_comp, Iso.inv_hom_id,
      Category.comp_id, ← prod_id, PrelaxFunctor.map₂_id, id_whiskerRight, Category.id_comp]
  rw [E]
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv, squarePaste,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]

/-- **`b⁻¹` at a pair of boxes, the composite `g ⊙ h ≅ k` in the FIRST slot, the passenger letter `g` first.** -/
theorem braidNat_inv_tensorIdComp_first (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') {k : Y ⟶ Y''} (τ : g ≫ h ≅ k) :
    (braidNat k f).inv =
      braid Y X ◁ (tensorIdCompLeft f g h ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl f) τ)).inv ≫ (α_ _ _ _).inv ≫
        (braidNat g (𝟙 X)).inv ▷ (f ⊗ₘ h) ≫ (α_ _ _ _).hom ≫ (g ⊗ₘ 𝟙 X) ◁ (braidNat h f).inv ≫ (α_ _ _ _).inv ≫
        (tensorIdCompRight f g h ≪≫ (tensorFun B).map₂Iso (Iso.prod τ (Iso.refl f))).hom ▷ braid Y'' X' := by
  have c := braidNat_tensorIdCompRight_hom f g h
  have n := braidNat_natural τ.hom (𝟙 f)
  have E : braidNat k f =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod τ (Iso.refl f))).symm (braid Y'' X') ≪≫
        (whiskerRightIso (tensorIdCompRight f g h).symm (braid Y'' X') ≪≫
          squarePaste (braidNat g (𝟙 X)) (braidNat h f) ≪≫ whiskerLeftIso (braid Y X) (tensorIdCompLeft f g h)) ≪≫
        whiskerLeftIso (braid Y X) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) τ)) := by
    ext
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
      PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv]
    rw [← c, ← n, ← Category.assoc, ← comp_whiskerRight, ← PrelaxFunctor.map₂_comp, prod_comp, Iso.inv_hom_id,
      Category.comp_id, ← prod_id, PrelaxFunctor.map₂_id, id_whiskerRight, Category.id_comp]
  rw [E]
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv, squarePaste,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]

end Cattrace.BraidedMonoidalBicategory
