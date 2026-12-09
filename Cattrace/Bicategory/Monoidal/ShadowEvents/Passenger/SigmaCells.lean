import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotCompFirst
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftBraidNaturality
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesLiftCubes
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesBridges
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.ComponentModification
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic

/-!
# The cells of the swap `σ` against a passenger: the generic facts (no datum)

Six theorems, proved, no `sorry` (proved by SHEAF G4 hand PS, 2026-12-02). The swap `σ` of the raw lower rearrangement of the
shadow is made of pseudonaturality cells of the braiding (at the pair of boxes and at the pair of sinks) and of
`Θ = cyclicShiftBraid`. With a passenger `z` on the necklace (leaving one sink, crossing the cyclic shift in one strand, joining one
box), each of them is a real cell:

* `braidNat_inv_comp_first`, `braidNat_inv_comp_second`: the cell of `b` (inverted) at a pair of boxes one of which is a composite
  `g ⊙ h ≅ k` — the pasting of the cells at `g` and at `h`, the merges `compTensorLeftId`, `compTensorRightId` exchanged. From the landed
  `braidNat_compTensorRightId_hom` / `braidNat_compTensorLeftId_hom` and `braidNat_natural`, inverted: the shape of the hypothesis
  of `Passenger.passCore_move`.
* `braidNat_inv_tensorIdCompRight`, `braidNat_inv_tensorIdCompLeft`: the same at a pair of sinks one of which is a composite — the
  landed `braidNat_tensorIdCompRight_hom` / `braidNat_tensorIdCompLeft_hom`, inverted.
* `cyclicShiftBraid_passNat_second`, `cyclicShiftBraid_passNat_first`: `Θ` is natural for a passenger in one strand — the landed
  one-slot corollaries `cyclicShiftBraid_naturality_slotSecond` / `_slotFirst` of the modification axiom of `Θ`, read with the inverse
  squares (`IsModif.inv_eq`): the shape of the hypothesis `hN` of `Passenger.passCross_cell`, the crossings pasted by `squarePaste`.

**The class.** The four statements on `b` are typed over and bind `BraidedMonoidalBicategoryStructWeak`; the two on `Θ`,
`SyllepticMonoidalBicategoryStructWeak`. The only syllepsis is `Θ`'s own (the same component on both sides of each statement).

**Source.** No document states it; it is the agents' (the passenger calculus of G4's direct route for the weak big square).
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

section Braid

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B] {X X' Y Y' Y'' : B}

/-- **`b⁻¹` at a pair of boxes, the composite `g ⊙ h ≅ k` in the FIRST slot**: the pasting of `b⁻¹_{(g, f)}` and `b⁻¹_{(h, U)}`, the merge
`compTensorLeftId f g h` (then `τ`) undone in front and `compTensorRightId f g h` (then `τ`) made behind. -/
theorem braidNat_inv_comp_first (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') {k : Y ⟶ Y''} (τ : g ≫ h ≅ k) :
    (braidNat k f).inv =
      braid Y X ◁ (compTensorLeftId f g h ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl f) τ)).inv ≫ (α_ _ _ _).inv ≫
        (braidNat g f).inv ▷ (𝟙 X' ⊗ₘ h) ≫ (α_ _ _ _).hom ≫ (g ⊗ₘ f) ◁ (braidNat h (𝟙 X')).inv ≫ (α_ _ _ _).inv ≫
        (compTensorRightId f g h ≪≫ (tensorFun B).map₂Iso (Iso.prod τ (Iso.refl f))).hom ▷ braid Y'' X' := by
  have c := braidNat_compTensorRightId_hom f g h
  have n := braidNat_natural τ.hom (𝟙 f)
  have E : braidNat k f =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod τ (Iso.refl f))).symm (braid Y'' X') ≪≫
        (whiskerRightIso (compTensorRightId f g h).symm (braid Y'' X') ≪≫
          squarePaste (braidNat g f) (braidNat h (𝟙 X')) ≪≫ whiskerLeftIso (braid Y X) (compTensorLeftId f g h)) ≪≫
        whiskerLeftIso (braid Y X) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) τ)) := by
    ext
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
      PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv]
    rw [← c, ← n, ← Category.assoc, ← comp_whiskerRight, ← PrelaxFunctor.map₂_comp, prod_comp, Iso.inv_hom_id,
      Category.comp_id, ← prod_id, PrelaxFunctor.map₂_id, id_whiskerRight, Category.id_comp]
  rw [E]
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv, squarePaste,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]

/-- **`b⁻¹` at a pair of boxes, the composite `g ⊙ h ≅ k` in the SECOND slot**: the mirror of `braidNat_inv_comp_first`. -/
theorem braidNat_inv_comp_second (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') {k : Y ⟶ Y''} (τ : g ≫ h ≅ k) :
    (braidNat f k).inv =
      braid X Y ◁ (compTensorRightId f g h ≪≫ (tensorFun B).map₂Iso (Iso.prod τ (Iso.refl f))).inv ≫ (α_ _ _ _).inv ≫
        (braidNat f g).inv ▷ (h ⊗ₘ 𝟙 X') ≫ (α_ _ _ _).hom ≫ (f ⊗ₘ g) ◁ (braidNat (𝟙 X') h).inv ≫ (α_ _ _ _).inv ≫
        (compTensorLeftId f g h ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl f) τ)).hom ▷ braid X' Y'' := by
  have c := braidNat_compTensorLeftId_hom f g h
  have n := braidNat_natural (𝟙 f) τ.hom
  have E : braidNat f k =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) τ)).symm (braid X' Y'') ≪≫
        (whiskerRightIso (compTensorLeftId f g h).symm (braid X' Y'') ≪≫
          squarePaste (braidNat f g) (braidNat (𝟙 X') h) ≪≫ whiskerLeftIso (braid X Y) (compTensorRightId f g h)) ≪≫
        whiskerLeftIso (braid X Y) ((tensorFun B).map₂Iso (Iso.prod τ (Iso.refl f))) := by
    ext
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
      PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv]
    rw [← c, ← n, ← Category.assoc, ← comp_whiskerRight, ← PrelaxFunctor.map₂_comp, prod_comp, Iso.inv_hom_id,
      Category.comp_id, ← prod_id, PrelaxFunctor.map₂_id, id_whiskerRight, Category.id_comp]
  rw [E]
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv, squarePaste,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]

/-- **`b⁻¹` at a pair of sinks, the composite `g ⊙ h` in the FIRST slot**: the pasting of `b⁻¹_{(g, U)}` and `b⁻¹_{(h, f)}`, the tensorator
`tensorIdCompLeft f g h` undone in front and `tensorIdCompRight f g h` made behind. -/
theorem braidNat_inv_tensorIdCompRight (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    (braidNat (g ≫ h) f).inv =
      braid Y X ◁ (tensorIdCompLeft f g h).inv ≫ (α_ _ _ _).inv ≫ (braidNat g (𝟙 X)).inv ▷ (f ⊗ₘ h) ≫ (α_ _ _ _).hom ≫
        (g ⊗ₘ 𝟙 X) ◁ (braidNat h f).inv ≫ (α_ _ _ _).inv ≫ (tensorIdCompRight f g h).hom ▷ braid Y'' X' := by
  have c := braidNat_tensorIdCompRight_hom f g h
  have E : braidNat (g ≫ h) f =
      whiskerRightIso (tensorIdCompRight f g h).symm (braid Y'' X') ≪≫
        squarePaste (braidNat g (𝟙 X)) (braidNat h f) ≪≫ whiskerLeftIso (braid Y X) (tensorIdCompLeft f g h) := by
    ext
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
    exact c
  rw [E]
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv, squarePaste, Category.assoc]

/-- **`b⁻¹` at a pair of sinks, the composite `g ⊙ h` in the SECOND slot**: the mirror of `braidNat_inv_tensorIdCompRight`. -/
theorem braidNat_inv_tensorIdCompLeft (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    (braidNat f (g ≫ h)).inv =
      braid X Y ◁ (tensorIdCompRight f g h).inv ≫ (α_ _ _ _).inv ≫ (braidNat (𝟙 X) g).inv ▷ (h ⊗ₘ f) ≫ (α_ _ _ _).hom ≫
        (𝟙 X ⊗ₘ g) ◁ (braidNat f h).inv ≫ (α_ _ _ _).inv ≫ (tensorIdCompLeft f g h).hom ▷ braid X' Y'' := by
  have c := braidNat_tensorIdCompLeft_hom f g h
  have E : braidNat f (g ≫ h) =
      whiskerRightIso (tensorIdCompLeft f g h).symm (braid X' Y'') ≪≫
        squarePaste (braidNat (𝟙 X) g) (braidNat f h) ≪≫ whiskerLeftIso (braid X Y) (tensorIdCompRight f g h) := by
    ext
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
    exact c
  rw [E]
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv, squarePaste, Category.assoc]

end Braid

section Theta

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B] (X X' Y Y' : B)

/-- **`Θ` is natural for a passenger in the strand of the second block**: the passenger crosses `b ⊙ P_{X,Y}` (by `b`'s cell and the
strand shift, inverted, pasted), then `Θ`, is `Θ`, then the passenger crosses `P_{Y,X} ⊙ b`. -/
theorem cyclicShiftBraid_passNat_second (f : Y ⟶ Y) :
    (squarePaste (braidNat (f ⊗ₘ 𝟙 X') (𝟙 (X ⊗ Y'))).symm (ShadowDatum.strandShiftSecond X X' Y Y' Y f).symm).hom ≫
        ((f ⊗ₘ 𝟙 X') ⊗ₘ 𝟙 (X ⊗ Y')) ◁ (cyclicShiftBraid X X' Y Y').hom =
      (cyclicShiftBraid X X' Y Y').hom ▷ (𝟙 (X' ⊗ X) ⊗ₘ (𝟙 Y' ⊗ₘ f)) ≫
        (squarePaste (ShadowDatum.strandShiftFirst Y Y' X X' Y f).symm (braidNat (𝟙 Y' ⊗ₘ f) (𝟙 (X' ⊗ X))).symm).hom := by
  have h : IsModif (compNat (braidNat (f ⊗ₘ 𝟙 X') (𝟙 (X ⊗ Y'))) (ShadowDatum.strandShiftSecond X X' Y Y' Y f))
      (compNat (ShadowDatum.strandShiftFirst Y Y' X X' Y f) (braidNat (𝟙 Y' ⊗ₘ f) (𝟙 (X' ⊗ X))))
      (cyclicShiftBraid X X' Y Y').hom (cyclicShiftBraid X X' Y Y').hom :=
    cyclicShiftBraid_naturality_slotSecond X X' Y Y' Y f
  have e := Cattrace.MonoidalBicategory.IsModif.inv_eq h
  simp only [compNat_inv', Category.assoc] at e
  simp only [squarePaste_hom, Iso.symm_hom, Category.assoc]
  exact e.symm

/-- **`Θ` is natural for a passenger in the strand of the first block**: the mirror of `cyclicShiftBraid_passNat_second`. -/
theorem cyclicShiftBraid_passNat_first (f : X ⟶ X) :
    (squarePaste (braidNat (𝟙 (Y ⊗ X')) (f ⊗ₘ 𝟙 Y')).symm (ShadowDatum.strandShiftFirst X X' Y Y' X f).symm).hom ≫
        (𝟙 (Y ⊗ X') ⊗ₘ (f ⊗ₘ 𝟙 Y')) ◁ (cyclicShiftBraid X X' Y Y').hom =
      (cyclicShiftBraid X X' Y Y').hom ▷ ((𝟙 X' ⊗ₘ f) ⊗ₘ 𝟙 (Y' ⊗ Y)) ≫
        (squarePaste (ShadowDatum.strandShiftSecond Y Y' X X' X f).symm (braidNat (𝟙 (Y' ⊗ Y)) (𝟙 X' ⊗ₘ f)).symm).hom := by
  have h : IsModif (compNat (braidNat (𝟙 (Y ⊗ X')) (f ⊗ₘ 𝟙 Y')) (ShadowDatum.strandShiftFirst X X' Y Y' X f))
      (compNat (ShadowDatum.strandShiftSecond Y Y' X X' X f) (braidNat (𝟙 (Y' ⊗ Y)) (𝟙 X' ⊗ₘ f)))
      (cyclicShiftBraid X X' Y Y').hom (cyclicShiftBraid X X' Y Y').hom :=
    cyclicShiftBraid_naturality_slotFirst X X' Y Y' X f
  have e := Cattrace.MonoidalBicategory.IsModif.inv_eq h
  simp only [compNat_inv', Category.assoc] at e
  simp only [squarePaste_hom, Iso.symm_hom, Category.assoc]
  exact e.symm

end Theta

end Cattrace.BraidedMonoidalBicategory
