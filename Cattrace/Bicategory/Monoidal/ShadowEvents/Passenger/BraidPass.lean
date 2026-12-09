import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassCross
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerInnerSinkCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotCompFirst
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotComp

/-!
# The passenger through the braid-pass cell: the cube of a letter under the braiding, and the three-letter cell

Two cells and five theorems, proved, no `sorry` (proved by SHEAF G4 hand PK, 2026-12-02); typed over and bound to
`SymmetricMonoidalBicategoryWeak`. A passenger crosses a letter `f` by a 2-cell `Ψ : f ⊙ z ≅ z' ⊙ f` of `B`. Under `− ⊗ U_W` this is
`tensorRightSq Ψ W` (the shape of the landed generic cells `k9Gen`, `k10Gen`, `k11Gen`), under `U_W ⊗ −` it is `tensorLeftSq W Ψ`.

* `braidNat_passCube` (pasted form `braidNat_passCube_paste`): the cube of the letter `f` under the braiding — the pseudonaturality
  cells `b_{(f, U_W)}`, `b_{(z, U_W)}`, `b_{(z', U_W)}` and the two crossings. From the landed `braidNat_tensorRightComp_hom` (the cell
  of `b` at a composite, twice) and `braidNat_natural` (at the 2-cell `Ψ`).
* `braidNat_two_paste`, `braidPassCell_hom_paste`: the three-letter cell `braidPassCell a y r W`
  (`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerInnerSinkCells`; the shape of the cell (k14) of `κ = kappaLower`, whose cells
  are numbered as its tails `kappaTail_j`) is the pasting of the cells of `b` at its three letters (the landed
  `braidNat_tensorRightComp_split` twice, one interchange).
* `braidPass_paste_natural_pass`: the three-letter cell is natural for the passenger: the pasting of the three cubes
  (`Passenger.passCube_paste` of `Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassCross`).

**Source.** No document states it; it is the agents' (the passenger calculus of G4's direct route for the weak big square).
No datum, no triangle 2-cell, no syllepsis.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.Passenger

open Cattrace Cattrace.MonoidalBicategory Cattrace.BraidedMonoidalBicategory Cattrace.ShadowEvents

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The crossing `Ψ : f ⊙ z ≅ z' ⊙ f` under `− ⊗ U_W`, between the tensorators. -/
def tensorRightSq {X Y : B} {f : X ⟶ Y} {z : Y ⟶ Y} {z' : X ⟶ X} (Ψ : f ≫ z ≅ z' ≫ f) (W : B) :
    (f ⊗ₘ 𝟙 W) ≫ (z ⊗ₘ 𝟙 W) ≅ (z' ⊗ₘ 𝟙 W) ≫ (f ⊗ₘ 𝟙 W) :=
  tensorRightComp f z W ≪≫ (tensorFun B).map₂Iso (Iso.prod Ψ (Iso.refl (𝟙 W))) ≪≫ (tensorRightComp z' f W).symm

/-- The crossing `Ψ : f ⊙ z ≅ z' ⊙ f` under `U_W ⊗ −`, between the tensorators. -/
def tensorLeftSq (W : B) {X Y : B} {f : X ⟶ Y} {z : Y ⟶ Y} {z' : X ⟶ X} (Ψ : f ≫ z ≅ z' ≫ f) :
    (𝟙 W ⊗ₘ f) ≫ (𝟙 W ⊗ₘ z) ≅ (𝟙 W ⊗ₘ z') ≫ (𝟙 W ⊗ₘ f) :=
  tensorLeftComp W f z ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) Ψ) ≪≫ (tensorLeftComp W z' f).symm

/-- The cube of a letter under the braiding, in its pasted form: the crossing under `− ⊗ U_W`, then the cell of `b` at `z' ⊙ f` (pasted), is
the cell of `b` at `f ⊙ z` (pasted), then the crossing under `U_W ⊗ −`. `braidNat_tensorRightComp_hom` twice and `braidNat_natural`. -/
theorem braidNat_passCube_paste {X Y : B} {f : X ⟶ Y} {z : Y ⟶ Y} {z' : X ⟶ X} (Ψ : f ≫ z ≅ z' ≫ f) (W : B) :
    (tensorRightSq Ψ W).hom ▷ braid Y W ≫ (squarePaste (braidNat z' (𝟙 W)) (braidNat f (𝟙 W))).hom =
      (squarePaste (braidNat f (𝟙 W)) (braidNat z (𝟙 W))).hom ≫ braid X W ◁ (tensorLeftSq W Ψ).hom := by
  have T1 := braidNat_tensorRightComp_hom (X := W) f z
  have T2 := braidNat_tensorRightComp_hom (X := W) z' f
  have Nat := braidNat_natural Ψ.hom (𝟙 (𝟙 W))
  have key : (tensorFun B).map₂ (Ψ.hom ×ₘ 𝟙 (𝟙 W)) ▷ braid Y W ≫ (tensorRightComp z' f W).inv ▷ braid Y W ≫
      (squarePaste (braidNat z' (𝟙 W)) (braidNat f (𝟙 W))).hom =
      (braidNat (f ≫ z) (𝟙 W)).hom ≫ braid X W ◁ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ Ψ.hom) ≫
        braid X W ◁ (tensorLeftComp W z' f).inv := by
    rw [← reassoc_of% Nat, T2]
    simp only [Category.assoc, whiskerLeft_hom_inv, Category.comp_id]
  simp only [tensorRightSq, tensorLeftSq, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [key, T1]
  simp only [Category.assoc, hom_inv_whiskerRight_assoc]

/-- **The cube of a letter under the braiding.** -/
theorem braidNat_passCube {X Y : B} {f : X ⟶ Y} {z : Y ⟶ Y} {z' : X ⟶ X} (Ψ : f ≫ z ≅ z' ≫ f) (W : B) :
    (f ⊗ₘ 𝟙 W) ◁ (braidNat z (𝟙 W)).inv ≫ (α_ _ _ _).inv ≫ (tensorRightSq Ψ W).hom ▷ braid Y W ≫ (α_ _ _ _).hom ≫
        (z' ⊗ₘ 𝟙 W) ◁ (braidNat f (𝟙 W)).hom =
      (α_ _ _ _).inv ≫ (braidNat f (𝟙 W)).hom ▷ (𝟙 W ⊗ₘ z) ≫ (α_ _ _ _).hom ≫ braid X W ◁ (tensorLeftSq W Ψ).hom ≫
        (α_ _ _ _).inv ≫ (braidNat z' (𝟙 W)).inv ▷ (𝟙 W ⊗ₘ f) ≫ (α_ _ _ _).hom :=
  passCube_of_paste (braidNat f (𝟙 W)) (braidNat z' (𝟙 W)) (braidNat z (𝟙 W)) (tensorRightSq Ψ W)
    (tensorLeftSq W Ψ) (braidNat_passCube_paste Ψ W)

section ThreeLetters

variable {X₀ X₁ X₂ X₃ : B} (a : X₀ ⟶ X₁) (y : X₁ ⟶ X₂) (r : X₂ ⟶ X₃) (W : B)

/-- The cell of `b` at a composite of two letters, between its tensorators, is the pasting of the cells at the letters. -/
theorem braidNat_two_paste {Y Y' Y'' : B} (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    (tensorRightComp g h W).hom ▷ braid Y'' W ≫ (braidNat (g ≫ h) (𝟙 W)).hom ≫ braid Y W ◁ (tensorLeftComp W g h).inv =
      (squarePaste (braidNat g (𝟙 W)) (braidNat h (𝟙 W))).hom := by
  rw [braidNat_tensorRightComp_split, hom_inv_whiskerRight_assoc]

/-- **The three-letter braid-pass cell is the pasting of the cells of `b` at its letters.** -/
theorem braidPassCell_hom_paste :
    (braidPassCell a y r W).hom =
      𝟙 _ ⊗≫ (squarePaste (braidNat a (𝟙 W)) (squarePaste (braidNat y (𝟙 W)) (braidNat r (𝟙 W)))).hom ⊗≫ 𝟙 _ := by
  rw [braidPassCell_hom]
  simp only [tensorRightComp₃, tensorLeftComp₃, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    squarePaste_hom]
  calc _ = 𝟙 _ ⊗≫ ((a ⊗ₘ 𝟙 W) ◁ (tensorRightComp y r W).hom) ▷ braid X₃ W ⊗≫
          ((tensorRightComp a (y ≫ r) W).hom ▷ braid X₃ W ≫ (braidNat (a ≫ y ≫ r) (𝟙 W)).hom ≫
            braid X₀ W ◁ (tensorLeftComp W a (y ≫ r)).inv) ⊗≫
          braid X₀ W ◁ ((𝟙 W ⊗ₘ a) ◁ (tensorLeftComp W y r).inv) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (a ⊗ₘ 𝟙 W) ◁ ((tensorRightComp y r W).hom ▷ braid X₃ W ≫ (braidNat (y ≫ r) (𝟙 W)).hom) ⊗≫
          ((braidNat a (𝟙 W)).hom ▷ (𝟙 W ⊗ₘ (y ≫ r)) ≫ (braid X₀ W ≫ (𝟙 W ⊗ₘ a)) ◁ (tensorLeftComp W y r).inv) ⊗≫
          𝟙 _ := by
        rw [braidNat_two_paste, squarePaste_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ (a ⊗ₘ 𝟙 W) ◁ ((tensorRightComp y r W).hom ▷ braid X₃ W ≫ (braidNat (y ≫ r) (𝟙 W)).hom ≫
            braid X₁ W ◁ (tensorLeftComp W y r).inv) ⊗≫
          (braidNat a (𝟙 W)).hom ▷ ((𝟙 W ⊗ₘ y) ≫ (𝟙 W ⊗ₘ r)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        bicategory
    _ = _ := by
        rw [braidNat_two_paste, squarePaste_hom]
        bicategory

variable {a y r} {z₀ : X₀ ⟶ X₀} {z₁ : X₁ ⟶ X₁} {z₂ : X₂ ⟶ X₂} {z₃ : X₃ ⟶ X₃}
  (Ψa : a ≫ z₁ ≅ z₀ ≫ a) (Ψy : y ≫ z₂ ≅ z₁ ≫ y) (Ψr : r ≫ z₃ ≅ z₂ ≫ r)

/-- **The three-letter braid-pass cell is natural for the passenger**: the crossing of `(a ⊗ U) ⊙ (y ⊗ U) ⊙ (r ⊗ U) ⊙ b` (through `b` by
`b_{(z₃, U)}⁻¹`, then through the three letters under `− ⊗ U_W`), followed by the pasted cell, is the pasted cell followed by the crossing
of `b ⊙ (U ⊗ a) ⊙ (U ⊗ y) ⊙ (U ⊗ r)` (through the three letters under `U_W ⊗ −`, then through `b` by `b_{(z₀, U)}⁻¹`). -/
theorem braidPass_paste_natural_pass :
    (cubeSrc (braidNat z₃ (𝟙 W))
          (squarePaste (tensorRightSq Ψa W) (squarePaste (tensorRightSq Ψy W) (tensorRightSq Ψr W)))).hom ≫
        (z₀ ⊗ₘ 𝟙 W) ◁ (squarePaste (braidNat a (𝟙 W)) (squarePaste (braidNat y (𝟙 W)) (braidNat r (𝟙 W)))).hom =
      (squarePaste (braidNat a (𝟙 W)) (squarePaste (braidNat y (𝟙 W)) (braidNat r (𝟙 W)))).hom ▷ (𝟙 W ⊗ₘ z₃) ≫
        (cubeTgt (braidNat z₀ (𝟙 W))
          (squarePaste (tensorLeftSq W Ψa) (squarePaste (tensorLeftSq W Ψy) (tensorLeftSq W Ψr)))).hom :=
  passCube_natural _ _ _ _ _
    (passCube_paste (braidNat a (𝟙 W)) (squarePaste (braidNat y (𝟙 W)) (braidNat r (𝟙 W)))
      (braidNat z₀ (𝟙 W)) (braidNat z₁ (𝟙 W)) (braidNat z₃ (𝟙 W))
      (tensorRightSq Ψa W) (squarePaste (tensorRightSq Ψy W) (tensorRightSq Ψr W))
      (tensorLeftSq W Ψa) (squarePaste (tensorLeftSq W Ψy) (tensorLeftSq W Ψr))
      (braidNat_passCube Ψa W)
      (passCube_paste (braidNat y (𝟙 W)) (braidNat r (𝟙 W)) (braidNat z₁ (𝟙 W)) (braidNat z₂ (𝟙 W)) (braidNat z₃ (𝟙 W))
        (tensorRightSq Ψy W) (tensorRightSq Ψr W) (tensorLeftSq W Ψy) (tensorLeftSq W Ψr)
        (braidNat_passCube Ψy W) (braidNat_passCube Ψr W)))

end ThreeLetters

end Cattrace.Passenger
