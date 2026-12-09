import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotLift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPasting
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue.PentagonNormalFormsRows2
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxUnit
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCells

/-!
# The square of the unitor-naturality cell (k9) at the inner sink with a scalar tail

`scalarOutBoxSquare : ScalarOutBoxSquare W f g x s` — the proposition of `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxCells`,
proved. The cell (k9) `= k9Gen f W` is the naturality of `R = runit` at a 1-cell `f : A ⟶ A'` under `− ⊗ U_W`, and (k10)
`= k10Gen x f W` the interchange of the blocks `f` and `x` under `− ⊗ U_W` (both landed,
`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCells`). With a scalar tail `s : I ⟶ I` on the sink `x`, the square
says: (k9) behind the scalar-tailed block, followed by the carrier `scalarOutInterchange` ((k10) at `x ≫ s`, the scalar box behind
`R_{A'} ⊗ U_W`, (k10)⁻¹ at `x`), equals the carrier `scalarOutBox` (the scalar box behind `R_A ⊗ U_W` passes `f ⊗ U_W`) followed by
(k9), whiskered by `s` (typed and proved by SHEAF G4 hand N3, 2026-12-02). (k9), (k10) are the ninth and tenth of the twenty cells
of `κ` that the ladder of `κ` at its inner sink (a later module of this family) follows.

* `splitR W A g₁ g₂` — the two tensorators that split a composite block under `(U_A ⊗ −) ⊗ U_W`; `boxOfRunitR W A s` — the cell
  `boxOfRunit A s` of `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxUnit` under `− ⊗ U_W`.
* `toBoxR_hom` — `toBoxR` in these pieces: the split of the tail, then `boxOfRunitR`.
* `k10Gen_comp_block` — (k10) at a composite block: `k10Gen (g₁ ≫ g₂) f W` is the pasting of `k10Gen g₂ f W` and `k10Gen g₁ f W`
  between the splits of the block; from the landed `blockInterchange_comp_right`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeComp`) under `− ⊗ U_W`.
* `boxOfRunitR_boxNatR` — the unit square of the scalar box at a 1-cell, `boxOfRunit_scalarBoxNat` of
  `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxUnit` (called (U1)), under `− ⊗ U_W`: (k9) behind the bare block, (k10) at `s`,
  then the box behind `R_{A'} ⊗ U_W` is the box behind `R_A ⊗ U_W` passing `f ⊗ U_W` (`boxNatR`), then (k9) next to the box.
* `k9Gen_k10Gen_toBoxR` — the square without the sink `g`, from the three lemmas above.
* `scalarOutBoxSquare` — `k9Gen_k10Gen_toBoxR`, one interchange with the exit `boxExitR`, and `(k10) ≫ (k10)⁻¹ = 𝟙` at `x`.

The three lifts into the slot `− ⊗ U_W` use the landed laws of that pseudofunctor: `tensorRight_map₂_whiskerLeft_weak`,
`tensorRight_map₂_whiskerRight_weak` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotLift`),
`tensorRight_map₂_associator`, `tensorRight_map₂_associator_inv` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPasting`),
`tensorRight_map₂_comp_slot` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue.PentagonNormalFormsRows2`).

Classes: everything but the last theorem is typed over `[MonoidalBicategoryWeak B]` in the namespace `Cattrace.MonoidalBicategory`;
`scalarOutBoxSquare` over `[SymmetricMonoidalBicategoryWeak B]` in the namespace `Cattrace.BraidedMonoidalBicategory`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.ScalarBox

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The split of a composite block under `(U_A ⊗ −) ⊗ U_W`: the two tensorators. -/
def splitR (W A : B) {Y Y₁ Y' : B} (g₁ : Y ⟶ Y₁) (g₂ : Y₁ ⟶ Y') :
    (𝟙 A ⊗ₘ (g₁ ≫ g₂)) ⊗ₘ 𝟙 W ≅ ((𝟙 A ⊗ₘ g₁) ⊗ₘ 𝟙 W) ≫ ((𝟙 A ⊗ₘ g₂) ⊗ₘ 𝟙 W) :=
  (tensorFun B).map₂Iso (Iso.prod (tensorLeftComp A g₁ g₂).symm (Iso.refl (𝟙 W))) ≪≫
    (tensorRightComp (𝟙 A ⊗ₘ g₁) (𝟙 A ⊗ₘ g₂) W).symm

/-- `boxOfRunit A s` under `− ⊗ U_W`: `((U_A ⊗ s) ⊗ U_W) ≫ (R_A ⊗ U_W) ≅ (R_A ⊗ U_W) ≫ ([s] ⊗ U_W)`. -/
def boxOfRunitR (W A : B) (s : unitObj B ⟶ unitObj B) :
    ((𝟙 A ⊗ₘ s) ⊗ₘ 𝟙 W) ≫ (runit A ⊗ₘ 𝟙 W) ≅ (runit A ⊗ₘ 𝟙 W) ≫ (scalarBox (X := A) s ⊗ₘ 𝟙 W) :=
  tensorRightComp (𝟙 A ⊗ₘ s) (runit A) W ≪≫ (tensorFun B).map₂Iso (Iso.prod (boxOfRunit A s) (Iso.refl (𝟙 W))) ≪≫
    (tensorRightComp (runit A) (scalarBox s) W).symm

/-- `toBoxR` in its lifted pieces: the split of the tail, then `boxOfRunitR` (the whisker and associator laws of `− ⊗ U_W`). -/
theorem toBoxR_hom {Y : B} (W A : B) (x : Y ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) :
    (toBoxR W A x s).hom =
      (splitR W A x s).hom ▷ (runit A ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
        ((𝟙 A ⊗ₘ x) ⊗ₘ 𝟙 W) ◁ (boxOfRunitR W A s).hom ≫ (α_ _ _ _).inv := by
  simp only [toBoxR, toBox, splitR, boxOfRunitR, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  repeat rw [tensorRight_map₂_comp_slot]
  rw [tensorRight_map₂_whiskerRight_weak, tensorRight_map₂_associator, tensorRight_map₂_whiskerLeft_weak,
    tensorRight_map₂_associator_inv]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight, Category.comp_id]

/-- **(k10) at a composite block**: `k10Gen (g₁ ≫ g₂) f W` is the pasting of `k10Gen g₂ f W` and `k10Gen g₁ f W` between the splits of
the block — `blockInterchange_comp_right` under `− ⊗ U_W`. -/
theorem k10Gen_comp_block {Y Y₁ Y' A A' : B} (g₁ : Y ⟶ Y₁) (g₂ : Y₁ ⟶ Y') (f : A ⟶ A') (W : B) :
    (k10Gen (g₁ ≫ g₂) f W).hom =
      (splitR W A g₁ g₂).hom ▷ ((f ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
        ((𝟙 A ⊗ₘ g₁) ⊗ₘ 𝟙 W) ◁ (k10Gen g₂ f W).hom ≫ (α_ _ _ _).inv ≫
        (k10Gen g₁ f W).hom ▷ ((𝟙 A' ⊗ₘ g₂) ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
        ((f ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ◁ (splitR W A' g₁ g₂).inv := by
  simp only [k10Gen, splitR, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, comp_whiskerRight,
    whiskerLeft_comp]
  rw [blockInterchange_comp_right]
  repeat rw [tensorRight_map₂_comp_slot]
  repeat rw [tensorRight_map₂_whiskerRight_weak]
  repeat rw [tensorRight_map₂_whiskerLeft_weak]
  repeat rw [tensorRight_map₂_associator]
  repeat rw [tensorRight_map₂_associator_inv]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- **The unit square (U1) under `− ⊗ U_W`**: `(k9)` behind the bare block, `(k10)` at `s`, then the box behind `R_{A'} ⊗ 1` is the box
behind `R_A ⊗ 1` passing `f ⊗ 1` (`boxNatR`), then `(k9)` next to the box — `boxOfRunit_scalarBoxNat` under `− ⊗ U_W`. -/
theorem boxOfRunitR_boxNatR {A A' : B} (f : A ⟶ A') (s : unitObj B ⟶ unitObj B) (W : B) :
    (α_ _ _ _).hom ≫ ((𝟙 A ⊗ₘ s) ⊗ₘ 𝟙 W) ◁ (k9Gen f W).hom ≫ (α_ _ _ _).inv ≫
        (k10Gen s f W).hom ▷ (runit A' ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
        ((f ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ◁ (boxOfRunitR W A' s).hom =
      (boxOfRunitR W A s).hom ▷ (f ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫ (runit A ⊗ₘ 𝟙 W) ◁ (boxNatR W f s).hom ≫
        (α_ _ _ _).inv ≫ (k9Gen f W).hom ▷ (scalarBox (X := A') s ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom := by
  have h3 : (boxOfRunitR W A s).hom ▷ (f ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫ (runit A ⊗ₘ 𝟙 W) ◁ (boxNatR W f s).hom =
      (α_ _ _ _).hom ≫ ((𝟙 A ⊗ₘ s) ⊗ₘ 𝟙 W) ◁ (k9Gen f W).hom ≫ (α_ _ _ _).inv ≫
        (k10Gen s f W).hom ▷ (runit A' ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
        ((f ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ◁ (boxOfRunitR W A' s).hom ≫ (α_ _ _ _).inv ≫
        (k9Gen f W).inv ▷ (scalarBox (X := A') s ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom := by
    have key := congrArg (fun θ : ((𝟙 A ⊗ₘ s) ≫ runit A) ≫ f ⟶ runit A ≫ f ≫ scalarBox s =>
        (tensorRightComp (𝟙 A ⊗ₘ s) (runit A) W).hom ▷ (f ⊗ₘ 𝟙 W) ≫
          (tensorRightComp ((𝟙 A ⊗ₘ s) ≫ runit A) f W).hom ≫
          (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp (runit A) (f ≫ scalarBox s) W).inv ≫
          (runit A ⊗ₘ 𝟙 W) ◁ (tensorRightComp f (scalarBox s) W).inv)
      (boxOfRunit_scalarBoxNat f s)
    dsimp only at key
    repeat rw [tensorRight_map₂_comp_slot] at key
    repeat rw [tensorRight_map₂_whiskerRight_weak] at key
    repeat rw [tensorRight_map₂_whiskerLeft_weak] at key
    repeat rw [tensorRight_map₂_associator] at key
    repeat rw [tensorRight_map₂_associator_inv] at key
    simp only [Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv,
      Category.comp_id] at key
    simp only [boxOfRunitR, boxNatR, k9Gen, k10Gen, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
      Category.assoc, comp_whiskerRight, whiskerLeft_comp]
    exact key
  rw [reassoc_of% h3]
  simp only [Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id, Category.comp_id]

/-- **The `g`-free square of `(k9)`**: `(k9)` behind the scalar-tailed block, `(k10)` at `x ≫ s`, then the box behind `R_{A'} ⊗ 1`
(`toBoxR`) is the box behind `R_A ⊗ 1`, passing `f ⊗ 1` (`boxNatR`), then `(k9)` and `(k10)` at `x` next to the box. -/
theorem k9Gen_k10Gen_toBoxR {Y A A' : B} (f : A ⟶ A') (x : Y ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) (W : B) :
    ((𝟙 A ⊗ₘ (x ≫ s)) ⊗ₘ 𝟙 W) ◁ (k9Gen f W).hom ⊗≫ (k10Gen (x ≫ s) f W).hom ▷ (runit A' ⊗ₘ 𝟙 W) ⊗≫
        ((f ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ◁ (toBoxR W A' x s).hom =
      𝟙 _ ⊗≫ (toBoxR W A x s).hom ▷ (f ⊗ₘ 𝟙 W) ⊗≫
        (((𝟙 A ⊗ₘ x) ⊗ₘ 𝟙 W) ≫ (runit A ⊗ₘ 𝟙 W)) ◁ (boxNatR W f s).hom ⊗≫
        (((𝟙 A ⊗ₘ x) ⊗ₘ 𝟙 W) ◁ (k9Gen f W).hom) ▷ (scalarBox (X := A') s ⊗ₘ 𝟙 W) ⊗≫
        ((k10Gen x f W).hom ▷ (runit A' ⊗ₘ 𝟙 W)) ▷ (scalarBox (X := A') s ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ := by
  have h3 := boxOfRunitR_boxNatR f s W
  have hex1 : ((𝟙 A ⊗ₘ (x ≫ s)) ⊗ₘ 𝟙 W) ◁ (k9Gen f W).hom ≫
        (splitR W A x s).hom ▷ (((f ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ≫ (runit A' ⊗ₘ 𝟙 W)) =
      (splitR W A x s).hom ▷ ((runit A ⊗ₘ 𝟙 W) ≫ (f ⊗ₘ 𝟙 W)) ≫
        (((𝟙 A ⊗ₘ x) ⊗ₘ 𝟙 W) ≫ ((𝟙 A ⊗ₘ s) ⊗ₘ 𝟙 W)) ◁ (k9Gen f W).hom := by
    rw [whisker_exchange]
  have hc : (splitR W A' x s).inv ▷ (runit A' ⊗ₘ 𝟙 W) ≫ (splitR W A' x s).hom ▷ (runit A' ⊗ₘ 𝟙 W) = 𝟙 _ := by
    rw [inv_hom_whiskerRight]
  have hex2 : (k10Gen x f W).hom ▷ (((𝟙 A' ⊗ₘ s) ⊗ₘ 𝟙 W) ≫ (runit A' ⊗ₘ 𝟙 W)) ≫
        (((f ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ ((𝟙 A' ⊗ₘ x) ⊗ₘ 𝟙 W)) ◁ (boxOfRunitR W A' s).hom =
      (((𝟙 A ⊗ₘ x) ⊗ₘ 𝟙 W) ≫ ((f ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W)) ◁ (boxOfRunitR W A' s).hom ≫
        (k10Gen x f W).hom ▷ ((runit A' ⊗ₘ 𝟙 W) ≫ (scalarBox (X := A') s ⊗ₘ 𝟙 W)) := by
    rw [← whisker_exchange]
  rw [k10Gen_comp_block, toBoxR_hom W A' x s, toBoxR_hom W A x s]
  calc _ = 𝟙 _ ⊗≫ (((𝟙 A ⊗ₘ (x ≫ s)) ⊗ₘ 𝟙 W) ◁ (k9Gen f W).hom ≫
            (splitR W A x s).hom ▷ (((f ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ≫ (runit A' ⊗ₘ 𝟙 W))) ⊗≫
          ((𝟙 A ⊗ₘ x) ⊗ₘ 𝟙 W) ◁ (k10Gen s f W).hom ▷ (runit A' ⊗ₘ 𝟙 W) ⊗≫
          (k10Gen x f W).hom ▷ (((𝟙 A' ⊗ₘ s) ⊗ₘ 𝟙 W) ≫ (runit A' ⊗ₘ 𝟙 W)) ⊗≫
          ((f ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ◁ ((splitR W A' x s).inv ▷ (runit A' ⊗ₘ 𝟙 W) ≫
            (splitR W A' x s).hom ▷ (runit A' ⊗ₘ 𝟙 W)) ⊗≫
          (((f ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ ((𝟙 A' ⊗ₘ x) ⊗ₘ 𝟙 W)) ◁ (boxOfRunitR W A' s).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (splitR W A x s).hom ▷ ((runit A ⊗ₘ 𝟙 W) ≫ (f ⊗ₘ 𝟙 W)) ⊗≫
          ((𝟙 A ⊗ₘ x) ⊗ₘ 𝟙 W) ◁ ((𝟙 A ⊗ₘ s) ⊗ₘ 𝟙 W) ◁ (k9Gen f W).hom ⊗≫
          ((𝟙 A ⊗ₘ x) ⊗ₘ 𝟙 W) ◁ (k10Gen s f W).hom ▷ (runit A' ⊗ₘ 𝟙 W) ⊗≫
          ((k10Gen x f W).hom ▷ (((𝟙 A' ⊗ₘ s) ⊗ₘ 𝟙 W) ≫ (runit A' ⊗ₘ 𝟙 W)) ≫
            (((f ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ ((𝟙 A' ⊗ₘ x) ⊗ₘ 𝟙 W)) ◁ (boxOfRunitR W A' s).hom) ⊗≫ 𝟙 _ := by
        rw [hex1, hc]
        bicategory
    _ = 𝟙 _ ⊗≫ (splitR W A x s).hom ▷ ((runit A ⊗ₘ 𝟙 W) ≫ (f ⊗ₘ 𝟙 W)) ⊗≫
          ((𝟙 A ⊗ₘ x) ⊗ₘ 𝟙 W) ◁ ((α_ _ _ _).hom ≫ ((𝟙 A ⊗ₘ s) ⊗ₘ 𝟙 W) ◁ (k9Gen f W).hom ≫ (α_ _ _ _).inv ≫
            (k10Gen s f W).hom ▷ (runit A' ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
            ((f ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ◁ (boxOfRunitR W A' s).hom) ⊗≫
          (k10Gen x f W).hom ▷ ((runit A' ⊗ₘ 𝟙 W) ≫ (scalarBox (X := A') s ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
        rw [hex2]
        bicategory
    _ = 𝟙 _ ⊗≫ (splitR W A x s).hom ▷ ((runit A ⊗ₘ 𝟙 W) ≫ (f ⊗ₘ 𝟙 W)) ⊗≫
          ((𝟙 A ⊗ₘ x) ⊗ₘ 𝟙 W) ◁ ((boxOfRunitR W A s).hom ▷ (f ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
            (runit A ⊗ₘ 𝟙 W) ◁ (boxNatR W f s).hom ≫ (α_ _ _ _).inv ≫
            (k9Gen f W).hom ▷ (scalarBox (X := A') s ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom) ⊗≫
          (k10Gen x f W).hom ▷ ((runit A' ⊗ₘ 𝟙 W) ≫ (scalarBox (X := A') s ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
        rw [h3]
    _ = _ := by bicategory

end Cattrace.MonoidalBicategory

namespace Cattrace.BraidedMonoidalBicategory

open Cattrace.ScalarBox MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {Y : B}

/-- **(k9), local, inner sink**: `(k9) = k9Gen f W` behind the scalar-tailed block, between the carriers `scalarOutInterchange` and
`scalarOutBox` — the `g`-free square `k9Gen_k10Gen_toBoxR`, one interchange with `boxExitR`, and `(k10) ≫ (k10)⁻¹ = 𝟙` at `x`. -/
theorem scalarOutBoxSquare (W : B) {A A' : B} (f : A ⟶ A') (g : W ⊗ A' ⟶ unitObj B) (x : Y ⟶ unitObj B)
    (s : unitObj B ⟶ unitObj B) : ScalarOutBoxSquare W f g x s := by
  have key := k9Gen_k10Gen_toBoxR f x s W
  have hexT : ((α_ _ _ _).hom ≫ ((𝟙 A ⊗ₘ x) ⊗ₘ 𝟙 W) ◁ (k9Gen f W).hom ≫ (α_ _ _ _).inv ≫
          (k10Gen x f W).hom ▷ (runit A' ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom) ▷
          ((scalarBox (X := A') s ⊗ₘ 𝟙 W) ≫ braid A' W ≫ g) ≫
        (((f ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ ((𝟙 A' ⊗ₘ x) ⊗ₘ 𝟙 W) ≫ (runit A' ⊗ₘ 𝟙 W)) ◁ (boxExitR W A' g s).hom =
      ((((𝟙 A ⊗ₘ x) ⊗ₘ 𝟙 W) ≫ (runit A ⊗ₘ 𝟙 W)) ≫ (f ⊗ₘ 𝟙 W)) ◁ (boxExitR W A' g s).hom ≫
        ((α_ _ _ _).hom ≫ ((𝟙 A ⊗ₘ x) ⊗ₘ 𝟙 W) ◁ (k9Gen f W).hom ≫ (α_ _ _ _).inv ≫
          (k10Gen x f W).hom ▷ (runit A' ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom) ▷ ((braid A' W ≫ g) ≫ s) := by
    rw [← whisker_exchange]
  have hc : (k10Gen x f W).hom ▷ ((runit A' ⊗ₘ 𝟙 W) ≫ braid A' W ≫ g) ≫
      (k10Gen x f W).inv ▷ ((runit A' ⊗ₘ 𝟙 W) ≫ braid A' W ≫ g) = 𝟙 _ := by
    rw [hom_inv_whiskerRight]
  unfold ScalarOutBoxSquare
  simp only [scalarOutInterchange, k10Suffix, scalarOutBraid, scalarOutBox, bicategoricalIsoComp, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom,
    Category.assoc, Category.id_comp, Category.comp_id]
  calc _ = 𝟙 _ ⊗≫ (((𝟙 A ⊗ₘ (x ≫ s)) ⊗ₘ 𝟙 W) ◁ (k9Gen f W).hom ⊗≫ (k10Gen (x ≫ s) f W).hom ▷ (runit A' ⊗ₘ 𝟙 W) ⊗≫
            ((f ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ◁ (toBoxR W A' x s).hom) ▷ (braid A' W ≫ g) ⊗≫
          (((f ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ ((𝟙 A' ⊗ₘ x) ⊗ₘ 𝟙 W) ≫ (runit A' ⊗ₘ 𝟙 W)) ◁ (boxExitR W A' g s).hom ⊗≫
          ((k10Gen x f W).inv ▷ ((runit A' ⊗ₘ 𝟙 W) ≫ braid A' W ≫ g)) ▷ s ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (toBoxR W A x s).hom ▷ ((f ⊗ₘ 𝟙 W) ≫ braid A' W ≫ g) ⊗≫
          (((𝟙 A ⊗ₘ x) ⊗ₘ 𝟙 W) ≫ (runit A ⊗ₘ 𝟙 W)) ◁ (boxNatR W f s).hom ▷ (braid A' W ≫ g) ⊗≫
          (((α_ _ _ _).hom ≫ ((𝟙 A ⊗ₘ x) ⊗ₘ 𝟙 W) ◁ (k9Gen f W).hom ≫ (α_ _ _ _).inv ≫
              (k10Gen x f W).hom ▷ (runit A' ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom) ▷
              ((scalarBox (X := A') s ⊗ₘ 𝟙 W) ≫ braid A' W ≫ g) ≫
            (((f ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ ((𝟙 A' ⊗ₘ x) ⊗ₘ 𝟙 W) ≫ (runit A' ⊗ₘ 𝟙 W)) ◁ (boxExitR W A' g s).hom) ⊗≫
          ((k10Gen x f W).inv ▷ ((runit A' ⊗ₘ 𝟙 W) ≫ braid A' W ≫ g)) ▷ s ⊗≫ 𝟙 _ := by
        rw [key]
        bicategory
    _ = 𝟙 _ ⊗≫ (toBoxR W A x s).hom ▷ ((f ⊗ₘ 𝟙 W) ≫ braid A' W ≫ g) ⊗≫
          (((𝟙 A ⊗ₘ x) ⊗ₘ 𝟙 W) ≫ (runit A ⊗ₘ 𝟙 W)) ◁ (boxNatR W f s).hom ▷ (braid A' W ≫ g) ⊗≫
          (((((𝟙 A ⊗ₘ x) ⊗ₘ 𝟙 W) ≫ (runit A ⊗ₘ 𝟙 W)) ≫ (f ⊗ₘ 𝟙 W)) ◁ (boxExitR W A' g s).hom ≫
            ((α_ _ _ _).hom ≫ ((𝟙 A ⊗ₘ x) ⊗ₘ 𝟙 W) ◁ (k9Gen f W).hom ≫ (α_ _ _ _).inv ≫
              (k10Gen x f W).hom ▷ (runit A' ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom) ▷ ((braid A' W ≫ g) ≫ s)) ⊗≫
          ((k10Gen x f W).inv ▷ ((runit A' ⊗ₘ 𝟙 W) ≫ braid A' W ≫ g)) ▷ s ⊗≫ 𝟙 _ := by
        rw [hexT]
    _ = 𝟙 _ ⊗≫ (toBoxR W A x s).hom ▷ ((f ⊗ₘ 𝟙 W) ≫ braid A' W ≫ g) ⊗≫
          (((𝟙 A ⊗ₘ x) ⊗ₘ 𝟙 W) ≫ (runit A ⊗ₘ 𝟙 W)) ◁ (boxNatR W f s).hom ▷ (braid A' W ≫ g) ⊗≫
          ((((𝟙 A ⊗ₘ x) ⊗ₘ 𝟙 W) ≫ (runit A ⊗ₘ 𝟙 W)) ≫ (f ⊗ₘ 𝟙 W)) ◁ (boxExitR W A' g s).hom ⊗≫
          (((𝟙 A ⊗ₘ x) ⊗ₘ 𝟙 W) ◁ (k9Gen f W).hom ▷ (braid A' W ≫ g)) ▷ s ⊗≫
          ((k10Gen x f W).hom ▷ ((runit A' ⊗ₘ 𝟙 W) ≫ braid A' W ≫ g) ≫
            (k10Gen x f W).inv ▷ ((runit A' ⊗ₘ 𝟙 W) ≫ braid A' W ≫ g)) ▷ s ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [hc]
        bicategory

end Cattrace.BraidedMonoidalBicategory
