import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairTensorRightMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotLift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPastingLeft
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitLoop
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxUnit
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotCellsComp2
import Cattrace.Bicategory.PseudonaturalAdjointEquivalence

/-!
# The square of the associator cell (k16) at the inner sink with a scalar tail

`scalarOutAssocSquare : ScalarOutAssocSquare W A g x s` — the proposition of
`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxCells`, proved: the cell (k16) `= k16Gen W A x` (the naturality of the associator `a`
at `(U_W, U_A, x)`; `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells`) at the sink `x ≫ s` with a scalar tail
`s : I ⟶ I`, followed by the carrier `scalarOutTwoUnitor` (the scalar box behind `R_{W⊗A}`, through `ρ_{W,A} = rightTwoUnitor W A`),
equals the carrier `scalarOutTensorLeft` (the scalar box behind `U_W ⊗ R_A`) followed by (k16) at `x`, whiskered by `s`. Typed over
`[MonoidalBicategoryWeak B]`, in the namespace `Cattrace.MonoidalBicategory`, for arbitrary 0-cells `W`, `A`, `Y` and 1-cells
`g : W ⊗ A ⟶ I`, `x : Y ⟶ I` (typed and proved by SHEAF G4 hand N3, 2026-12-02). (k16) is the sixteenth of the twenty cells of `κ`
that the ladder of `κ` at its inner sink (a later module of this family) follows.

Notation: `[s] = scalarBox s`, `rUnit`, `rCounit` (unit and counit of `R ⊣ R•`) and `scalarBoxTensorLeft W A s : U_W ⊗ [s] ≅ [s]`
are the cells of `Cattrace.Bicategory.Monoidal.ScalarBox`; `R = runit`, `R• = runitInv`.

The steps:
* THE MATE. `runitUnitL W A` is the unit of the whiskered equivalence `U_W ⊗ R_A ⊣ U_W ⊗ R•_A`. `runitInvTensor_hom_eq` unfolds the
  landed cell `runitInvTensor W A` (`Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper`) on this unit and the counit of `R` at
  `W ⊗ A`, by the landed `runitInvTensor_eq`, `runitAssoc_eq` (`Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitLoop`);
  `runit_whiskerLeft_rCounit_inv` is the left triangle identity of `R_X ⊣ R•_X` solved for the inverse counit; `rightTwoUnitor_mate`
  concludes that `runitInvTensor W A` is the mate of `ρ_{W,A}` along the two units.
* THE LIFTED PIECES. `boxOfRunitL W A s` is `boxOfRunit A s` (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxUnit`) under `U_W ⊗ −`,
  `splitL` the two tensorators that split the tail; `boxOfRunitL_hom`, `toBoxL_hom` write `boxOfRunitL` and `toBoxL` in these pieces,
  by the landed laws of the pseudofunctor `U_W ⊗ −`: `tensorLeft_map₂_whiskerLeft_weak`, `tensorLeft_map₂_whiskerRight_weak`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotLift`), `tensorLeft_map₂_associator`, `tensorLeft_map₂_associator_inv`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPastingLeft`).
* THE SQUARE WITHOUT THE SINK `g`. `k16Rho W A e` is (k16) at a sink `e` followed by `ρ_{W,A}⁻¹`; `scalarBoxTensorLeft_hom` reads the
  last three cells of `scalarBoxTensorLeft` as `k16Rho W A s`; `k16Rho_boxOfRunit` is the mate square at the scalar (from
  `rightTwoUnitor_mate`); `k16Rho_toBox` is the square at the sink `x ≫ s`, from the landed `k16Gen_comp` (`k16Gen` at a composite in
  its third slot; `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotCellsComp2`), `toBoxL_hom` and the mate square.
* `scalarOutAssocSquare` adds the sink `g`: `k16Rho_toBox`, one interchange with `boxOut g s`, and `ρ⁻¹ ≫ ρ = 𝟙`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.ScalarBox

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The unit of the whiskered equivalence `U_W ⊗ R_A ⊣ U_W ⊗ R•_A`. -/
def runitUnitL (W A : B) :
    𝟙 (W ⊗ (A ⊗ unitObj B)) ≅ (𝟙 W ⊗ₘ runit A) ≫ (𝟙 W ⊗ₘ runitInv A) :=
  whiskerLeftEquivUnit W (rUnit A)

/-- `runitInvTensor W A` unfolded on the unit `runitUnitL W A` and the counit of `R` at `W ⊗ A`: the mate of `ρ_{W,A}`. -/
theorem runitInvTensor_hom_eq (W A : B) :
    (runitInvTensor W A).hom =
      (λ_ _).inv ≫ (rCounit (W ⊗ A)).inv ▷ (𝟙 W ⊗ₘ runitInv A) ≫ (α_ _ _ _).hom ≫
        runitInv (W ⊗ A) ◁ ((rightTwoUnitor W A).hom ▷ (𝟙 W ⊗ₘ runitInv A) ≫ (α_ _ _ _).hom ≫
          assoc W A (unitObj B) ◁ (runitUnitL W A).inv ≫ (ρ_ _).hom) := by
  rw [runitInvTensor_eq, runitAssoc_eq]
  simp only [runitUnitL, whiskerLeftEquivUnit, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerLeftIso_hom, whiskerLeft_comp, Category.assoc, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv]
  rfl

/-- The left triangle identity of `R_X ⊣ R•_X`, solved for the inverse counit. -/
theorem runit_whiskerLeft_rCounit_inv (X : B) :
    runit X ◁ (rCounit X).inv = (ρ_ _).hom ≫ (λ_ _).inv ≫ (rUnit X).hom ▷ runit X ≫ (α_ _ _ _).hom := by
  have htri : (rUnit X).hom ▷ runit X ⊗≫ runit X ◁ (rCounit X).hom = (λ_ (runit X)).hom ≫ (ρ_ (runit X)).inv :=
    ((runitEquiv B).app X).left_triangle_hom
  rw [← cancel_mono (runit X ◁ (rCounit X).hom), whiskerLeft_inv_hom]
  have : ((ρ_ (runit X)).hom ≫ (λ_ (runit X)).inv ≫ (rUnit X).hom ▷ runit X ≫ (α_ _ _ _).hom) ≫ runit X ◁ (rCounit X).hom =
      (ρ_ (runit X)).hom ≫ (λ_ (runit X)).inv ≫ ((rUnit X).hom ▷ runit X ⊗≫ runit X ◁ (rCounit X).hom) := by
    bicategory
  rw [this, htri]
  simp

/-- **The mate of `ρ_{W,A}`**: the unit of `U_W ⊗ R_A` behind `a_{W,A,I}`, carried by `runitInvTensor W A` and `ρ_{W,A}⁻¹`, is the unit of
`R` at `W ⊗ A` — `runitInvTensor` is the mate of `ρ` along these two units (`runitInvTensor_hom_eq`, the left triangle of `R_{W⊗A}`). -/
theorem rightTwoUnitor_mate (W A : B) :
    assoc W A (unitObj B) ◁ (runitUnitL W A).hom ⊗≫
        (assoc W A (unitObj B) ≫ (𝟙 W ⊗ₘ runit A)) ◁ (runitInvTensor W A).hom ⊗≫
        (rightTwoUnitor W A).inv ▷ (runitInv (W ⊗ A) ≫ assoc W A (unitObj B)) =
      𝟙 _ ⊗≫ (rUnit (W ⊗ A)).hom ▷ assoc W A (unitObj B) ⊗≫ 𝟙 _ := by
  have hrIT := runitInvTensor_hom_eq W A
  have htri := runit_whiskerLeft_rCounit_inv (B := B) (W ⊗ A)
  have hexA : (assoc W A (unitObj B) ≫ (𝟙 W ⊗ₘ runit A)) ◁ (runitInvTensor W A).hom ≫
        (rightTwoUnitor W A).inv ▷ (runitInv (W ⊗ A) ≫ assoc W A (unitObj B)) =
      (rightTwoUnitor W A).inv ▷ (𝟙 W ⊗ₘ runitInv A) ≫ runit (W ⊗ A) ◁ (runitInvTensor W A).hom := by
    rw [whisker_exchange]
  have hexC : 𝟙 ((W ⊗ A) ⊗ unitObj B) ◁ (assoc W A (unitObj B) ◁ (runitUnitL W A).hom ≫
          (α_ (assoc W A (unitObj B)) (𝟙 W ⊗ₘ runit A) (𝟙 W ⊗ₘ runitInv A)).inv ≫
          (rightTwoUnitor W A).inv ▷ (𝟙 W ⊗ₘ runitInv A)) ≫
        (rUnit (W ⊗ A)).hom ▷ (runit (W ⊗ A) ≫ (𝟙 W ⊗ₘ runitInv A)) =
      (rUnit (W ⊗ A)).hom ▷ (assoc W A (unitObj B) ≫ 𝟙 (W ⊗ (A ⊗ unitObj B))) ≫
        (runit (W ⊗ A) ≫ runitInv (W ⊗ A)) ◁ (assoc W A (unitObj B) ◁ (runitUnitL W A).hom ≫
          (α_ (assoc W A (unitObj B)) (𝟙 W ⊗ₘ runit A) (𝟙 W ⊗ₘ runitInv A)).inv ≫
          (rightTwoUnitor W A).inv ▷ (𝟙 W ⊗ₘ runitInv A)) := by
    rw [whisker_exchange]
  have hcancel : (assoc W A (unitObj B) ◁ (runitUnitL W A).hom ≫
          (α_ (assoc W A (unitObj B)) (𝟙 W ⊗ₘ runit A) (𝟙 W ⊗ₘ runitInv A)).inv ≫
          (rightTwoUnitor W A).inv ▷ (𝟙 W ⊗ₘ runitInv A)) ≫
        (rightTwoUnitor W A).hom ▷ (𝟙 W ⊗ₘ runitInv A) ≫
        (α_ (assoc W A (unitObj B)) (𝟙 W ⊗ₘ runit A) (𝟙 W ⊗ₘ runitInv A)).hom ≫
        assoc W A (unitObj B) ◁ (runitUnitL W A).inv =
      𝟙 (assoc W A (unitObj B) ≫ 𝟙 (W ⊗ (A ⊗ unitObj B))) := by
    simp
  calc _ = assoc W A (unitObj B) ◁ (runitUnitL W A).hom ⊗≫
          ((assoc W A (unitObj B) ≫ (𝟙 W ⊗ₘ runit A)) ◁ (runitInvTensor W A).hom ≫
            (rightTwoUnitor W A).inv ▷ (runitInv (W ⊗ A) ≫ assoc W A (unitObj B))) := by
        bicategory
    _ = assoc W A (unitObj B) ◁ (runitUnitL W A).hom ⊗≫
          ((rightTwoUnitor W A).inv ▷ (𝟙 W ⊗ₘ runitInv A) ≫ runit (W ⊗ A) ◁ (runitInvTensor W A).hom) := by
        rw [hexA]
    _ = assoc W A (unitObj B) ◁ (runitUnitL W A).hom ⊗≫ (rightTwoUnitor W A).inv ▷ (𝟙 W ⊗ₘ runitInv A) ⊗≫
          (runit (W ⊗ A) ◁ (rCounit (W ⊗ A)).inv) ▷ (𝟙 W ⊗ₘ runitInv A) ⊗≫
          (runit (W ⊗ A) ≫ runitInv (W ⊗ A)) ◁ ((rightTwoUnitor W A).hom ▷ (𝟙 W ⊗ₘ runitInv A) ≫
            (α_ (assoc W A (unitObj B)) (𝟙 W ⊗ₘ runit A) (𝟙 W ⊗ₘ runitInv A)).hom ≫
            assoc W A (unitObj B) ◁ (runitUnitL W A).inv) ⊗≫ 𝟙 _ := by
        rw [hrIT]
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 ((W ⊗ A) ⊗ unitObj B) ◁ (assoc W A (unitObj B) ◁ (runitUnitL W A).hom ≫
              (α_ (assoc W A (unitObj B)) (𝟙 W ⊗ₘ runit A) (𝟙 W ⊗ₘ runitInv A)).inv ≫
              (rightTwoUnitor W A).inv ▷ (𝟙 W ⊗ₘ runitInv A)) ≫
            (rUnit (W ⊗ A)).hom ▷ (runit (W ⊗ A) ≫ (𝟙 W ⊗ₘ runitInv A))) ⊗≫
          (runit (W ⊗ A) ≫ runitInv (W ⊗ A)) ◁ ((rightTwoUnitor W A).hom ▷ (𝟙 W ⊗ₘ runitInv A) ≫
            (α_ (assoc W A (unitObj B)) (𝟙 W ⊗ₘ runit A) (𝟙 W ⊗ₘ runitInv A)).hom ≫
            assoc W A (unitObj B) ◁ (runitUnitL W A).inv) ⊗≫ 𝟙 _ := by
        rw [htri]
        bicategory
    _ = 𝟙 _ ⊗≫ (rUnit (W ⊗ A)).hom ▷ assoc W A (unitObj B) ⊗≫
          (runit (W ⊗ A) ≫ runitInv (W ⊗ A)) ◁ ((assoc W A (unitObj B) ◁ (runitUnitL W A).hom ≫
              (α_ (assoc W A (unitObj B)) (𝟙 W ⊗ₘ runit A) (𝟙 W ⊗ₘ runitInv A)).inv ≫
              (rightTwoUnitor W A).inv ▷ (𝟙 W ⊗ₘ runitInv A)) ≫
            (rightTwoUnitor W A).hom ▷ (𝟙 W ⊗ₘ runitInv A) ≫
            (α_ (assoc W A (unitObj B)) (𝟙 W ⊗ₘ runit A) (𝟙 W ⊗ₘ runitInv A)).hom ≫
            assoc W A (unitObj B) ◁ (runitUnitL W A).inv) ⊗≫ 𝟙 _ := by
        rw [hexC]
        bicategory
    _ = _ := by
        rw [hcancel]
        bicategory

/-! ### `toBox` under `U_W ⊗ −`, in its lifted pieces -/

variable {Y : B}

/-- `boxOfRunit A s` under `U_W ⊗ −`: `(U_W ⊗ (U_A ⊗ s)) ≫ (U_W ⊗ R_A) ≅ (U_W ⊗ R_A) ≫ (U_W ⊗ [s])`. -/
def boxOfRunitL (W A : B) (s : unitObj B ⟶ unitObj B) :
    (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ s)) ≫ (𝟙 W ⊗ₘ runit A) ≅ (𝟙 W ⊗ₘ runit A) ≫ (𝟙 W ⊗ₘ scalarBox (X := A) s) :=
  tensorLeftComp W (𝟙 A ⊗ₘ s) (runit A) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (boxOfRunit A s)) ≪≫
    (tensorLeftComp W (runit A) (scalarBox s)).symm

/-- The split of the scalar tail under `U_W ⊗ (U_A ⊗ −)`: the two tensorators. -/
def splitL (W A : B) (x : Y ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) :
    𝟙 W ⊗ₘ (𝟙 A ⊗ₘ (x ≫ s)) ≅ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ x)) ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ s)) :=
  (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (tensorLeftComp A x s).symm) ≪≫
    (tensorLeftComp W (𝟙 A ⊗ₘ x) (𝟙 A ⊗ₘ s)).symm

/-- `boxOfRunitL` is the whiskered unit `runitUnitL W A` between the tensorators (the unit, whisker and associator laws of
`U_W ⊗ −`). -/
theorem boxOfRunitL_hom (W A : B) (s : unitObj B ⟶ unitObj B) :
    (boxOfRunitL W A s).hom =
      (tensorLeftComp W (𝟙 A ⊗ₘ s) (runit A)).hom ≫ (λ_ _).inv ≫
        (runitUnitL W A).hom ▷ (𝟙 W ⊗ₘ ((𝟙 A ⊗ₘ s) ≫ runit A)) ≫ (α_ _ _ _).hom ≫
        (𝟙 W ⊗ₘ runit A) ◁ (tensorLeftComp W (runitInv A) ((𝟙 A ⊗ₘ s) ≫ runit A)).hom := by
  have e : (𝟙 (𝟙 W) ×ₘ ((λ_ ((𝟙 A ⊗ₘ s) ≫ runit A)).inv ≫ (rUnit A).hom ▷ ((𝟙 A ⊗ₘ s) ≫ runit A) ≫
        (α_ (runit A) (runitInv A) ((𝟙 A ⊗ₘ s) ≫ runit A)).hom)) =
      (𝟙 (𝟙 W) ×ₘ (λ_ ((𝟙 A ⊗ₘ s) ≫ runit A)).inv) ≫ (𝟙 (𝟙 W) ×ₘ ((rUnit A).hom ▷ ((𝟙 A ⊗ₘ s) ≫ runit A))) ≫
        (𝟙 (𝟙 W) ×ₘ (α_ (runit A) (runitInv A) ((𝟙 A ⊗ₘ s) ≫ runit A)).hom) :=
    Prod.ext (by simp) (by simp)
  simp only [boxOfRunitL, boxOfRunit, runitUnitL, whiskerLeftEquivUnit, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, whiskerRightIso_hom, Category.assoc, comp_whiskerRight]
  rw [e, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, tensorRight_map₂_leftUnitor_inv_mirror,
    tensorLeft_map₂_whiskerRight_weak, tensorLeft_map₂_associator]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- `toBoxL` in its lifted pieces: the split of the tail, then `boxOfRunitL` (the whisker and associator laws of `U_W ⊗ −`). -/
theorem toBoxL_hom (W A : B) (x : Y ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) :
    (toBoxL W A x s).hom =
      (splitL W A x s).hom ▷ (𝟙 W ⊗ₘ runit A) ≫ (α_ _ _ _).hom ≫
        (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ x)) ◁ (boxOfRunitL W A s).hom ≫ (α_ _ _ _).inv := by
  have e : (𝟙 (𝟙 W) ×ₘ ((tensorLeftComp A x s).inv ▷ runit A ≫ (α_ (𝟙 A ⊗ₘ x) (𝟙 A ⊗ₘ s) (runit A)).hom ≫
        (𝟙 A ⊗ₘ x) ◁ (boxOfRunit A s).hom ≫ (α_ (𝟙 A ⊗ₘ x) (runit A) (scalarBox s)).inv)) =
      (𝟙 (𝟙 W) ×ₘ ((tensorLeftComp A x s).inv ▷ runit A)) ≫
        (𝟙 (𝟙 W) ×ₘ (α_ (𝟙 A ⊗ₘ x) (𝟙 A ⊗ₘ s) (runit A)).hom) ≫
        (𝟙 (𝟙 W) ×ₘ ((𝟙 A ⊗ₘ x) ◁ (boxOfRunit A s).hom)) ≫
        (𝟙 (𝟙 W) ×ₘ (α_ (𝟙 A ⊗ₘ x) (runit A) (scalarBox s)).inv) :=
    Prod.ext (by simp) (by simp)
  simp only [toBoxL, toBox, splitL, boxOfRunitL, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  rw [e, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, tensorLeft_map₂_whiskerRight_weak,
    tensorLeft_map₂_associator, tensorLeft_map₂_whiskerLeft_weak, tensorLeft_map₂_associator_inv]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight, Category.comp_id]

/-! ### `(k16)` followed by `ρ⁻¹`, and the mate square at the scalar -/

/-- `(k16)` at a sink `e`, followed by `ρ_{W,A}⁻¹`: `(a ≫ (U_W ⊗ (U_A ⊗ e))) ≫ (U_W ⊗ R_A) ⟶ (U_{W⊗A} ⊗ e) ≫ R_{W⊗A}`. -/
def k16Rho (W A : B) {V : B} (e : V ⟶ unitObj B) :
    (assoc W A V ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ e))) ≫ (𝟙 W ⊗ₘ runit A) ⟶ (𝟙 (W ⊗ A) ⊗ₘ e) ≫ runit (W ⊗ A) :=
  (k16Gen W A e).hom ▷ (𝟙 W ⊗ₘ runit A) ≫ (α_ _ _ _).hom ≫ (𝟙 (W ⊗ A) ⊗ₘ e) ◁ (rightTwoUnitor W A).inv

/-- The cell `Cattrace.ScalarBox.scalarBoxTensorLeft` with its last three cells (`assocNat⁻¹`, `ρ⁻¹`, `tensorIdLeft`) read as `(k16)` at `s` followed by
`ρ⁻¹` (one interchange). -/
theorem scalarBoxTensorLeft_hom (W A : B) (s : unitObj B ⟶ unitObj B) :
    (scalarBoxTensorLeft W A s).hom =
      (tensorLeftComp W (runitInv A) ((𝟙 A ⊗ₘ s) ≫ runit A)).inv ≫
        (𝟙 W ⊗ₘ runitInv A) ◁ (tensorLeftComp W (𝟙 A ⊗ₘ s) (runit A)).inv ⊗≫
        (runitInvTensor W A).hom ▷ ((𝟙 W ⊗ₘ (𝟙 A ⊗ₘ s)) ≫ (𝟙 W ⊗ₘ runit A)) ⊗≫
        runitInv (W ⊗ A) ◁ k16Rho W A s ⊗≫ 𝟙 _ := by
  have hex : ((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ s) ◁ (rightTwoUnitor W A).inv ≫ (tensorIdLeft W A s).hom ▷ runit (W ⊗ A) =
      (tensorIdLeft W A s).hom ▷ (assoc W A (unitObj B) ≫ (𝟙 W ⊗ₘ runit A)) ≫
        (𝟙 (W ⊗ A) ⊗ₘ s) ◁ (rightTwoUnitor W A).inv := by
    rw [whisker_exchange]
  have hk : k16Rho W A s =
      ((assocNat (𝟙 W) (𝟙 A) s).inv ≫ (tensorIdLeft W A s).hom ▷ assoc W A (unitObj B)) ▷ (𝟙 W ⊗ₘ runit A) ≫
        (α_ _ _ _).hom ≫ (𝟙 (W ⊗ A) ⊗ₘ s) ◁ (rightTwoUnitor W A).inv := rfl
  rw [hk]
  simp only [scalarBoxTensorLeft, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Category.comp_id]
  calc _ = (tensorLeftComp W (runitInv A) ((𝟙 A ⊗ₘ s) ≫ runit A)).inv ≫
          (𝟙 W ⊗ₘ runitInv A) ◁ (tensorLeftComp W (𝟙 A ⊗ₘ s) (runit A)).inv ⊗≫
          (runitInvTensor W A).hom ▷ ((𝟙 W ⊗ₘ (𝟙 A ⊗ₘ s)) ≫ (𝟙 W ⊗ₘ runit A)) ⊗≫
          runitInv (W ⊗ A) ◁ (assocNat (𝟙 W) (𝟙 A) s).inv ▷ (𝟙 W ⊗ₘ runit A) ⊗≫
          runitInv (W ⊗ A) ◁ (((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ s) ◁ (rightTwoUnitor W A).inv ≫
            (tensorIdLeft W A s).hom ▷ runit (W ⊗ A)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = (tensorLeftComp W (runitInv A) ((𝟙 A ⊗ₘ s) ≫ runit A)).inv ≫
          (𝟙 W ⊗ₘ runitInv A) ◁ (tensorLeftComp W (𝟙 A ⊗ₘ s) (runit A)).inv ⊗≫
          (runitInvTensor W A).hom ▷ ((𝟙 W ⊗ₘ (𝟙 A ⊗ₘ s)) ≫ (𝟙 W ⊗ₘ runit A)) ⊗≫
          runitInv (W ⊗ A) ◁ (assocNat (𝟙 W) (𝟙 A) s).inv ▷ (𝟙 W ⊗ₘ runit A) ⊗≫
          runitInv (W ⊗ A) ◁ ((tensorIdLeft W A s).hom ▷ (assoc W A (unitObj B) ≫ (𝟙 W ⊗ₘ runit A)) ≫
            (𝟙 (W ⊗ A) ⊗ₘ s) ◁ (rightTwoUnitor W A).inv) ⊗≫ 𝟙 _ := by
        rw [hex]
    _ = _ := by bicategory

/-- **The mate square at the scalar**: `(k16)` at `s`, `ρ⁻¹`, then the box behind `R_{W⊗A}` is the box behind `U_W ⊗ R_A`
(`boxOfRunitL`), the cell `Cattrace.ScalarBox.scalarBoxTensorLeft`, then `ρ⁻¹` — the mate `rightTwoUnitor_mate` and three interchanges. -/
theorem k16Rho_boxOfRunit (W A : B) (s : unitObj B ⟶ unitObj B) :
    k16Rho W A s ≫ (boxOfRunit (W ⊗ A) s).hom =
      𝟙 _ ⊗≫ assoc W A (unitObj B) ◁ (boxOfRunitL W A s).hom ⊗≫
        (assoc W A (unitObj B) ≫ (𝟙 W ⊗ₘ runit A)) ◁ (scalarBoxTensorLeft W A s).hom ⊗≫
        (rightTwoUnitor W A).inv ▷ scalarBox (X := W ⊗ A) s ⊗≫ 𝟙 _ := by
  have hb : (boxOfRunit (W ⊗ A) s).hom =
      (λ_ _).inv ≫ (rUnit (W ⊗ A)).hom ▷ ((𝟙 (W ⊗ A) ⊗ₘ s) ≫ runit (W ⊗ A)) ≫ (α_ _ _ _).hom := rfl
  have hex1 : (runitUnitL W A).hom ▷ (𝟙 W ⊗ₘ ((𝟙 A ⊗ₘ s) ≫ runit A)) ≫
        ((𝟙 W ⊗ₘ runit A) ≫ (𝟙 W ⊗ₘ runitInv A)) ◁ (tensorLeftComp W (𝟙 A ⊗ₘ s) (runit A)).inv =
      𝟙 (W ⊗ (A ⊗ unitObj B)) ◁ (tensorLeftComp W (𝟙 A ⊗ₘ s) (runit A)).inv ≫
        (runitUnitL W A).hom ▷ ((𝟙 W ⊗ₘ (𝟙 A ⊗ₘ s)) ≫ (𝟙 W ⊗ₘ runit A)) := by
    rw [← whisker_exchange]
  have hex2 : ((assoc W A (unitObj B) ≫ (𝟙 W ⊗ₘ runit A)) ≫ runitInv (W ⊗ A)) ◁ k16Rho W A s ≫
        ((rightTwoUnitor W A).inv ▷ runitInv (W ⊗ A)) ▷ ((𝟙 (W ⊗ A) ⊗ₘ s) ≫ runit (W ⊗ A)) =
      ((rightTwoUnitor W A).inv ▷ runitInv (W ⊗ A)) ▷
          ((assoc W A (unitObj B) ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ s))) ≫ (𝟙 W ⊗ₘ runit A)) ≫
        (runit (W ⊗ A) ≫ runitInv (W ⊗ A)) ◁ k16Rho W A s := by
    rw [whisker_exchange]
  have hex3 : (rUnit (W ⊗ A)).hom ▷ ((assoc W A (unitObj B) ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ s))) ≫ (𝟙 W ⊗ₘ runit A)) ≫
        (runit (W ⊗ A) ≫ runitInv (W ⊗ A)) ◁ k16Rho W A s =
      𝟙 ((W ⊗ A) ⊗ unitObj B) ◁ k16Rho W A s ≫
        (rUnit (W ⊗ A)).hom ▷ ((𝟙 (W ⊗ A) ⊗ₘ s) ≫ runit (W ⊗ A)) := by
    rw [← whisker_exchange]
  have hc1 : (tensorLeftComp W (𝟙 A ⊗ₘ s) (runit A)).hom ≫ (λ_ _).inv ≫ 𝟙 (W ⊗ (A ⊗ unitObj B)) ◁
        (tensorLeftComp W (𝟙 A ⊗ₘ s) (runit A)).inv = (λ_ _).inv := by
    simp
  rw [hb, boxOfRunitL_hom, scalarBoxTensorLeft_hom]
  symm
  calc _ = 𝟙 _ ⊗≫ assoc W A (unitObj B) ◁ (tensorLeftComp W (𝟙 A ⊗ₘ s) (runit A)).hom ⊗≫
          assoc W A (unitObj B) ◁ ((runitUnitL W A).hom ▷ (𝟙 W ⊗ₘ ((𝟙 A ⊗ₘ s) ≫ runit A)) ≫
            ((𝟙 W ⊗ₘ runit A) ≫ (𝟙 W ⊗ₘ runitInv A)) ◁ (tensorLeftComp W (𝟙 A ⊗ₘ s) (runit A)).inv) ⊗≫
          (assoc W A (unitObj B) ≫ (𝟙 W ⊗ₘ runit A)) ◁
            (runitInvTensor W A).hom ▷ ((𝟙 W ⊗ₘ (𝟙 A ⊗ₘ s)) ≫ (𝟙 W ⊗ₘ runit A)) ⊗≫
          (((assoc W A (unitObj B) ≫ (𝟙 W ⊗ₘ runit A)) ≫ runitInv (W ⊗ A)) ◁ k16Rho W A s ≫
            ((rightTwoUnitor W A).inv ▷ runitInv (W ⊗ A)) ▷ ((𝟙 (W ⊗ A) ⊗ₘ s) ≫ runit (W ⊗ A))) ⊗≫ 𝟙 _ := by
        have hc : (tensorLeftComp W (runitInv A) ((𝟙 A ⊗ₘ s) ≫ runit A)).hom ≫
            (tensorLeftComp W (runitInv A) ((𝟙 A ⊗ₘ s) ≫ runit A)).inv = 𝟙 _ := Iso.hom_inv_id _
        calc _ = 𝟙 _ ⊗≫ assoc W A (unitObj B) ◁ (tensorLeftComp W (𝟙 A ⊗ₘ s) (runit A)).hom ⊗≫
              assoc W A (unitObj B) ◁ (runitUnitL W A).hom ▷ (𝟙 W ⊗ₘ ((𝟙 A ⊗ₘ s) ≫ runit A)) ⊗≫
              (assoc W A (unitObj B) ≫ (𝟙 W ⊗ₘ runit A)) ◁
                ((tensorLeftComp W (runitInv A) ((𝟙 A ⊗ₘ s) ≫ runit A)).hom ≫
                  (tensorLeftComp W (runitInv A) ((𝟙 A ⊗ₘ s) ≫ runit A)).inv) ⊗≫
              (assoc W A (unitObj B) ≫ (𝟙 W ⊗ₘ runit A) ≫ (𝟙 W ⊗ₘ runitInv A)) ◁
                (tensorLeftComp W (𝟙 A ⊗ₘ s) (runit A)).inv ⊗≫
              (assoc W A (unitObj B) ≫ (𝟙 W ⊗ₘ runit A)) ◁
                (runitInvTensor W A).hom ▷ ((𝟙 W ⊗ₘ (𝟙 A ⊗ₘ s)) ≫ (𝟙 W ⊗ₘ runit A)) ⊗≫
              ((assoc W A (unitObj B) ≫ (𝟙 W ⊗ₘ runit A)) ≫ runitInv (W ⊗ A)) ◁ k16Rho W A s ⊗≫
              ((rightTwoUnitor W A).inv ▷ runitInv (W ⊗ A)) ▷ ((𝟙 (W ⊗ A) ⊗ₘ s) ≫ runit (W ⊗ A)) ⊗≫ 𝟙 _ := by
              bicategory
          _ = _ := by
              rw [hc]
              bicategory
    _ = 𝟙 _ ⊗≫ assoc W A (unitObj B) ◁ ((tensorLeftComp W (𝟙 A ⊗ₘ s) (runit A)).hom ≫ (λ_ _).inv ≫
            𝟙 (W ⊗ (A ⊗ unitObj B)) ◁ (tensorLeftComp W (𝟙 A ⊗ₘ s) (runit A)).inv) ⊗≫
          (assoc W A (unitObj B) ◁ (runitUnitL W A).hom ⊗≫
            (assoc W A (unitObj B) ≫ (𝟙 W ⊗ₘ runit A)) ◁ (runitInvTensor W A).hom ⊗≫
            (rightTwoUnitor W A).inv ▷ (runitInv (W ⊗ A) ≫ assoc W A (unitObj B))) ▷
              ((𝟙 W ⊗ₘ (𝟙 A ⊗ₘ s)) ≫ (𝟙 W ⊗ₘ runit A)) ⊗≫
          (runit (W ⊗ A) ≫ runitInv (W ⊗ A)) ◁ k16Rho W A s ⊗≫ 𝟙 _ := by
        rw [hex1, hex2]
        bicategory
    _ = 𝟙 _ ⊗≫ ((rUnit (W ⊗ A)).hom ▷ ((assoc W A (unitObj B) ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ s))) ≫ (𝟙 W ⊗ₘ runit A)) ≫
            (runit (W ⊗ A) ≫ runitInv (W ⊗ A)) ◁ k16Rho W A s) ⊗≫ 𝟙 _ := by
        rw [hc1, rightTwoUnitor_mate]
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 ((W ⊗ A) ⊗ unitObj B) ◁ k16Rho W A s ≫
            (rUnit (W ⊗ A)).hom ▷ ((𝟙 (W ⊗ A) ⊗ₘ s) ≫ runit (W ⊗ A))) ⊗≫ 𝟙 _ := by
        rw [hex3]
    _ = _ := by bicategory

/-! ### The square of `(k16)` -/

/-- **The `g`-free square of `(k16)`**: `(k16)` at the sink `x ≫ s`, `ρ⁻¹`, then the box behind `R_{W⊗A}` (`toBox`) is the box
behind `U_W ⊗ R_A` (`toBoxL`), the cell `Cattrace.ScalarBox.scalarBoxTensorLeft`, then `(k16)` at `x` and `ρ⁻¹` next to the box — `k16Gen_comp`, the
lifted pieces of `toBoxL`, the mate square at the scalar. -/
theorem k16Rho_toBox (W A : B) (x : Y ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) :
    k16Rho W A (x ≫ s) ≫ (toBox (W ⊗ A) x s).hom =
      𝟙 _ ⊗≫ assoc W A Y ◁ (toBoxL W A x s).hom ⊗≫
        (assoc W A Y ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ x)) ≫ (𝟙 W ⊗ₘ runit A)) ◁ (scalarBoxTensorLeft W A s).hom ⊗≫
        k16Rho W A x ▷ scalarBox (X := W ⊗ A) s ⊗≫ 𝟙 _ := by
  have hkxs : k16Rho W A (x ≫ s) =
      (k16Gen W A (x ≫ s)).hom ▷ (𝟙 W ⊗ₘ runit A) ≫ (α_ _ _ _).hom ≫
        (𝟙 (W ⊗ A) ⊗ₘ (x ≫ s)) ◁ (rightTwoUnitor W A).inv := rfl
  have hkx : k16Rho W A x =
      (k16Gen W A x).hom ▷ (𝟙 W ⊗ₘ runit A) ≫ (α_ _ _ _).hom ≫ (𝟙 (W ⊗ A) ⊗ₘ x) ◁ (rightTwoUnitor W A).inv := rfl
  have hks : (k16Gen W A s).hom ▷ (𝟙 W ⊗ₘ runit A) ≫ (α_ _ _ _).hom ≫ (𝟙 (W ⊗ A) ⊗ₘ s) ◁ (rightTwoUnitor W A).inv =
      k16Rho W A s := rfl
  have htb : (toBox (W ⊗ A) x s).hom =
      (tensorLeftComp (W ⊗ A) x s).inv ▷ runit (W ⊗ A) ≫ (α_ _ _ _).hom ≫
        (𝟙 (W ⊗ A) ⊗ₘ x) ◁ (boxOfRunit (W ⊗ A) s).hom ≫ (α_ _ _ _).inv := rfl
  have hsp : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorLeftComp A x s).inv) ≫
      (tensorLeftComp W (𝟙 A ⊗ₘ x) (𝟙 A ⊗ₘ s)).inv = (splitL W A x s).hom := rfl
  have hM := k16Rho_boxOfRunit W A s
  have hexX : (tensorLeftComp (W ⊗ A) x s).hom ▷ (assoc W A (unitObj B) ≫ (𝟙 W ⊗ₘ runit A)) ≫
        (𝟙 (W ⊗ A) ⊗ₘ (x ≫ s)) ◁ (rightTwoUnitor W A).inv =
      ((𝟙 (W ⊗ A) ⊗ₘ x) ≫ (𝟙 (W ⊗ A) ⊗ₘ s)) ◁ (rightTwoUnitor W A).inv ≫
        (tensorLeftComp (W ⊗ A) x s).hom ▷ runit (W ⊗ A) := by
    rw [← whisker_exchange]
  have hc : (tensorLeftComp (W ⊗ A) x s).hom ▷ runit (W ⊗ A) ≫ (tensorLeftComp (W ⊗ A) x s).inv ▷ runit (W ⊗ A) =
      𝟙 _ := by
    rw [hom_inv_whiskerRight]
  have hexK : (k16Gen W A x).hom ▷ ((𝟙 W ⊗ₘ (𝟙 A ⊗ₘ s)) ≫ (𝟙 W ⊗ₘ runit A)) ≫
        ((𝟙 (W ⊗ A) ⊗ₘ x) ≫ assoc W A (unitObj B)) ◁
          ((boxOfRunitL W A s).hom ≫ (𝟙 W ⊗ₘ runit A) ◁ (scalarBoxTensorLeft W A s).hom) =
      (assoc W A Y ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ x))) ◁
          ((boxOfRunitL W A s).hom ≫ (𝟙 W ⊗ₘ runit A) ◁ (scalarBoxTensorLeft W A s).hom) ≫
        (k16Gen W A x).hom ▷ ((𝟙 W ⊗ₘ runit A) ≫ scalarBox (X := W ⊗ A) s) := by
    rw [← whisker_exchange]
  rw [hkxs, k16Gen_comp, hsp, htb, toBoxL_hom, hkx]
  calc _ = 𝟙 _ ⊗≫ assoc W A Y ◁ (splitL W A x s).hom ▷ (𝟙 W ⊗ₘ runit A) ⊗≫
          (k16Gen W A x).hom ▷ ((𝟙 W ⊗ₘ (𝟙 A ⊗ₘ s)) ≫ (𝟙 W ⊗ₘ runit A)) ⊗≫
          (𝟙 (W ⊗ A) ⊗ₘ x) ◁ (k16Gen W A s).hom ▷ (𝟙 W ⊗ₘ runit A) ⊗≫
          ((tensorLeftComp (W ⊗ A) x s).hom ▷ (assoc W A (unitObj B) ≫ (𝟙 W ⊗ₘ runit A)) ≫
            (𝟙 (W ⊗ A) ⊗ₘ (x ≫ s)) ◁ (rightTwoUnitor W A).inv) ⊗≫
          (tensorLeftComp (W ⊗ A) x s).inv ▷ runit (W ⊗ A) ⊗≫
          (𝟙 (W ⊗ A) ⊗ₘ x) ◁ (boxOfRunit (W ⊗ A) s).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ assoc W A Y ◁ (splitL W A x s).hom ▷ (𝟙 W ⊗ₘ runit A) ⊗≫
          (k16Gen W A x).hom ▷ ((𝟙 W ⊗ₘ (𝟙 A ⊗ₘ s)) ≫ (𝟙 W ⊗ₘ runit A)) ⊗≫
          (𝟙 (W ⊗ A) ⊗ₘ x) ◁ ((k16Gen W A s).hom ▷ (𝟙 W ⊗ₘ runit A) ≫ (α_ _ _ _).hom ≫
            (𝟙 (W ⊗ A) ⊗ₘ s) ◁ (rightTwoUnitor W A).inv) ⊗≫
          ((tensorLeftComp (W ⊗ A) x s).hom ▷ runit (W ⊗ A) ≫ (tensorLeftComp (W ⊗ A) x s).inv ▷ runit (W ⊗ A)) ⊗≫
          (𝟙 (W ⊗ A) ⊗ₘ x) ◁ (boxOfRunit (W ⊗ A) s).hom ⊗≫ 𝟙 _ := by
        rw [hexX]
        bicategory
    _ = 𝟙 _ ⊗≫ assoc W A Y ◁ (splitL W A x s).hom ▷ (𝟙 W ⊗ₘ runit A) ⊗≫
          (k16Gen W A x).hom ▷ ((𝟙 W ⊗ₘ (𝟙 A ⊗ₘ s)) ≫ (𝟙 W ⊗ₘ runit A)) ⊗≫
          (𝟙 (W ⊗ A) ⊗ₘ x) ◁ (k16Rho W A s ≫ (boxOfRunit (W ⊗ A) s).hom) ⊗≫ 𝟙 _ := by
        rw [hc, hks]
        bicategory
    _ = 𝟙 _ ⊗≫ assoc W A Y ◁ (splitL W A x s).hom ▷ (𝟙 W ⊗ₘ runit A) ⊗≫
          ((k16Gen W A x).hom ▷ ((𝟙 W ⊗ₘ (𝟙 A ⊗ₘ s)) ≫ (𝟙 W ⊗ₘ runit A)) ≫
            ((𝟙 (W ⊗ A) ⊗ₘ x) ≫ assoc W A (unitObj B)) ◁
              ((boxOfRunitL W A s).hom ≫ (𝟙 W ⊗ₘ runit A) ◁ (scalarBoxTensorLeft W A s).hom)) ⊗≫
          (𝟙 (W ⊗ A) ⊗ₘ x) ◁ (rightTwoUnitor W A).inv ▷ scalarBox (X := W ⊗ A) s ⊗≫ 𝟙 _ := by
        rw [hM]
        bicategory
    _ = 𝟙 _ ⊗≫ assoc W A Y ◁ (splitL W A x s).hom ▷ (𝟙 W ⊗ₘ runit A) ⊗≫
          ((assoc W A Y ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ x))) ◁
              ((boxOfRunitL W A s).hom ≫ (𝟙 W ⊗ₘ runit A) ◁ (scalarBoxTensorLeft W A s).hom) ≫
            (k16Gen W A x).hom ▷ ((𝟙 W ⊗ₘ runit A) ≫ scalarBox (X := W ⊗ A) s)) ⊗≫
          (𝟙 (W ⊗ A) ⊗ₘ x) ◁ (rightTwoUnitor W A).inv ▷ scalarBox (X := W ⊗ A) s ⊗≫ 𝟙 _ := by
        rw [hexK]
    _ = _ := by bicategory

/-- **(k16), local, inner sink**: `(k16) = k16Gen W A x` at the sink `x ≫ s`, between the carriers `scalarOutTwoUnitor` and
`scalarOutTensorLeft` — the `g`-free square `k16Rho_toBox`, one interchange with `boxOut g s`, and `ρ⁻¹ ≫ ρ = 𝟙`. -/
theorem scalarOutAssocSquare (W A : B) (g : W ⊗ A ⟶ unitObj B) (x : Y ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) :
    ScalarOutAssocSquare W A g x s := by
  have hkxs : k16Rho W A (x ≫ s) =
      (k16Gen W A (x ≫ s)).hom ▷ (𝟙 W ⊗ₘ runit A) ≫ (α_ _ _ _).hom ≫
        (𝟙 (W ⊗ A) ⊗ₘ (x ≫ s)) ◁ (rightTwoUnitor W A).inv := rfl
  have hkx : k16Rho W A x =
      (k16Gen W A x).hom ▷ (𝟙 W ⊗ₘ runit A) ≫ (α_ _ _ _).hom ≫ (𝟙 (W ⊗ A) ⊗ₘ x) ◁ (rightTwoUnitor W A).inv := rfl
  have key := k16Rho_toBox W A x s
  rw [hkxs, hkx] at key
  have hexT : ((k16Gen W A x).hom ▷ (𝟙 W ⊗ₘ runit A) ≫ (α_ _ _ _).hom ≫
          (𝟙 (W ⊗ A) ⊗ₘ x) ◁ (rightTwoUnitor W A).inv) ▷ (scalarBox (X := W ⊗ A) s ≫ g) ≫
        ((𝟙 (W ⊗ A) ⊗ₘ x) ≫ runit (W ⊗ A)) ◁ (boxOut g s).hom =
      ((assoc W A Y ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ x))) ≫ (𝟙 W ⊗ₘ runit A)) ◁ (boxOut g s).hom ≫
        ((k16Gen W A x).hom ▷ (𝟙 W ⊗ₘ runit A) ≫ (α_ _ _ _).hom ≫
          (𝟙 (W ⊗ A) ⊗ₘ x) ◁ (rightTwoUnitor W A).inv) ▷ (g ≫ s) := by
    rw [← whisker_exchange]
  have hcT : (𝟙 (W ⊗ A) ⊗ₘ x) ◁ (rightTwoUnitor W A).inv ▷ g ≫ (𝟙 (W ⊗ A) ⊗ₘ x) ◁ (rightTwoUnitor W A).hom ▷ g =
      𝟙 _ := by
    rw [← whiskerLeft_comp, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id]
  unfold ScalarOutAssocSquare
  simp only [scalarOutTwoUnitor, scalarOutRunit, scalarOutTensorLeft, boxExitL, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  calc _ = 𝟙 _ ⊗≫ (((k16Gen W A (x ≫ s)).hom ▷ (𝟙 W ⊗ₘ runit A) ≫ (α_ _ _ _).hom ≫
            (𝟙 (W ⊗ A) ⊗ₘ (x ≫ s)) ◁ (rightTwoUnitor W A).inv) ≫ (toBox (W ⊗ A) x s).hom) ▷ g ⊗≫
          ((𝟙 (W ⊗ A) ⊗ₘ x) ≫ runit (W ⊗ A)) ◁ (boxOut g s).hom ⊗≫
          ((𝟙 (W ⊗ A) ⊗ₘ x) ◁ (rightTwoUnitor W A).hom ▷ g) ▷ s ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ assoc W A Y ◁ (toBoxL W A x s).hom ▷ g ⊗≫
          (assoc W A Y ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ x)) ≫ (𝟙 W ⊗ₘ runit A)) ◁ (scalarBoxTensorLeft W A s).hom ▷ g ⊗≫
          (((k16Gen W A x).hom ▷ (𝟙 W ⊗ₘ runit A) ≫ (α_ _ _ _).hom ≫
              (𝟙 (W ⊗ A) ⊗ₘ x) ◁ (rightTwoUnitor W A).inv) ▷ (scalarBox (X := W ⊗ A) s ≫ g) ≫
            ((𝟙 (W ⊗ A) ⊗ₘ x) ≫ runit (W ⊗ A)) ◁ (boxOut g s).hom) ⊗≫
          ((𝟙 (W ⊗ A) ⊗ₘ x) ◁ (rightTwoUnitor W A).hom ▷ g) ▷ s ⊗≫ 𝟙 _ := by
        rw [key]
        bicategory
    _ = 𝟙 _ ⊗≫ assoc W A Y ◁ (toBoxL W A x s).hom ▷ g ⊗≫
          (assoc W A Y ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ x)) ≫ (𝟙 W ⊗ₘ runit A)) ◁
            ((scalarBoxTensorLeft W A s).hom ▷ g ≫ (boxOut g s).hom) ⊗≫
          ((k16Gen W A x).hom ▷ ((𝟙 W ⊗ₘ runit A) ≫ g)) ▷ s ⊗≫
          ((𝟙 (W ⊗ A) ⊗ₘ x) ◁ (rightTwoUnitor W A).inv ▷ g ≫
            (𝟙 (W ⊗ A) ⊗ₘ x) ◁ (rightTwoUnitor W A).hom ▷ g) ▷ s ⊗≫ 𝟙 _ := by
        rw [hexT]
        bicategory
    _ = _ := by
        rw [hcT]
        bicategory

end Cattrace.MonoidalBicategory
