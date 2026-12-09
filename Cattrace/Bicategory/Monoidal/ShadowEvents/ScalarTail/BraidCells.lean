import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotComp
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.EquivalenceCancelSection
import Cattrace.Bicategory.Monoidal.ScalarBoxUnitCells
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.PseudonaturalAdjointEquivalence

/-!
# The swap of two sinks at a sink with a scalar tail: the generic braided cells

For sinks `g : Y ⟶ I`, `e : X ⟶ I` and a scalar `s : I ⟶ I` of a braided monoidal bicategory (`I` the unit 0-cell, `b` the braiding,
`L_I = lunit I`), this module defines the swap of the two sinks in front of `L_I` and proves its square with a scalar tail on the
sink `e`. Typed over `[BraidedMonoidalBicategoryHexStructWeak B]`, in the namespace `Cattrace.BraidedMonoidalBicategory`, for
arbitrary 0-cells and 1-cells into `I` (typed and proved by SHEAF G4 hand N3, 2026-12-02).

* `sinkSwap g e : b_{Y,X} ≫ (e ⊗ g) ≫ L_I ≅ (g ⊗ e) ≫ L_I` — the inverse of the pseudonaturality cell `braidNat g e` of `b`, then
  the landed cell `braidUnitLunitIso : b_{I,I} ≫ L_I ≅ L_I` (`Cattrace.Bicategory.Monoidal.BraidingUnit`). Its docstring calls it the
  cell (s4): it is the fourth cell of the swap `σ` of the raw rearrangement, for arbitrary sinks; the module
  `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Sigma` uses the square below at that cell.
* `braidUnitLunitIso_hom_eq_weak` — `braidUnitLunitIso` is `b_{I,I} ◁ υ_I` followed by `u_I` (`υ_I = unitorsAgreeIso`,
  `u = braidUnitU`): the statement of the landed `braidUnitLunitIso_hom_eq`
  (`Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkSlideHelpers`, stated there over `BraidedMonoidalBicategoryHexStruct`) over the
  weak class of this module, with the same proof: the right cancellation `whiskerRight_rightCancel`
  (`Cattrace.Bicategory.EquivalenceCancelSection`) that defines `β_I`, the left triangle identity of `R_I`, one interchange.
* `braidUnitLunitIso_scalar` — the unit square of `b_{I,I}` at a scalar: `braidUnitLunitIso` is compatible with the passage of
  `s`, which stands in the second factor before `b_{I,I}` (`lunitNat s`) and in the first factor after it (`scalarLunitFst s` of
  `Cattrace.Bicategory.Monoidal.ScalarBoxUnitCells`), through `braidNat (𝟙 I) s`. Proof: the landed modification axiom
  `braidUnitU_naturality` (`Cattrace.Bicategory.Monoidal.BraidingUnit`) at `f = s`. `braidNat_inv_braidUnitLunitIso_scalar` is the
  same square solved for the passage behind `b_{I,I}`.
* `sinkSwap_scalarTail g e s` — the square of the swap with a scalar tail: `sinkSwap g (e ≫ s)` followed by the extraction
  `sinkTailSnd g e s` of the scalar from the second factor equals the extraction `sinkTailFst e g s` from the first factor (behind
  `b_{Y,X}`) followed by `sinkSwap g e`, whiskered by `s`. Proof: the landed `braidNat_compTensorLeftId_hom` (`braidNat` at a composite
  in its second slot; `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotComp`) and the unit square.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- The braiding–unit law `braidUnitLunitIso` (`β_I ▷ L_I ≫ l°`) is `b_{I,I} ◁ υ_I ≫ u_I` (`unitorsAgreeIso`, `braidUnitU`): from the
right cancellation defining `β_I` (`whiskerRight_rightCancel`) and the left triangle identity of `R_I`, by one whisker exchange.
Class twin of `Cattrace.BraidedMonoidalBicategory.braidUnitLunitIso_hom_eq`
(`Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkSlideHelpers`), removed by the in-place record `weak_class_twins_inplace`. -/
theorem braidUnitLunitIso_hom_eq_weak :
    (braidUnitLunitIso (B := B)).hom =
      braid (unitObj B) (unitObj B) ◁ (unitorsAgreeIso (B := B)).hom ≫ braidUnitU (unitObj B) := by
  have h : braidUnitBeta (B := B) ▷ runit (unitObj B) = braidUnitThetaIso.hom :=
    Bicategory.whiskerRight_rightCancel (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) (unitObj B))
      (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) (unitObj B)) ((runitEquiv B).app (unitObj B)).left_triangle_hom
      braidUnitThetaIso.hom
  have hu : braidUnitU (unitObj B) =
      braidUnitBeta ▷ runit (unitObj B) ≫ (λ_ (runit (unitObj B))).hom ≫ (unitorsAgreeIso (B := B)).inv := by
    rw [h]; simp [braidUnitThetaIso]
  simp only [braidUnitLunitIso, Iso.trans_hom, whiskerRightIso_hom]
  rw [hu, ← Category.assoc, whisker_exchange, Category.assoc, leftUnitor_naturality_assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- **The unit square of `b_{I,I}` at a scalar**: `braidUnitLunitIso : b_{I,I} ≫ L_I ≅ L_I` is compatible with the passage of a scalar
`s` — in the second factor before `b_{I,I}` (`lunitNat s`), in the first factor after it (`scalarLunitFst s`), through
`braidNat (𝟙 I) s`. The modification axiom of `u` (`braidUnitU_naturality`) at `f = s`. -/
theorem braidUnitLunitIso_scalar (s : unitObj B ⟶ unitObj B) :
    (𝟙 (unitObj B) ⊗ₘ s) ◁ braidUnitLunitIso.hom ≫ (lunitNat s).hom =
      (α_ _ _ _).inv ≫ (braidNat (𝟙 (unitObj B)) s).hom ▷ lunit (unitObj B) ≫ (α_ _ _ _).hom ≫
        braid (unitObj B) (unitObj B) ◁ (scalarLunitFst s).hom ≫ (α_ _ _ _).inv ≫ braidUnitLunitIso.hom ▷ s := by
  have hU := braidUnitU_naturality (B := B) s
  rw [braidUnitLunitIso_hom_eq_weak, whiskerLeft_comp, Category.assoc, hU]
  simp only [compNat, scalarLunitFst, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  simp [-unitorsAgreeIso_hom, -unitorsAgreeIso_inv]

variable {X Y : B}

/-- The swap of two sinks before `L_I`: `b_{Y,X} ≫ (e ⊗ g) ≫ L_I ≅ (g ⊗ e) ≫ L_I` — `b_{(g, e)}⁻¹` and `b_{I,I} ≫ L_I ≅ L_I`
(`braidUnitLunitIso`); the cell `(s4)` of the swap `σ`, for arbitrary sinks. -/
def sinkSwap (g : Y ⟶ unitObj B) (e : X ⟶ unitObj B) :
    braid Y X ≫ (e ⊗ₘ g) ≫ lunit (unitObj B) ≅ (g ⊗ₘ e) ≫ lunit (unitObj B) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (braidNat g e).symm (lunit (unitObj B)) ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso (g ⊗ₘ e) braidUnitLunitIso

/-- The unit square, solved for the passage behind `b_{I,I}`. -/
theorem braidNat_inv_braidUnitLunitIso_scalar (s : unitObj B ⟶ unitObj B) :
    (braidNat (𝟙 (unitObj B)) s).inv ▷ lunit (unitObj B) ≫ (α_ _ _ _).hom ≫
        (𝟙 (unitObj B) ⊗ₘ s) ◁ braidUnitLunitIso.hom ≫ (lunitNat s).hom =
      (α_ _ _ _).hom ≫ braid (unitObj B) (unitObj B) ◁ (scalarLunitFst s).hom ≫ (α_ _ _ _).inv ≫
        braidUnitLunitIso.hom ▷ s := by
  rw [braidUnitLunitIso_scalar]
  simp

/-- **The local square of the sink swap**: the swap of the sinks at the sink `e ≫ s`, followed by the extraction of the scalar from the
second factor, is the extraction from the first factor followed by the swap at `e`, whiskered by `s`. -/
theorem sinkSwap_scalarTail (g : Y ⟶ unitObj B) (e : X ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) :
    (sinkSwap g (e ≫ s)).hom ≫ (sinkTailSnd g e s).hom =
      braid Y X ◁ (sinkTailFst e g s).hom ≫ (α_ (braid Y X) ((e ⊗ₘ g) ≫ lunit (unitObj B)) s).inv ≫
        (sinkSwap g e).hom ▷ s := by
  have hBN : (braidNat g (e ≫ s)).inv =
      braid Y X ◁ (compTensorRightId g e s).inv ≫ (squarePaste (braidNat g e) (braidNat (𝟙 (unitObj B)) s)).inv ≫
        (compTensorLeftId g e s).hom ▷ braid (unitObj B) (unitObj B) := by
    rw [← cancel_epi (braidNat g (e ≫ s)).hom, Iso.hom_inv_id, braidNat_compTensorLeftId_hom]
    simp
  have hx : (compTensorLeftId g e s).hom ▷ (braid (unitObj B) (unitObj B) ≫ lunit (unitObj B)) ≫
        (g ⊗ₘ (e ≫ s)) ◁ braidUnitLunitIso.hom ≫ (compTensorLeftId g e s).inv ▷ lunit (unitObj B) =
      ((g ⊗ₘ e) ≫ (𝟙 (unitObj B) ⊗ₘ s)) ◁ braidUnitLunitIso.hom := by
    rw [← whisker_exchange_assoc, hom_inv_whiskerRight, Category.comp_id]
  have hU := braidNat_inv_braidUnitLunitIso_scalar (B := B) s
  have hex : (braidNat g e).inv ▷ ((s ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B)) ≫
        ((g ⊗ₘ e) ≫ braid (unitObj B) (unitObj B)) ◁ (scalarLunitFst s).hom =
      (braid Y X ≫ (e ⊗ₘ g)) ◁ (scalarLunitFst s).hom ≫ (braidNat g e).inv ▷ (lunit (unitObj B) ≫ s) := by
    rw [whisker_exchange]
  simp only [sinkSwap, sinkTailSnd, sinkTailFst, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [hBN]
  simp only [squarePaste, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc,
    comp_whiskerRight]
  calc _ = 𝟙 _ ⊗≫ (braid Y X ◁ (compTensorRightId g e s).inv) ▷ lunit (unitObj B) ⊗≫
          (braidNat g e).inv ▷ (s ⊗ₘ 𝟙 (unitObj B)) ▷ lunit (unitObj B) ⊗≫
          ((g ⊗ₘ e) ◁ (braidNat (𝟙 (unitObj B)) s).inv) ▷ lunit (unitObj B) ⊗≫
          ((compTensorLeftId g e s).hom ▷ (braid (unitObj B) (unitObj B) ≫ lunit (unitObj B)) ≫
            (g ⊗ₘ (e ≫ s)) ◁ braidUnitLunitIso.hom ≫ (compTensorLeftId g e s).inv ▷ lunit (unitObj B)) ⊗≫
          (g ⊗ₘ e) ◁ (lunitNat s).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (braid Y X ◁ (compTensorRightId g e s).inv) ▷ lunit (unitObj B) ⊗≫
          (braidNat g e).inv ▷ (s ⊗ₘ 𝟙 (unitObj B)) ▷ lunit (unitObj B) ⊗≫
          (g ⊗ₘ e) ◁ ((braidNat (𝟙 (unitObj B)) s).inv ▷ lunit (unitObj B) ≫ (α_ _ _ _).hom ≫
            (𝟙 (unitObj B) ⊗ₘ s) ◁ braidUnitLunitIso.hom ≫ (lunitNat s).hom) ⊗≫ 𝟙 _ := by
        rw [hx]
        bicategory
    _ = 𝟙 _ ⊗≫ (braid Y X ◁ (compTensorRightId g e s).inv) ▷ lunit (unitObj B) ⊗≫
          ((braidNat g e).inv ▷ ((s ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B)) ≫
            ((g ⊗ₘ e) ≫ braid (unitObj B) (unitObj B)) ◁ (scalarLunitFst s).hom) ⊗≫
          ((g ⊗ₘ e) ◁ braidUnitLunitIso.hom) ▷ s ⊗≫ 𝟙 _ := by
        rw [hU]
        bicategory
    _ = _ := by
        rw [hex]
        bicategory

end Cattrace.BraidedMonoidalBicategory
