import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BraidCells
import Cattrace.Bicategory.Monoidal.BraidingLeftUnitor
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.ScalarBoxUnitCells
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotComp

/-!
# The swap of two sinks with a scalar tail on the OTHER sink: the generic braided cells

The swap `sinkSwap g e : b_{Y,X} ≫ (e ⊗ g) ≫ L_I ≅ (g ⊗ e) ≫ L_I` of
`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BraidCells` (the cell (s4), the fourth cell of the swap `σ` of the raw rearrangement,
for arbitrary sinks `g : Y ⟶ I`, `e : X ⟶ I`), with a scalar tail `s : I ⟶ I` on the sink `g`: the tail stands in the second tensor
factor before the braiding `b` and in the first one after it — the other way round than in the square `sinkSwap_scalarTail` of that
module. Typed over `[BraidedMonoidalBicategoryWeak B]`, in the namespace `Cattrace.BraidedMonoidalBicategory` (typed and proved by
SHEAF G4 hand N3, 2026-12-02).

* `braidUnitLunitIso_hom_eq_zeta` — the landed cell `braidUnitLunitIso : b_{I,I} ≫ L_I ≅ L_I`
  (`Cattrace.Bicategory.Monoidal.BraidingUnit`) followed by `υ_I = unitorsAgreeIso : L_I ≅ R_I` is the second unit cell
  `ζ_I = braidUnitZeta I : b_{I,I} ≫ L_I ⟶ R_I` of the braiding (`Cattrace.Bicategory.Monoidal.BraidingLeftUnitor`). Proof:
  `braidUnitLunitIso_hom_eq_weak` of `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BraidCells` and the landed
  `braidUnitZeta_eq_conj_weak` (`Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak`).
* `braidUnitLunitIso_scalarFst` — the unit square of `b_{I,I}` at a scalar in the FIRST factor: `braidUnitLunitIso` is compatible
  with the passage of `s`, which stands in the first factor before `b_{I,I}` (`scalarLunitFst s` of
  `Cattrace.Bicategory.Monoidal.ScalarBoxUnitCells`) and in the second factor after it (`lunitNat s`), through `braidNat s (𝟙 I)`.
  Proof: the landed modification axiom `braidUnitZeta_naturality` of `ζ` (`Cattrace.Bicategory.Monoidal.BraidingLeftUnitor`) at
  `f = s`. `braidNat_inv_braidUnitLunitIso_scalarFst` is the same square solved for the passage behind `b_{I,I}`. (In the twin
  `braidUnitLunitIso_scalar` of `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BraidCells` the scalar stands in the second factor and
  the proof uses the unit cell `u`.)
* `sinkSwap_scalarTailSnd g e s` — `sinkSwap (g ≫ s) e` followed by the extraction `sinkTailFst g e s` of the scalar from the first
  factor equals the extraction `sinkTailSnd e g s` from the second factor (behind `b_{Y,X}`) followed by `sinkSwap g e`, whiskered
  by `s`. Proof: the landed `braidNat_compTensorRightId_hom` (`braidNat` at a composite in its first slot;
  `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotComp`) and the unit square. The module
  `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.SigmaSnd` uses it at the cell (s4).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- The braiding–unit cell `braidUnitLunitIso : b_{I,I} ≫ L_I ≅ L_I`, followed by `υ_I : L_I ≅ R_I`, is the second unit cell
`ζ_I : b_{I,I} ≫ L_I ⟶ R_I` — `braidUnitZeta_eq_conj_weak`. -/
theorem braidUnitLunitIso_hom_eq_zeta :
    (braidUnitLunitIso (B := B)).hom ≫ (unitorsAgreeIso (B := B)).hom = braidUnitZeta (unitObj B) := by
  rw [braidUnitLunitIso_hom_eq_weak, braidUnitZeta_eq_conj_weak, Category.assoc]
  simp only [unitorsAgreeIso_hom]

/-- **The unit square of `b_{I,I}` at a scalar in the first factor**: `braidUnitLunitIso` is compatible with the passage of a scalar
`s` — in the first factor before `b_{I,I}` (`scalarLunitFst s`), in the second factor after it (`lunitNat s`), through
`braidNat s (𝟙 I)`. The modification axiom of `ζ` (`braidUnitZeta_naturality`) at `f = s`. -/
theorem braidUnitLunitIso_scalarFst (s : unitObj B ⟶ unitObj B) :
    (s ⊗ₘ 𝟙 (unitObj B)) ◁ braidUnitLunitIso.hom ≫ (scalarLunitFst s).hom =
      (α_ _ _ _).inv ≫ (braidNat s (𝟙 (unitObj B))).hom ▷ lunit (unitObj B) ≫ (α_ _ _ _).hom ≫
        braid (unitObj B) (unitObj B) ◁ (lunitNat s).hom ≫ (α_ _ _ _).inv ≫ braidUnitLunitIso.hom ▷ s := by
  have hZ := braidUnitLunitIso_hom_eq_zeta (B := B)
  have hN := braidUnitZeta_naturality (B := B) s
  simp only [scalarLunitFst, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  rw [← whiskerLeft_comp_assoc, hZ, reassoc_of% hN, ← hZ]
  simp only [compNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, comp_whiskerRight,
    Category.assoc, hom_inv_whiskerRight, Category.comp_id]

/-- The unit square, solved for the passage behind `b_{I,I}`. -/
theorem braidNat_inv_braidUnitLunitIso_scalarFst (s : unitObj B ⟶ unitObj B) :
    (braidNat s (𝟙 (unitObj B))).inv ▷ lunit (unitObj B) ≫ (α_ _ _ _).hom ≫
        (s ⊗ₘ 𝟙 (unitObj B)) ◁ braidUnitLunitIso.hom ≫ (scalarLunitFst s).hom =
      (α_ _ _ _).hom ≫ braid (unitObj B) (unitObj B) ◁ (lunitNat s).hom ≫ (α_ _ _ _).inv ≫
        braidUnitLunitIso.hom ▷ s := by
  rw [braidUnitLunitIso_scalarFst]
  simp

variable {X Y : B}

/-- **The local square of the σ-block at the second sink**: the swap of the sinks at the sink `g ≫ s`, followed by the extraction of
the scalar from the first factor, is the extraction from the second factor followed by the swap at `g`, whiskered by `s`. -/
theorem sinkSwap_scalarTailSnd (g : Y ⟶ unitObj B) (e : X ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) :
    (sinkSwap (g ≫ s) e).hom ≫ (sinkTailFst g e s).hom =
      braid Y X ◁ (sinkTailSnd e g s).hom ≫ (α_ (braid Y X) ((e ⊗ₘ g) ≫ lunit (unitObj B)) s).inv ≫
        (sinkSwap g e).hom ▷ s := by
  have hBN : (braidNat (g ≫ s) e).inv =
      braid Y X ◁ (compTensorLeftId e g s).inv ≫ (squarePaste (braidNat g e) (braidNat s (𝟙 (unitObj B)))).inv ≫
        (compTensorRightId e g s).hom ▷ braid (unitObj B) (unitObj B) := by
    rw [← cancel_epi (braidNat (g ≫ s) e).hom, Iso.hom_inv_id, braidNat_compTensorRightId_hom]
    simp
  have hx : (compTensorRightId e g s).hom ▷ (braid (unitObj B) (unitObj B) ≫ lunit (unitObj B)) ≫
        ((g ≫ s) ⊗ₘ e) ◁ braidUnitLunitIso.hom ≫ (compTensorRightId e g s).inv ▷ lunit (unitObj B) =
      ((g ⊗ₘ e) ≫ (s ⊗ₘ 𝟙 (unitObj B))) ◁ braidUnitLunitIso.hom := by
    rw [← whisker_exchange_assoc, hom_inv_whiskerRight, Category.comp_id]
  have hU := braidNat_inv_braidUnitLunitIso_scalarFst (B := B) s
  have hex : (braidNat g e).inv ▷ ((𝟙 (unitObj B) ⊗ₘ s) ≫ lunit (unitObj B)) ≫
        ((g ⊗ₘ e) ≫ braid (unitObj B) (unitObj B)) ◁ (lunitNat s).hom =
      (braid Y X ≫ (e ⊗ₘ g)) ◁ (lunitNat s).hom ≫ (braidNat g e).inv ▷ (lunit (unitObj B) ≫ s) := by
    rw [whisker_exchange]
  simp only [sinkSwap, sinkTailSnd, sinkTailFst, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [hBN]
  simp only [squarePaste, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc,
    comp_whiskerRight]
  calc _ = 𝟙 _ ⊗≫ (braid Y X ◁ (compTensorLeftId e g s).inv) ▷ lunit (unitObj B) ⊗≫
          (braidNat g e).inv ▷ (𝟙 (unitObj B) ⊗ₘ s) ▷ lunit (unitObj B) ⊗≫
          ((g ⊗ₘ e) ◁ (braidNat s (𝟙 (unitObj B))).inv) ▷ lunit (unitObj B) ⊗≫
          ((compTensorRightId e g s).hom ▷ (braid (unitObj B) (unitObj B) ≫ lunit (unitObj B)) ≫
            ((g ≫ s) ⊗ₘ e) ◁ braidUnitLunitIso.hom ≫ (compTensorRightId e g s).inv ▷ lunit (unitObj B)) ⊗≫
          (g ⊗ₘ e) ◁ (scalarLunitFst s).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (braid Y X ◁ (compTensorLeftId e g s).inv) ▷ lunit (unitObj B) ⊗≫
          (braidNat g e).inv ▷ (𝟙 (unitObj B) ⊗ₘ s) ▷ lunit (unitObj B) ⊗≫
          (g ⊗ₘ e) ◁ ((braidNat s (𝟙 (unitObj B))).inv ▷ lunit (unitObj B) ≫ (α_ _ _ _).hom ≫
            (s ⊗ₘ 𝟙 (unitObj B)) ◁ braidUnitLunitIso.hom ≫ (scalarLunitFst s).hom) ⊗≫ 𝟙 _ := by
        rw [hx]
        bicategory
    _ = 𝟙 _ ⊗≫ (braid Y X ◁ (compTensorLeftId e g s).inv) ▷ lunit (unitObj B) ⊗≫
          ((braidNat g e).inv ▷ ((𝟙 (unitObj B) ⊗ₘ s) ≫ lunit (unitObj B)) ≫
            ((g ⊗ₘ e) ≫ braid (unitObj B) (unitObj B)) ◁ (lunitNat s).hom) ⊗≫
          ((g ⊗ₘ e) ◁ braidUnitLunitIso.hom) ▷ s ⊗≫ 𝟙 _ := by
        rw [hU]
        bicategory
    _ = _ := by
        rw [hex]
        bicategory

end Cattrace.BraidedMonoidalBicategory
