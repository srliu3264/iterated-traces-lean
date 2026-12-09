import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitBlockMergeComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitBlockMergeCompRight
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic

/-!
# A scalar tail on a sink, carried out of a pair of sinks: the generic cells and three local squares

For a scalar `s : I ⟶ I` (`I` the unit 0-cell) and two sinks `e : X ⟶ I`, `g : Y ⟶ I` of a monoidal bicategory, this module defines the
2-isomorphisms that take the tail `s` of the sink `e ≫ s` out of a tensor of the two sinks followed by a unitor, and proves three
squares of these cells with a unitor cell, a unit-block merge and the cell `υ_I`. Everything is typed over
`[MonoidalBicategoryWeak B]`, in the namespace `Cattrace.MonoidalBicategory`, for arbitrary 0-cells `X`, `Y` and arbitrary 1-cells into
`I`: no dual pair and no shadow word enters (typed and proved by SHEAF G4 hand N3, 2026-12-02).

Notation: `L_I = lunit I`, `R_I = runit I`, `U_X = 𝟙 X`, `υ_I : L_I ≅ R_I` the cell `unitorsAgreeIso`
(`Cattrace.Bicategory.Monoidal.UnitorsAgree`).

## The cells

* `scalarLunitFst s : (s ⊗ U_I) ≫ L_I ≅ L_I ≫ s` — `υ_I`, the pseudonaturality cell `runitNat s` of `R`, `υ_I⁻¹`;
  `scalarRunitSnd s : (U_I ⊗ s) ≫ R_I ≅ R_I ≫ s` — `υ_I⁻¹`, the pseudonaturality cell `lunitNat s` of `L`, `υ_I`.
* `sinkTailFst e g s : ((e ≫ s) ⊗ g) ≫ L_I ≅ ((e ⊗ g) ≫ L_I) ≫ s` — the tail of the FIRST sink: the inverse of the tensorator
  `compTensorRightId g e s` (`Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells`), then `scalarLunitFst s`;
  `sinkTailFstRunit e g s` — the same with `R_I` in the place of `L_I` (the second step is `runitNat s`);
  `sinkTailFstSplit e g s : ((U_X ⊗ g) ≫ ((e ≫ s) ⊗ U_I)) ≫ R_I ≅ (((U_X ⊗ g) ≫ (e ⊗ U_I)) ≫ R_I) ≫ s` — the same on the word in
  which the two sinks stand in two blocks: the inverse of the tensorator `tensorRightComp e s I`, then `runitNat s`.
* `sinkTailSnd g e s : (g ⊗ (e ≫ s)) ≫ L_I ≅ ((g ⊗ e) ≫ L_I) ≫ s` — the tail of the SECOND sink: the inverse of the tensorator
  `compTensorLeftId g e s` (the same landed module), then `lunitNat s`; `sinkTailSndRunit g e s` — the same with `R_I`, through
  `scalarRunitSnd s`.

## The three squares

Each says that a cell acting on the word at the sink `e ≫ s`, followed by the extraction of `s`, is the extraction of `s` followed by
the same cell at the sink `e`, whiskered by `s`. The declarations' docstrings call them (k18), (k19), (k20): they are the three squares
that the module `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.KappaOuter` uses at the cells of `κ` it numbers so.

* `runitNat_inv_sinkTailFstSplit` (k18) — the inverse of the pseudonaturality cell of `R` at the composite `e ≫ s`; by the landed
  `runitNat_comp_inv` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCells`).
* `unitBlockMerge_sinkTailFstRunit` (k19) — the unit-block merge `unitBlockMerge (e ≫ s) g`
  (`Cattrace.Bicategory.Monoidal.ShadowRearrangement`); by the landed `unitBlockMerge_comp_left`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitBlockMergeComp`) and one interchange.
* `unitorsAgreeInv_sinkTailFst` (k20) — `υ_I⁻¹` behind the two sinks; the `υ_I` at the head of `scalarLunitFst s` cancels it (one
  interchange).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- A scalar in the FIRST tensor factor leaves through `L_I`: `(s ⊗ U_I) ≫ L_I ≅ L_I ≫ s` — `υ_I : L_I ≅ R_I`, the pseudonaturality of
`R` at `s`, `υ_I⁻¹`. -/
def scalarLunitFst (s : unitObj B ⟶ unitObj B) :
    (s ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B) ≅ lunit (unitObj B) ≫ s :=
  whiskerLeftIso (s ⊗ₘ 𝟙 (unitObj B)) unitorsAgreeIso ≪≫ runitNat s ≪≫ whiskerRightIso unitorsAgreeIso.symm s

/-- A scalar in the SECOND tensor factor leaves through `R_I`: `(U_I ⊗ s) ≫ R_I ≅ R_I ≫ s` — `υ_I⁻¹`, the pseudonaturality of `L` at
`s`, `υ_I`. -/
def scalarRunitSnd (s : unitObj B ⟶ unitObj B) :
    (𝟙 (unitObj B) ⊗ₘ s) ≫ runit (unitObj B) ≅ runit (unitObj B) ≫ s :=
  whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ s) unitorsAgreeIso.symm ≪≫ lunitNat s ≪≫ whiskerRightIso unitorsAgreeIso s

variable {X Y : B}

/-- The scalar tail of the FIRST of two sinks, taken out through `L_I`: `((e ≫ s) ⊗ g) ≫ L_I ≅ ((e ⊗ g) ≫ L_I) ≫ s` — the tensorator
`compTensorRightId g e s`, then `scalarLunitFst s`. -/
def sinkTailFst (e : X ⟶ unitObj B) (g : Y ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) :
    ((e ≫ s) ⊗ₘ g) ≫ lunit (unitObj B) ≅ ((e ⊗ₘ g) ≫ lunit (unitObj B)) ≫ s :=
  whiskerRightIso (compTensorRightId g e s).symm (lunit (unitObj B)) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (e ⊗ₘ g) (scalarLunitFst s) ≪≫ (α_ _ _ _).symm

/-- The same through `R_I` (the word before `υ_I⁻¹`): `((e ≫ s) ⊗ g) ≫ R_I ≅ ((e ⊗ g) ≫ R_I) ≫ s`. -/
def sinkTailFstRunit (e : X ⟶ unitObj B) (g : Y ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) :
    ((e ≫ s) ⊗ₘ g) ≫ runit (unitObj B) ≅ ((e ⊗ₘ g) ≫ runit (unitObj B)) ≫ s :=
  whiskerRightIso (compTensorRightId g e s).symm (runit (unitObj B)) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (e ⊗ₘ g) (runitNat s) ≪≫ (α_ _ _ _).symm

/-- The same before the two blocks are merged: `((U_X ⊗ g) ≫ ((e ≫ s) ⊗ U_I)) ≫ R_I ≅ (((U_X ⊗ g) ≫ (e ⊗ U_I)) ≫ R_I) ≫ s` — the
tensorator `tensorRightComp e s I`, then the pseudonaturality of `R` at `s`. -/
def sinkTailFstSplit (e : X ⟶ unitObj B) (g : Y ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) :
    ((𝟙 X ⊗ₘ g) ≫ ((e ≫ s) ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B) ≅
      (((𝟙 X ⊗ₘ g) ≫ (e ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B)) ≫ s :=
  whiskerRightIso (whiskerLeftIso (𝟙 X ⊗ₘ g) (tensorRightComp e s (unitObj B)).symm) (runit (unitObj B)) ≪≫
    whiskerRightIso (α_ (𝟙 X ⊗ₘ g) (e ⊗ₘ 𝟙 (unitObj B)) (s ⊗ₘ 𝟙 (unitObj B))).symm (runit (unitObj B)) ≪≫
    α_ ((𝟙 X ⊗ₘ g) ≫ (e ⊗ₘ 𝟙 (unitObj B))) (s ⊗ₘ 𝟙 (unitObj B)) (runit (unitObj B)) ≪≫
    whiskerLeftIso ((𝟙 X ⊗ₘ g) ≫ (e ⊗ₘ 𝟙 (unitObj B))) (runitNat s) ≪≫
    (α_ ((𝟙 X ⊗ₘ g) ≫ (e ⊗ₘ 𝟙 (unitObj B))) (runit (unitObj B)) s).symm

/-- The scalar tail of the SECOND of two sinks, taken out through `L_I`: `(g ⊗ (e ≫ s)) ≫ L_I ≅ ((g ⊗ e) ≫ L_I) ≫ s` — the tensorator
`compTensorLeftId g e s`, then the pseudonaturality of `L` at `s`. -/
def sinkTailSnd (g : Y ⟶ unitObj B) (e : X ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) :
    (g ⊗ₘ (e ≫ s)) ≫ lunit (unitObj B) ≅ ((g ⊗ₘ e) ≫ lunit (unitObj B)) ≫ s :=
  whiskerRightIso (compTensorLeftId g e s).symm (lunit (unitObj B)) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (g ⊗ₘ e) (lunitNat s) ≪≫ (α_ _ _ _).symm

/-- The same through `R_I`: `(g ⊗ (e ≫ s)) ≫ R_I ≅ ((g ⊗ e) ≫ R_I) ≫ s`. -/
def sinkTailSndRunit (g : Y ⟶ unitObj B) (e : X ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) :
    (g ⊗ₘ (e ≫ s)) ≫ runit (unitObj B) ≅ ((g ⊗ₘ e) ≫ runit (unitObj B)) ≫ s :=
  whiskerRightIso (compTensorLeftId g e s).symm (runit (unitObj B)) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (g ⊗ₘ e) (scalarRunitSnd s) ≪≫ (α_ _ _ _).symm

/-! ### The three local squares (used by the ladder of `κ` at its outer sink) -/

/-- **(k20), local**: `υ_I⁻¹` behind the sinks passes the scalar tail — the `υ_I` of `scalarLunitFst` cancels it. -/
theorem unitorsAgreeInv_sinkTailFst (e : X ⟶ unitObj B) (g : Y ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) :
    ((e ≫ s) ⊗ₘ g) ◁ unitorsAgreeIso.inv ≫ (sinkTailFst e g s).hom =
      (sinkTailFstRunit e g s).hom ≫ ((e ⊗ₘ g) ◁ unitorsAgreeIso.inv) ▷ s := by
  simp only [sinkTailFst, sinkTailFstRunit, scalarLunitFst, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Category.assoc, whiskerLeft_comp]
  rw [whisker_exchange_assoc]
  simp [-unitorsAgreeIso_hom, -unitorsAgreeIso_inv]

/-- **(k19), local**: the unit-block merge at the sink with a scalar tail — `unitBlockMerge_comp_left`. -/
theorem unitBlockMerge_sinkTailFstRunit (e : X ⟶ unitObj B) (g : Y ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) :
    (unitBlockMerge (e ≫ s) g).hom ▷ runit (unitObj B) ≫ (sinkTailFstRunit e g s).hom =
      (sinkTailFstSplit e g s).hom ≫ ((unitBlockMerge e g).hom ▷ runit (unitObj B)) ▷ s := by
  rw [unitBlockMerge_comp_left]
  simp only [sinkTailFstRunit, sinkTailFstSplit, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc, comp_whiskerRight]
  rw [hom_inv_whiskerRight_assoc]
  have ex : (unitBlockMerge e g).hom ▷ (s ⊗ₘ 𝟙 (unitObj B)) ▷ runit (unitObj B) ≫
        (α_ (e ⊗ₘ g) (s ⊗ₘ 𝟙 (unitObj B)) (runit (unitObj B))).hom ≫
        (e ⊗ₘ g) ◁ (runitNat s).hom ≫ (α_ (e ⊗ₘ g) (runit (unitObj B)) s).inv =
      (α_ _ _ _).hom ≫ ((𝟙 X ⊗ₘ g) ≫ (e ⊗ₘ 𝟙 (unitObj B))) ◁ (runitNat s).hom ≫ (α_ _ _ _).inv ≫
        (unitBlockMerge e g).hom ▷ runit (unitObj B) ▷ s := by
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left]
  rw [ex]

/-- **(k18), local**: the pseudonaturality of `R` at the sink with a scalar tail — `runitNat_comp_inv`. -/
theorem runitNat_inv_sinkTailFstSplit (e : X ⟶ unitObj B) (g : Y ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) :
    (𝟙 X ⊗ₘ g) ◁ (runitNat (e ≫ s)).inv ≫ (α_ (𝟙 X ⊗ₘ g) ((e ≫ s) ⊗ₘ 𝟙 (unitObj B)) (runit (unitObj B))).inv ≫
        (sinkTailFstSplit e g s).hom =
      (𝟙 X ⊗ₘ g) ◁ (α_ (runit X) e s).inv ≫ (α_ (𝟙 X ⊗ₘ g) (runit X ≫ e) s).inv ≫
        ((𝟙 X ⊗ₘ g) ◁ (runitNat e).inv) ▷ s ≫ (α_ (𝟙 X ⊗ₘ g) (e ⊗ₘ 𝟙 (unitObj B)) (runit (unitObj B))).inv ▷ s := by
  rw [runitNat_comp_inv]
  simp [sinkTailFstSplit]

end Cattrace.MonoidalBicategory
