import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerNatural
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink
import Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSnd
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6e5a
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPasting
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The lower word and its sink passenger: naturality and composition

Six theorems, each an instance of a formal lemma of this module or a one-step fact, proved, no `sorry` (proved by SHEAF G4 hand
RF2, 2026-12-02).

## In words

`I` is the unit 0-cell, `U_X` the identity 1-cell, `b` the braiding. `dR : ShadowEvents R` is a 0-cell `R' = dR.dual` with two
ARBITRARY 1-cells `C' = dR.coev : I ⟶ R ⊗ R'`, `E' = dR.ev : R' ⊗ R ⟶ I` (no duality relation is assumed). Its lower word at a box
`X : R ⟶ R` is `Sh(X) = C' ⊙ ((X ⊗ U_{R'}) ⊙ (b_{R,R'} ⊙ E'))`, and `dR.shMap θ` is the word on a 2-cell `θ` of the box
(`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerNatural`); `dR.withSink e'` is the same pair with another
sink (`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink`). The SINK PASSENGER
`dR.shPassSnk z X : Sh_{(C', (U_{R'} ⊗ z) ⊙ E')}(X) ≅ Sh_{(C', E')}(X ⊙ z)` carries a 1-cell `z : R ⟶ R` out of the sink, through the
crossing, into the box (`Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSnd`).

* `ShadowEvents.shMap_comp ξ ξ'` — the word on a composite of 2-cells of the box is the composite of the words.
* `ShadowEvents.shMap_sinkCell φ θ` — a 2-cell `φ` of the sink commutes with a 2-cell `θ` of the box.
* `ShadowEvents.shPassSnk_natural_box z θ` — the passenger is natural in the 2-cell of the box:
  `Sh(θ) ; shPassSnk(z, X') = shPassSnk(z, X) ; Sh(θ ▷ z)`.
* `ShadowEvents.shPassSnk_natural_passenger β X` — the passenger is natural in a 2-cell `β : z ⟶ z'` of the passenger:
  `(U_{R'} ⊗ β in the sink) ; shPassSnk(z', X) = shPassSnk(z, X) ; Sh(X ◁ β)`.
* `ShadowEvents.shPassSnk_natural_sink φ z X` — the passenger is natural in a 2-cell `φ` of the sink behind it.
* `ShadowEvents.shPassSnk_comp z₁ z₂ X` — the passenger at a composite `z₁ ⊙ z₂`, after the tensorator `tensorLeftComp R' z₁ z₂` in
  the sink, is the passenger `z₁`, then the passenger `z₂`, then `Sh` of the associator `a_{X,z₁,z₂}`.

## The proofs

Five formal lemmas over an arbitrary bicategory, one letter per cell (Mathlib only): `factor_exchange_behind_abs` (a 2-cell of a factor of a word
against a 2-cell of the factor behind it: one interchange), `shPassSnk_natural_box_abs`, `shPassSnk_natural_passenger_abs`, `shPassSnk_natural_sink_abs` (the passenger
square against a 2-cell of the box, of the passenger, of the sink) and `shPassSnk_comp_abs` (the passenger at a composite: one
interchange, and the merges cancel). Their hypotheses are closed by landed facts:

* the naturality of the tensorator of `− ⊗ U_{R'}`: `tensorRightComp_natural_left`, `tensorRightComp_natural_right`
  (`Cattrace.Bicategory.Monoidal.TensoratorCellsNatural`);
* the pseudonaturality cell of the braiding is natural in its 1-cells: `braidNat_natural_inv`
  (`Cattrace.Bicategory.Monoidal.BraidingNaturality`);
* the pseudonaturality cell of the braiding at a composite in its first variable is the pasting of the cells at the factors,
  between the tensorators: `braidNat_comp_id_weak` (`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6e5a`),
  with the pasting of squares `squarePaste` (`Cattrace.Bicategory.Monoidal.SlotRemovalSteps`);
* the slot `− ⊗ U_{R'}` on an associator: `tensorRight_map₂_associator`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPasting`).

## The class

The six theorems bind `SymmetricMonoidalBicategoryWeak` (the word holds the braiding 1-cell; of the braided structure the proofs
use the pseudonaturality of `b` only); the five formal lemmas hold in any bicategory. No syllepsis and no 2-cell of a duality
datum occur.

## Use

`Cattrace.Paper.UmbraSquareBWeak.Leaves.TargetPassengersTgt` uses `shMap_comp`, `shMap_sinkCell` and
`shPassSnk_natural_box`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

/-! ### Formal lemmas (any bicategory) -/

/-- A 2-cell `m` of a factor of a word against a 2-cell `W` of the factor behind it, under a left whiskering. -/
theorem factor_exchange_behind_abs {B' : Type u} [Bicategory.{w, v} B'] {i x x' j : B'} (c0 : i ⟶ x) {f f' : x ⟶ x'} (m : f ⟶ f')
    {u u' : x' ⟶ j} (W : u ⟶ u') :
    c0 ◁ (m ▷ u) ≫ c0 ◁ (f' ◁ W) = c0 ◁ (f ◁ W) ≫ c0 ◁ (m ▷ u') := by
  rw [← whiskerLeft_comp, ← whiskerLeft_comp, whisker_exchange]

/-- The passenger square in the box: a 2-cell `m` of the box against "the passenger `z` through `W`, then the merge `τ`", given the
naturality `hτ` of the merge. -/
theorem shPassSnk_natural_box_abs {B' : Type u} [Bicategory.{w, v} B'] {i x j : B'} (c0 : i ⟶ x) {f f' fz fz' z : x ⟶ x}
    {u v : x ⟶ j} (m : f ⟶ f') (W : u ⟶ z ≫ v) (τ : f ≫ z ⟶ fz) (τ' : f' ≫ z ⟶ fz') (mz : fz ⟶ fz')
    (hτ : m ▷ z ≫ τ' = τ ≫ mz) :
    c0 ◁ (m ▷ u) ≫ c0 ◁ (f' ◁ W ≫ (α_ f' z v).inv ≫ τ' ▷ v) =
      c0 ◁ (f ◁ W ≫ (α_ f z v).inv ≫ τ ▷ v) ≫ c0 ◁ (mz ▷ v) := by
  calc _ = c0 ◁ ((m ▷ u ≫ f' ◁ W) ≫ (α_ f' z v).inv ≫ τ' ▷ v) := by
        bicategory
    _ = c0 ◁ ((f ◁ W ≫ m ▷ (z ≫ v)) ≫ (α_ f' z v).inv ≫ τ' ▷ v) := by
        rw [whisker_exchange]
    _ = c0 ◁ (f ◁ W ≫ (α_ f z v).inv ≫ (m ▷ z ≫ τ') ▷ v) := by
        bicategory
    _ = _ := by
        rw [hτ]; bicategory

/-- The passenger square in the passenger: a 2-cell of the passenger (`lβ` behind the crossing, `rβ` before it, `mβ` in the merged
box), given the naturality `hbn` of the crossing cell and `hτ` of the merge. -/
theorem shPassSnk_natural_passenger_abs {B' : Type u} [Bicategory.{w, v} B'] {i x y j : B'} (c0 : i ⟶ x)
    {f z z' fz fz' : x ⟶ x} {lz lz' : y ⟶ y} {b : x ⟶ y} {e : y ⟶ j}
    (rβ : z ⟶ z') (lβ : lz ⟶ lz') (bn : z ≫ b ≅ b ≫ lz) (bn' : z' ≫ b ≅ b ≫ lz')
    (τ : f ≫ z ⟶ fz) (τ' : f ≫ z' ⟶ fz') (mβ : fz ⟶ fz')
    (hbn : b ◁ lβ ≫ bn'.inv = bn.inv ≫ rβ ▷ b) (hτ : f ◁ rβ ≫ τ' = τ ≫ mβ) :
    c0 ◁ (f ◁ (b ◁ (lβ ▷ e))) ≫
        c0 ◁ (f ◁ ((α_ b lz' e).inv ≫ bn'.inv ▷ e ≫ (α_ z' b e).hom) ≫ (α_ f z' (b ≫ e)).inv ≫ τ' ▷ (b ≫ e)) =
      c0 ◁ (f ◁ ((α_ b lz e).inv ≫ bn.inv ▷ e ≫ (α_ z b e).hom) ≫ (α_ f z (b ≫ e)).inv ≫ τ ▷ (b ≫ e)) ≫
        c0 ◁ (mβ ▷ (b ≫ e)) := by
  calc _ = 𝟙 _ ⊗≫ c0 ◁ (f ◁ ((b ◁ lβ ≫ bn'.inv) ▷ e)) ⊗≫ c0 ◁ (τ' ▷ (b ≫ e)) := by
        bicategory
    _ = 𝟙 _ ⊗≫ c0 ◁ (f ◁ (bn.inv ▷ e)) ⊗≫ c0 ◁ ((f ◁ rβ ≫ τ') ▷ (b ≫ e)) := by
        rw [hbn]; bicategory
    _ = _ := by
        rw [hτ]; bicategory

/-- The passenger square in the sink: a 2-cell `φ` of the sink behind the passenger passes the crossing cell `bni` and the merge `τ`
(two interchanges). -/
theorem shPassSnk_natural_sink_abs {B' : Type u} [Bicategory.{w, v} B'] {i x y j : B'} (c0 : i ⟶ x) {f z fz : x ⟶ x}
    {lz : y ⟶ y} {b : x ⟶ y} {e e' : y ⟶ j} (φ : e ⟶ e') (bni : b ≫ lz ⟶ z ≫ b) (τ : f ≫ z ⟶ fz) :
    c0 ◁ (f ◁ (b ◁ (lz ◁ φ))) ≫
        c0 ◁ (f ◁ ((α_ b lz e').inv ≫ bni ▷ e' ≫ (α_ z b e').hom) ≫ (α_ f z (b ≫ e')).inv ≫ τ ▷ (b ≫ e')) =
      c0 ◁ (f ◁ ((α_ b lz e).inv ≫ bni ▷ e ≫ (α_ z b e).hom) ≫ (α_ f z (b ≫ e)).inv ≫ τ ▷ (b ≫ e)) ≫
        c0 ◁ (fz ◁ (b ◁ φ)) := by
  calc _ = 𝟙 _ ⊗≫ c0 ◁ (f ◁ ((b ≫ lz) ◁ φ ≫ bni ▷ e')) ⊗≫ c0 ◁ (τ ▷ (b ≫ e')) := by
        bicategory
    _ = 𝟙 _ ⊗≫ c0 ◁ (f ◁ (bni ▷ e ≫ (z ≫ b) ◁ φ)) ⊗≫ c0 ◁ (τ ▷ (b ≫ e')) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ c0 ◁ (f ◁ (bni ▷ e)) ⊗≫ c0 ◁ ((f ≫ z) ◁ (b ◁ φ) ≫ τ ▷ (b ≫ e')) := by
        bicategory
    _ = 𝟙 _ ⊗≫ c0 ◁ (f ◁ (bni ▷ e)) ⊗≫ c0 ◁ (τ ▷ (b ≫ e) ≫ fz ◁ (b ◁ φ)) := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- The passenger at a composite: with the crossing cell at the composite `z12` the pasting of the crossing cells at `z1` and `z2`
between the two tensorators (`hbn`) and the associativity of the merge (`hassoc`), "the tensorator `tl` in the sink, then the passenger
`z12`" is "the passenger `z1`, the passenger `z2`, the box associator `mα`". One interchange; `tl`, `τ1`, `τ2` cancel. -/
theorem shPassSnk_comp_abs {B' : Type u} [Bicategory.{w, v} B'] {i x y j : B'} (c0 : i ⟶ x)
    {f z1 z2 z12 fz1 fz12 f_z12 : x ⟶ x} {l1 l2 l12 : y ⟶ y} {b : x ⟶ y} {e : y ⟶ j}
    (bn1 : z1 ≫ b ≅ b ≫ l1) (bn2 : z2 ≫ b ≅ b ≫ l2) (bn12 : z12 ≫ b ≅ b ≫ l12)
    (tr : z1 ≫ z2 ≅ z12) (tl : l1 ≫ l2 ≅ l12) (τ1 : f ≫ z1 ≅ fz1) (τ2 : fz1 ≫ z2 ≅ fz12) (τ3 : f ≫ z12 ≅ f_z12)
    (mα : fz12 ⟶ f_z12)
    (hbn : bn12.inv = b ◁ tl.inv ≫ (α_ b l1 l2).inv ≫ bn1.inv ▷ l2 ≫ (α_ z1 b l2).hom ≫ z1 ◁ bn2.inv ≫
      (α_ z1 z2 b).inv ≫ tr.hom ▷ b)
    (hassoc : mα = τ2.inv ≫ τ1.inv ▷ z2 ≫ (α_ f z1 z2).hom ≫ f ◁ tr.hom ≫ τ3.hom) :
    c0 ◁ (f ◁ (b ◁ ((α_ l1 l2 e).inv ≫ tl.hom ▷ e))) ≫
        c0 ◁ (f ◁ ((α_ b l12 e).inv ≫ bn12.inv ▷ e ≫ (α_ z12 b e).hom) ≫ (α_ f z12 (b ≫ e)).inv ≫
          τ3.hom ▷ (b ≫ e)) =
      c0 ◁ (f ◁ ((α_ b l1 (l2 ≫ e)).inv ≫ bn1.inv ▷ (l2 ≫ e) ≫ (α_ z1 b (l2 ≫ e)).hom) ≫
          (α_ f z1 (b ≫ (l2 ≫ e))).inv ≫ τ1.hom ▷ (b ≫ (l2 ≫ e))) ≫
        c0 ◁ (fz1 ◁ ((α_ b l2 e).inv ≫ bn2.inv ▷ e ≫ (α_ z2 b e).hom) ≫ (α_ fz1 z2 (b ≫ e)).inv ≫
          τ2.hom ▷ (b ≫ e)) ≫
        c0 ◁ (mα ▷ (b ≫ e)) := by
  subst hassoc
  have hN : c0 ◁ (f ◁ ((α_ b l1 (l2 ≫ e)).inv ≫ bn1.inv ▷ (l2 ≫ e) ≫ (α_ z1 b (l2 ≫ e)).hom) ≫
          (α_ f z1 (b ≫ (l2 ≫ e))).inv ≫ τ1.hom ▷ (b ≫ (l2 ≫ e))) ≫
        c0 ◁ (fz1 ◁ ((α_ b l2 e).inv ≫ bn2.inv ▷ e ≫ (α_ z2 b e).hom) ≫ (α_ fz1 z2 (b ≫ e)).inv ≫
          τ2.hom ▷ (b ≫ e)) ≫
        c0 ◁ ((τ2.inv ≫ τ1.inv ▷ z2 ≫ (α_ f z1 z2).hom ≫ f ◁ tr.hom ≫ τ3.hom) ▷ (b ≫ e)) =
      𝟙 _ ⊗≫ c0 ◁ (f ◁ (bn1.inv ▷ (l2 ≫ e))) ⊗≫ c0 ◁ (f ◁ (z1 ◁ (bn2.inv ▷ e))) ⊗≫
        c0 ◁ (f ◁ (tr.hom ▷ (b ≫ e))) ⊗≫ c0 ◁ (τ3.hom ▷ (b ≫ e)) := by
    calc _ = 𝟙 _ ⊗≫ c0 ◁ (f ◁ (bn1.inv ▷ (l2 ≫ e))) ⊗≫
            c0 ◁ (τ1.hom ▷ (b ≫ (l2 ≫ e)) ≫
              fz1 ◁ ((α_ b l2 e).inv ≫ bn2.inv ▷ e ≫ (α_ z2 b e).hom)) ⊗≫
            c0 ◁ ((τ2.hom ≫ τ2.inv) ▷ (b ≫ e)) ⊗≫ c0 ◁ (τ1.inv ▷ (z2 ≫ (b ≫ e))) ⊗≫
            c0 ◁ (f ◁ (tr.hom ▷ (b ≫ e))) ⊗≫ c0 ◁ (τ3.hom ▷ (b ≫ e)) := by
          bicategory
      _ = 𝟙 _ ⊗≫ c0 ◁ (f ◁ (bn1.inv ▷ (l2 ≫ e))) ⊗≫
            c0 ◁ ((f ≫ z1) ◁ ((α_ b l2 e).inv ≫ bn2.inv ▷ e ≫ (α_ z2 b e).hom) ≫
              τ1.hom ▷ (z2 ≫ (b ≫ e))) ⊗≫
            c0 ◁ (𝟙 _ ▷ (b ≫ e)) ⊗≫ c0 ◁ (τ1.inv ▷ (z2 ≫ (b ≫ e))) ⊗≫
            c0 ◁ (f ◁ (tr.hom ▷ (b ≫ e))) ⊗≫ c0 ◁ (τ3.hom ▷ (b ≫ e)) := by
          rw [← whisker_exchange, Iso.hom_inv_id]
      _ = 𝟙 _ ⊗≫ c0 ◁ (f ◁ (bn1.inv ▷ (l2 ≫ e))) ⊗≫
            c0 ◁ ((f ≫ z1) ◁ ((α_ b l2 e).inv ≫ bn2.inv ▷ e ≫ (α_ z2 b e).hom)) ⊗≫
            c0 ◁ ((τ1.hom ≫ τ1.inv) ▷ (z2 ≫ (b ≫ e))) ⊗≫
            c0 ◁ (f ◁ (tr.hom ▷ (b ≫ e))) ⊗≫ c0 ◁ (τ3.hom ▷ (b ≫ e)) := by
          bicategory
      _ = _ := by
          rw [Iso.hom_inv_id]; bicategory
  rw [hN, hbn]
  calc _ = 𝟙 _ ⊗≫ c0 ◁ (f ◁ (b ◁ ((tl.hom ≫ tl.inv) ▷ e))) ⊗≫ c0 ◁ (f ◁ (bn1.inv ▷ (l2 ≫ e))) ⊗≫
          c0 ◁ (f ◁ (z1 ◁ (bn2.inv ▷ e))) ⊗≫ c0 ◁ (f ◁ (tr.hom ▷ (b ≫ e))) ⊗≫ c0 ◁ (τ3.hom ▷ (b ≫ e)) := by
        bicategory
    _ = _ := by
        rw [Iso.hom_inv_id]; bicategory

namespace ShadowEvents

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R : B} (dR : ShadowEvents R)

/-- The closed word on a composite of 2-cells of the box. -/
theorem shMap_comp {X Y Z : R ⟶ R} (ξ : X ⟶ Y) (ξ' : Y ⟶ Z) :
    dR.shMap (ξ ≫ ξ') = dR.shMap ξ ≫ dR.shMap ξ' := by
  have e : (ξ ≫ ξ') ×ₘ 𝟙 (𝟙 dR.dual) = (ξ ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (ξ' ×ₘ 𝟙 (𝟙 dR.dual)) :=
    Prod.ext (by simp) (by simp)
  simp only [shMap]
  rw [e, PrelaxFunctor.map₂_comp, comp_whiskerRight, whiskerLeft_comp]

/-- **A 2-cell of the closure sink commutes with a 2-cell of the box**: `Sh_{(C', E')}(θ) ; (φ at the sink, box X') =
(φ at the sink, box X) ; Sh_{(C', e')}(θ)`. One interchange. -/
theorem shMap_sinkCell {e' : dR.dual ⊗ R ⟶ unitObj B} (φ : dR.ev ⟶ e') {X X' : R ⟶ R} (θ : X ⟶ X') :
    dR.shMap θ ≫ dR.coev ◁ ((X' ⊗ₘ 𝟙 dR.dual) ◁ (braid R dR.dual ◁ φ)) =
      dR.coev ◁ ((X ⊗ₘ 𝟙 dR.dual) ◁ (braid R dR.dual ◁ φ)) ≫ (dR.withSink e').shMap θ := by
  simp only [shMap]
  exact factor_exchange_behind_abs dR.coev _ _

/-- **The sink passenger is natural in the 2-cell of the box**: `Sh_{(C', (U ⊗ z) ⊙ E')}(θ) ; shPassSnk(z, X') =
shPassSnk(z, X) ; Sh_{(C', E')}(θ ▷ z)`. Steps: one interchange, `tensorRightComp_natural_left`. -/
theorem shPassSnk_natural_box (z : R ⟶ R) {X X' : R ⟶ R} (θ : X ⟶ X') :
    (dR.withSink ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)).shMap θ ≫ (dR.shPassSnk z X').hom =
      (dR.shPassSnk z X).hom ≫ dR.shMap (θ ▷ z) := by
  simp only [shPassSnk, shMap, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  exact shPassSnk_natural_box_abs dR.coev _ _ _ _ _ (tensorRightComp_natural_left θ z dR.dual)

/-- **The sink passenger is natural in the 2-cell of the passenger**: `(U ⊗ β in the sink) ; shPassSnk(z', X) =
shPassSnk(z, X) ; Sh_{(C', E')}(X ◁ β)`. Steps: `braidNat_natural_inv β 1`, `tensorRightComp_natural_right`. -/
theorem shPassSnk_natural_passenger {z z' : R ⟶ R} (β : z ⟶ z') (X : R ⟶ R) :
    dR.coev ◁ ((X ⊗ₘ 𝟙 dR.dual) ◁ (braid R dR.dual ◁
        ((tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ β) ▷ dR.ev))) ≫ (dR.shPassSnk z' X).hom =
      (dR.shPassSnk z X).hom ≫ dR.shMap (X ◁ β) := by
  simp only [shPassSnk, shMap, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  exact shPassSnk_natural_passenger_abs dR.coev _ _ (braidNat z (𝟙 dR.dual)) (braidNat z' (𝟙 dR.dual)) _ _ _
    (braidNat_natural_inv β (𝟙 (𝟙 dR.dual))) (tensorRightComp_natural_right X β dR.dual)

/-- **The sink passenger is natural in the 2-cell of the sink behind it**: `((U ⊗ z) ◁ φ at the sink, box X) ; shPassSnk_{e'}(z, X) =
shPassSnk_{E'}(z, X) ; (φ at the sink, box X ⊙ z)`. Two interchanges. -/
theorem shPassSnk_natural_sink {e' : dR.dual ⊗ R ⟶ unitObj B} (φ : dR.ev ⟶ e') (z X : R ⟶ R) :
    dR.coev ◁ ((X ⊗ₘ 𝟙 dR.dual) ◁ (braid R dR.dual ◁ ((𝟙 dR.dual ⊗ₘ z) ◁ φ))) ≫
        ((dR.withSink e').shPassSnk z X).hom =
      (dR.shPassSnk z X).hom ≫ dR.coev ◁ (((X ≫ z) ⊗ₘ 𝟙 dR.dual) ◁ (braid R dR.dual ◁ φ)) := by
  simp only [shPassSnk, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  exact shPassSnk_natural_sink_abs dR.coev φ _ _

/-- **The sink passenger at a composite**: `(the tensorator of U_{R'} ⊗ − in the sink) ; shPassSnk(z₁ ⊙ z₂, X) =
shPassSnk_{(U ⊗ z₂) ⊙ E'}(z₁, X) ; shPassSnk(z₂, X ⊙ z₁) ; Sh(a_{X,z₁,z₂})`. Steps: `braidNat_comp_id_weak` (the crossing cell at a
composite is the pasting of the crossing cells between the tensorators), `tensorRight_map₂_associator`, one interchange.
-/
theorem shPassSnk_comp (z₁ z₂ X : R ⟶ R) :
    dR.coev ◁ ((X ⊗ₘ 𝟙 dR.dual) ◁ (braid R dR.dual ◁
        ((α_ (𝟙 dR.dual ⊗ₘ z₁) (𝟙 dR.dual ⊗ₘ z₂) dR.ev).inv ≫ (tensorLeftComp dR.dual z₁ z₂).hom ▷ dR.ev))) ≫
        (dR.shPassSnk (z₁ ≫ z₂) X).hom =
      ((dR.withSink ((𝟙 dR.dual ⊗ₘ z₂) ≫ dR.ev)).shPassSnk z₁ X).hom ≫ (dR.shPassSnk z₂ (X ≫ z₁)).hom ≫
        dR.shMap (α_ X z₁ z₂).hom := by
  have hbn : (braidNat (z₁ ≫ z₂) (𝟙 dR.dual)).inv =
      braid R dR.dual ◁ (tensorLeftComp dR.dual z₁ z₂).inv ≫ (α_ _ _ _).inv ≫
        (braidNat z₁ (𝟙 dR.dual)).inv ▷ (𝟙 dR.dual ⊗ₘ z₂) ≫ (α_ _ _ _).hom ≫
        (z₁ ⊗ₘ 𝟙 dR.dual) ◁ (braidNat z₂ (𝟙 dR.dual)).inv ≫ (α_ _ _ _).inv ≫
        (tensorRightComp z₁ z₂ dR.dual).hom ▷ braid R dR.dual := by
    rw [Cattrace.BraidedMonoidalBicategory.braidNat_comp_id_weak]
    simp only [Cattrace.MonoidalBicategory.squarePaste, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv,
      whiskerLeftIso_inv, Category.assoc]
  simp only [shPassSnk, shMap, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  exact shPassSnk_comp_abs dR.coev (braidNat z₁ (𝟙 dR.dual)) (braidNat z₂ (𝟙 dR.dual)) (braidNat (z₁ ≫ z₂) (𝟙 dR.dual))
    (tensorRightComp z₁ z₂ dR.dual) (tensorLeftComp dR.dual z₁ z₂) (tensorRightComp X z₁ dR.dual)
    (tensorRightComp (X ≫ z₁) z₂ dR.dual) (tensorRightComp X (z₁ ≫ z₂) dR.dual) _ hbn
    (tensorRight_map₂_associator X z₁ z₂ dR.dual)

end ShadowEvents

end Cattrace
