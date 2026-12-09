import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxCells
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6e5a
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPasting
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPastingLeft
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerInnerSinkCells
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The square of the braid-pass cell (k14) at the inner sink with a scalar tail

`scalarOutBraidSquare : ScalarOutBraidSquare W A a g x s` — the proposition of
`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxCells`, proved. The cell (k14) `= braidPassCell a (U_A ⊗ x) R_A W` (namespace
`ShadowEvents`; `Cattrace.Bicategory.Monoidal.ShadowEvents.LowerInnerSinkCells`) carries the three factors
`(a ⊗ U_W)((U_A ⊗ x) ⊗ U_W)(R_A ⊗ U_W)` across the braiding `b_{A,W}` by the pseudonaturality cell of `b` at
`(a ≫ (U_A ⊗ x) ≫ R_A, U_W)`. At the sink `x ≫ s` with a scalar tail `s : I ⟶ I` the scalar is read as the scalar box `[s]` behind
`R_A` (`toBox A x s`), and the square says: (k14) at `x ≫ s` followed by the carrier `scalarOutTensorLeft` equals the carrier
`scalarOutBraid` followed by (k14) at `x`, whiskered by `s` (typed and proved by SHEAF G4 hand N3B, 2026-12-02). (k14) is the
fourteenth of the twenty cells of `κ` that the ladder of `κ` at its inner sink (a later module of this family) follows.

* `tensorRightComp₃_toBoxR` — the triple tensorator of `− ⊗ U_W` against `toBoxR`: the naturality of the tensorator at the 2-cell
  `toBox` and the landed associator law `tensorRight_map₂_associator_inv`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPasting`).
* `tensorLeftComp₃_inv_toBoxL` — its twin for `U_W ⊗ −`: the landed `DualPair.tensorLeftComp_inv_natural_right`
  (`Cattrace.Bicategory.Monoidal.DualPairHomEquiv`) and `tensorLeft_map₂_associator_inv`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPastingLeft`).
* `braidPassCell_toBox` — the square without the sink `g`: the pseudonaturality cell of `b` at `(a ≫ (U_A ⊗ (x ≫ s)) ≫ R_A, U_W)`,
  followed by `toBoxL`, is `toBoxR`, the pseudonaturality cell `braidNat [s] (𝟙 W)` and the pseudonaturality cell at
  `(a ≫ (U_A ⊗ x) ≫ R_A, U_W)`. Proof: the landed `braidNat_natural` (`Cattrace.Bicategory.Monoidal.BraidingNaturality`) at the
  2-cell `a ◁ toBox`, the landed `braidNat_comp_id_weak` (`braidNat` at a composite in its first slot;
  `Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6e5a`), the two tensorator lemmas, one interchange.
* `scalarOutBraidSquare` — `braidPassCell_toBox` whiskered by the sink `g`, and one interchange with the exit `boxExitL`, which
  the two carriers have in common.

Classes: the two tensorator lemmas are typed over `[MonoidalBicategoryWeak B]` in the namespace `Cattrace.MonoidalBicategory`;
`braidPassCell_toBox` and `scalarOutBraidSquare` over `[SymmetricMonoidalBicategoryWeak B]` in the namespace
`Cattrace.BraidedMonoidalBicategory`. Arbitrary 0-cells and 1-cells `a : X₀ ⟶ A ⊗ Y`, `g : W ⊗ A ⟶ I`, `x : Y ⟶ I`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.ScalarBox

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] {X₀ Y : B}

/-- The triple tensorator of `− ⊗ U_W` at the scalar-tailed middle factor, followed by `(a ◁ toBox) ⊗ U_W` and the split of the box, is
`toBoxR` behind `a ⊗ U_W` followed by the triple tensorator at the bare middle factor. -/
theorem tensorRightComp₃_toBoxR (W A : B) (a : X₀ ⟶ A ⊗ Y) (x : Y ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) :
    (tensorRightComp₃ a (𝟙 A ⊗ₘ (x ≫ s)) (runit A) W).hom ≫
        (tensorFun B).map₂ ((a ◁ (toBox A x s).hom ≫ (α_ a ((𝟙 A ⊗ₘ x) ≫ runit A) (scalarBox s)).inv) ×ₘ 𝟙 (𝟙 W)) ≫
        (tensorRightComp (a ≫ (𝟙 A ⊗ₘ x) ≫ runit A) (scalarBox s) W).inv =
      (a ⊗ₘ 𝟙 W) ◁ (toBoxR W A x s).hom ≫
        (α_ (a ⊗ₘ 𝟙 W) (((𝟙 A ⊗ₘ x) ⊗ₘ 𝟙 W) ≫ (runit A ⊗ₘ 𝟙 W)) (scalarBox s ⊗ₘ 𝟙 W)).inv ≫
        (tensorRightComp₃ a (𝟙 A ⊗ₘ x) (runit A) W).hom ▷ (scalarBox s ⊗ₘ 𝟙 W) := by
  simp only [toBoxR, tensorRightComp₃, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [← map₂_mkHom_comp_id_assoc, tensorRight_map₂_associator_inv, ← tensorRightComp_natural_right_assoc]
  simp

/-- The twin of `tensorRightComp₃_toBoxR` for `U_W ⊗ −`: the split of the triple tensorator at the scalar-tailed middle factor, followed
by `toBoxL` behind `U_W ⊗ a`, is `U_W ⊗ (a ◁ toBox)`, the split of the box and the split at the bare middle factor. -/
theorem tensorLeftComp₃_inv_toBoxL (W A : B) (a : X₀ ⟶ A ⊗ Y) (x : Y ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) :
    (tensorLeftComp₃ W a (𝟙 A ⊗ₘ (x ≫ s)) (runit A)).inv ≫ (𝟙 W ⊗ₘ a) ◁ (toBoxL W A x s).hom =
      (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (a ◁ (toBox A x s).hom ≫ (α_ a ((𝟙 A ⊗ₘ x) ≫ runit A) (scalarBox s)).inv)) ≫
        (tensorLeftComp W (a ≫ (𝟙 A ⊗ₘ x) ≫ runit A) (scalarBox s)).inv ≫
        (tensorLeftComp₃ W a (𝟙 A ⊗ₘ x) (runit A)).inv ▷ (𝟙 W ⊗ₘ scalarBox s) ≫
        (α_ (𝟙 W ⊗ₘ a) ((𝟙 W ⊗ₘ (𝟙 A ⊗ₘ x)) ≫ (𝟙 W ⊗ₘ runit A)) (𝟙 W ⊗ₘ scalarBox s)).hom := by
  have hnat := DualPair.tensorLeftComp_inv_natural_right W a (toBox A x s).hom
  simp only [toBoxL, tensorLeftComp₃, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [← map₂_id_mkHom_comp_assoc, tensorLeft_map₂_associator_inv]
  simp only [Category.assoc]
  rw [reassoc_of% hnat]
  simp

end Cattrace.MonoidalBicategory

namespace Cattrace.BraidedMonoidalBicategory

open Cattrace.ScalarBox MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {X₀ Y : B}

/-- **(k14) at a scalar-tailed middle factor, without the sink**: the pseudonaturality cell of `b` at `(a ⊙ (U_A ⊗ (x ≫ s)) ⊙ R_A, U_W)`,
followed by `toBoxL`, is `toBoxR`, the pseudonaturality cell of `b` at `([s], U_W)` and the pseudonaturality cell at
`(a ⊙ (U_A ⊗ x) ⊙ R_A, U_W)`. -/
theorem braidPassCell_toBox (W A : B) (a : X₀ ⟶ A ⊗ Y) (x : Y ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) :
    (ShadowEvents.braidPassCell a (𝟙 A ⊗ₘ (x ≫ s)) (runit A) W).hom ≫
        (α_ (braid X₀ W) (𝟙 W ⊗ₘ a) ((𝟙 W ⊗ₘ (𝟙 A ⊗ₘ (x ≫ s))) ≫ (𝟙 W ⊗ₘ runit A))).inv ≫
        (braid X₀ W ≫ (𝟙 W ⊗ₘ a)) ◁ (toBoxL W A x s).hom =
      𝟙 _ ⊗≫ (a ⊗ₘ 𝟙 W) ◁ (toBoxR W A x s).hom ▷ braid A W ⊗≫
        ((a ⊗ₘ 𝟙 W) ≫ ((𝟙 A ⊗ₘ x) ⊗ₘ 𝟙 W) ≫ (runit A ⊗ₘ 𝟙 W)) ◁ (braidNat (scalarBox (X := A) s) (𝟙 W)).hom ⊗≫
        (ShadowEvents.braidPassCell a (𝟙 A ⊗ₘ x) (runit A) W).hom ▷ (𝟙 W ⊗ₘ scalarBox (X := A) s) ⊗≫ 𝟙 _ := by
  have hL := tensorLeftComp₃_inv_toBoxL W A a x s
  have hR := tensorRightComp₃_toBoxR W A a x s
  have hnat := braidNat_natural (a ◁ (toBox A x s).hom ≫ (α_ a ((𝟙 A ⊗ₘ x) ≫ runit A) (scalarBox s)).inv) (𝟙 (𝟙 W))
  have hBN : (braidNat ((a ≫ (𝟙 A ⊗ₘ x) ≫ runit A) ≫ scalarBox s) (𝟙 W)).hom =
      (tensorRightComp (a ≫ (𝟙 A ⊗ₘ x) ≫ runit A) (scalarBox s) W).inv ▷ braid A W ≫ (α_ _ _ _).hom ≫
        ((a ≫ (𝟙 A ⊗ₘ x) ≫ runit A) ⊗ₘ 𝟙 W) ◁ (braidNat (scalarBox (X := A) s) (𝟙 W)).hom ≫ (α_ _ _ _).inv ≫
        (braidNat (a ≫ (𝟙 A ⊗ₘ x) ≫ runit A) (𝟙 W)).hom ▷ (𝟙 W ⊗ₘ scalarBox s) ≫ (α_ _ _ _).hom ≫
        braid X₀ W ◁ (tensorLeftComp W (a ≫ (𝟙 A ⊗ₘ x) ≫ runit A) (scalarBox s)).hom := by
    rw [braidNat_comp_id_weak]
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, squarePaste_hom, Category.assoc]
  have hex : (tensorRightComp₃ a (𝟙 A ⊗ₘ x) (runit A) W).hom ▷ ((scalarBox (X := A) s ⊗ₘ 𝟙 W) ≫ braid A W) ≫
        ((a ≫ (𝟙 A ⊗ₘ x) ≫ runit A) ⊗ₘ 𝟙 W) ◁ (braidNat (scalarBox (X := A) s) (𝟙 W)).hom =
      ((a ⊗ₘ 𝟙 W) ≫ ((𝟙 A ⊗ₘ x) ⊗ₘ 𝟙 W) ≫ (runit A ⊗ₘ 𝟙 W)) ◁ (braidNat (scalarBox (X := A) s) (𝟙 W)).hom ≫
        (tensorRightComp₃ a (𝟙 A ⊗ₘ x) (runit A) W).hom ▷ (braid A W ≫ (𝟙 W ⊗ₘ scalarBox s)) := by
    rw [whisker_exchange]
  have hcan : (tensorLeftComp W (a ≫ (𝟙 A ⊗ₘ x) ≫ runit A) (scalarBox (X := A) s)).hom ≫
      (tensorLeftComp W (a ≫ (𝟙 A ⊗ₘ x) ≫ runit A) (scalarBox s)).inv = 𝟙 _ := Iso.hom_inv_id _
  rw [ShadowEvents.braidPassCell_hom, ShadowEvents.braidPassCell_hom]
  calc _ = 𝟙 _ ⊗≫ (tensorRightComp₃ a (𝟙 A ⊗ₘ (x ≫ s)) (runit A) W).hom ▷ braid A W ⊗≫
          (braidNat (a ≫ (𝟙 A ⊗ₘ (x ≫ s)) ≫ runit A) (𝟙 W)).hom ⊗≫
          braid X₀ W ◁ ((tensorLeftComp₃ W a (𝟙 A ⊗ₘ (x ≫ s)) (runit A)).inv ≫ (𝟙 W ⊗ₘ a) ◁ (toBoxL W A x s).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (tensorRightComp₃ a (𝟙 A ⊗ₘ (x ≫ s)) (runit A) W).hom ▷ braid A W ⊗≫
          (braidNat (a ≫ (𝟙 A ⊗ₘ (x ≫ s)) ≫ runit A) (𝟙 W)).hom ⊗≫
          braid X₀ W ◁ ((tensorFun B).map₂
              (𝟙 (𝟙 W) ×ₘ (a ◁ (toBox A x s).hom ≫ (α_ a ((𝟙 A ⊗ₘ x) ≫ runit A) (scalarBox s)).inv)) ≫
            (tensorLeftComp W (a ≫ (𝟙 A ⊗ₘ x) ≫ runit A) (scalarBox s)).inv ≫
            (tensorLeftComp₃ W a (𝟙 A ⊗ₘ x) (runit A)).inv ▷ (𝟙 W ⊗ₘ scalarBox s) ≫
            (α_ (𝟙 W ⊗ₘ a) ((𝟙 W ⊗ₘ (𝟙 A ⊗ₘ x)) ≫ (𝟙 W ⊗ₘ runit A)) (𝟙 W ⊗ₘ scalarBox s)).hom) ⊗≫ 𝟙 _ := by
        rw [hL]
    _ = 𝟙 _ ⊗≫ (tensorRightComp₃ a (𝟙 A ⊗ₘ (x ≫ s)) (runit A) W).hom ▷ braid A W ⊗≫
          ((braidNat (a ≫ (𝟙 A ⊗ₘ (x ≫ s)) ≫ runit A) (𝟙 W)).hom ≫
            braid X₀ W ◁ (tensorFun B).map₂
              (𝟙 (𝟙 W) ×ₘ (a ◁ (toBox A x s).hom ≫ (α_ a ((𝟙 A ⊗ₘ x) ≫ runit A) (scalarBox s)).inv))) ⊗≫
          braid X₀ W ◁ (tensorLeftComp W (a ≫ (𝟙 A ⊗ₘ x) ≫ runit A) (scalarBox s)).inv ⊗≫
          braid X₀ W ◁ (tensorLeftComp₃ W a (𝟙 A ⊗ₘ x) (runit A)).inv ▷ (𝟙 W ⊗ₘ scalarBox s) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (tensorRightComp₃ a (𝟙 A ⊗ₘ (x ≫ s)) (runit A) W).hom ▷ braid A W ⊗≫
          ((tensorFun B).map₂
              ((a ◁ (toBox A x s).hom ≫ (α_ a ((𝟙 A ⊗ₘ x) ≫ runit A) (scalarBox s)).inv) ×ₘ 𝟙 (𝟙 W)) ▷ braid A W ≫
            (braidNat ((a ≫ (𝟙 A ⊗ₘ x) ≫ runit A) ≫ scalarBox s) (𝟙 W)).hom) ⊗≫
          braid X₀ W ◁ (tensorLeftComp W (a ≫ (𝟙 A ⊗ₘ x) ≫ runit A) (scalarBox s)).inv ⊗≫
          braid X₀ W ◁ (tensorLeftComp₃ W a (𝟙 A ⊗ₘ x) (runit A)).inv ▷ (𝟙 W ⊗ₘ scalarBox s) ⊗≫ 𝟙 _ := by
        rw [← hnat]
    _ = 𝟙 _ ⊗≫ ((tensorRightComp₃ a (𝟙 A ⊗ₘ (x ≫ s)) (runit A) W).hom ≫
            (tensorFun B).map₂
              ((a ◁ (toBox A x s).hom ≫ (α_ a ((𝟙 A ⊗ₘ x) ≫ runit A) (scalarBox s)).inv) ×ₘ 𝟙 (𝟙 W)) ≫
            (tensorRightComp (a ≫ (𝟙 A ⊗ₘ x) ≫ runit A) (scalarBox s) W).inv) ▷ braid A W ⊗≫
          ((a ≫ (𝟙 A ⊗ₘ x) ≫ runit A) ⊗ₘ 𝟙 W) ◁ (braidNat (scalarBox (X := A) s) (𝟙 W)).hom ⊗≫
          (braidNat (a ≫ (𝟙 A ⊗ₘ x) ≫ runit A) (𝟙 W)).hom ▷ (𝟙 W ⊗ₘ scalarBox s) ⊗≫
          braid X₀ W ◁ ((tensorLeftComp W (a ≫ (𝟙 A ⊗ₘ x) ≫ runit A) (scalarBox (X := A) s)).hom ≫
            (tensorLeftComp W (a ≫ (𝟙 A ⊗ₘ x) ≫ runit A) (scalarBox s)).inv) ⊗≫
          braid X₀ W ◁ (tensorLeftComp₃ W a (𝟙 A ⊗ₘ x) (runit A)).inv ▷ (𝟙 W ⊗ₘ scalarBox s) ⊗≫ 𝟙 _ := by
        rw [hBN]
        bicategory
    _ = 𝟙 _ ⊗≫ (a ⊗ₘ 𝟙 W) ◁ (toBoxR W A x s).hom ▷ braid A W ⊗≫
          ((tensorRightComp₃ a (𝟙 A ⊗ₘ x) (runit A) W).hom ▷ ((scalarBox (X := A) s ⊗ₘ 𝟙 W) ≫ braid A W) ≫
            ((a ≫ (𝟙 A ⊗ₘ x) ≫ runit A) ⊗ₘ 𝟙 W) ◁ (braidNat (scalarBox (X := A) s) (𝟙 W)).hom) ⊗≫
          (braidNat (a ≫ (𝟙 A ⊗ₘ x) ≫ runit A) (𝟙 W)).hom ▷ (𝟙 W ⊗ₘ scalarBox s) ⊗≫
          braid X₀ W ◁ (tensorLeftComp₃ W a (𝟙 A ⊗ₘ x) (runit A)).inv ▷ (𝟙 W ⊗ₘ scalarBox s) ⊗≫ 𝟙 _ := by
        rw [hcan, hR]
        bicategory
    _ = 𝟙 _ ⊗≫ (a ⊗ₘ 𝟙 W) ◁ (toBoxR W A x s).hom ▷ braid A W ⊗≫
          (((a ⊗ₘ 𝟙 W) ≫ ((𝟙 A ⊗ₘ x) ⊗ₘ 𝟙 W) ≫ (runit A ⊗ₘ 𝟙 W)) ◁ (braidNat (scalarBox (X := A) s) (𝟙 W)).hom ≫
            (tensorRightComp₃ a (𝟙 A ⊗ₘ x) (runit A) W).hom ▷ (braid A W ≫ (𝟙 W ⊗ₘ scalarBox s))) ⊗≫
          (braidNat (a ≫ (𝟙 A ⊗ₘ x) ≫ runit A) (𝟙 W)).hom ▷ (𝟙 W ⊗ₘ scalarBox s) ⊗≫
          braid X₀ W ◁ (tensorLeftComp₃ W a (𝟙 A ⊗ₘ x) (runit A)).inv ▷ (𝟙 W ⊗ₘ scalarBox s) ⊗≫ 𝟙 _ := by
        rw [hex]
    _ = _ := by bicategory

/-- **(k14), local, inner sink**: the square `ScalarOutBraidSquare` of the cell `(k14) = braidPassCell a (U_A ⊗ x) R_A W` at the sink
`x ≫ s` — `braidPassCell_toBox` whiskered by the sink `g`, and one interchange with the exit `boxExitL`, common to the two carriers
`scalarOutTensorLeft` and `scalarOutBraid`. -/
theorem scalarOutBraidSquare (W A : B) (a : X₀ ⟶ A ⊗ Y) (g : W ⊗ A ⟶ unitObj B) (x : Y ⟶ unitObj B)
    (s : unitObj B ⟶ unitObj B) : ScalarOutBraidSquare W A a g x s := by
  have key := braidPassCell_toBox W A a x s
  have e1 : (scalarOutTensorLeft W A g x s).hom =
      (α_ _ _ _).inv ≫ (toBoxL W A x s).hom ▷ g ≫ (α_ _ _ _).hom ≫
        ((𝟙 W ⊗ₘ (𝟙 A ⊗ₘ x)) ≫ (𝟙 W ⊗ₘ runit A)) ◁ (boxExitL W A g s).hom ≫ (α_ _ _ _).inv ≫
        (α_ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ x)) (𝟙 W ⊗ₘ runit A) g).hom ▷ s := rfl
  have e2 : (scalarOutBraid W A g x s).hom =
      (α_ _ _ _).inv ≫ (toBoxR W A x s).hom ▷ (braid A W ≫ g) ≫ (α_ _ _ _).hom ≫
        (((𝟙 A ⊗ₘ x) ⊗ₘ 𝟙 W) ≫ (runit A ⊗ₘ 𝟙 W)) ◁ ((α_ _ _ _).inv ≫
          (braidNat (scalarBox (X := A) s) (𝟙 W)).hom ▷ g ≫ (α_ _ _ _).hom ≫
          braid A W ◁ (boxExitL W A g s).hom ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv ≫
        (α_ ((𝟙 A ⊗ₘ x) ⊗ₘ 𝟙 W) (runit A ⊗ₘ 𝟙 W) (braid A W ≫ g)).hom ▷ s := rfl
  have hex : (ShadowEvents.braidPassCell a (𝟙 A ⊗ₘ x) (runit A) W).hom ▷ ((𝟙 W ⊗ₘ scalarBox (X := A) s) ≫ g) ≫
        (braid X₀ W ≫ (𝟙 W ⊗ₘ a) ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ x)) ≫ (𝟙 W ⊗ₘ runit A)) ◁ (boxExitL W A g s).hom =
      ((a ⊗ₘ 𝟙 W) ≫ ((𝟙 A ⊗ₘ x) ⊗ₘ 𝟙 W) ≫ (runit A ⊗ₘ 𝟙 W) ≫ braid A W) ◁ (boxExitL W A g s).hom ≫
        (ShadowEvents.braidPassCell a (𝟙 A ⊗ₘ x) (runit A) W).hom ▷ (g ≫ s) := by
    rw [whisker_exchange]
  unfold ScalarOutBraidSquare
  rw [e1, e2]
  calc _ = 𝟙 _ ⊗≫ ((ShadowEvents.braidPassCell a (𝟙 A ⊗ₘ (x ≫ s)) (runit A) W).hom ≫
            (α_ (braid X₀ W) (𝟙 W ⊗ₘ a) ((𝟙 W ⊗ₘ (𝟙 A ⊗ₘ (x ≫ s))) ≫ (𝟙 W ⊗ₘ runit A))).inv ≫
            (braid X₀ W ≫ (𝟙 W ⊗ₘ a)) ◁ (toBoxL W A x s).hom) ▷ g ⊗≫
          (braid X₀ W ≫ (𝟙 W ⊗ₘ a) ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ x)) ≫ (𝟙 W ⊗ₘ runit A)) ◁ (boxExitL W A g s).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 _ ⊗≫ (a ⊗ₘ 𝟙 W) ◁ (toBoxR W A x s).hom ▷ braid A W ⊗≫
            ((a ⊗ₘ 𝟙 W) ≫ ((𝟙 A ⊗ₘ x) ⊗ₘ 𝟙 W) ≫ (runit A ⊗ₘ 𝟙 W)) ◁ (braidNat (scalarBox (X := A) s) (𝟙 W)).hom ⊗≫
            (ShadowEvents.braidPassCell a (𝟙 A ⊗ₘ x) (runit A) W).hom ▷ (𝟙 W ⊗ₘ scalarBox (X := A) s) ⊗≫ 𝟙 _) ▷ g ⊗≫
          (braid X₀ W ≫ (𝟙 W ⊗ₘ a) ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ x)) ≫ (𝟙 W ⊗ₘ runit A)) ◁ (boxExitL W A g s).hom ⊗≫ 𝟙 _ := by
        rw [key]
    _ = 𝟙 _ ⊗≫ (a ⊗ₘ 𝟙 W) ◁ (toBoxR W A x s).hom ▷ (braid A W ≫ g) ⊗≫
          ((a ⊗ₘ 𝟙 W) ≫ ((𝟙 A ⊗ₘ x) ⊗ₘ 𝟙 W) ≫ (runit A ⊗ₘ 𝟙 W)) ◁ (braidNat (scalarBox (X := A) s) (𝟙 W)).hom ▷ g ⊗≫
          ((ShadowEvents.braidPassCell a (𝟙 A ⊗ₘ x) (runit A) W).hom ▷ ((𝟙 W ⊗ₘ scalarBox (X := A) s) ≫ g) ≫
            (braid X₀ W ≫ (𝟙 W ⊗ₘ a) ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ x)) ≫ (𝟙 W ⊗ₘ runit A)) ◁ (boxExitL W A g s).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (a ⊗ₘ 𝟙 W) ◁ (toBoxR W A x s).hom ▷ (braid A W ≫ g) ⊗≫
          ((a ⊗ₘ 𝟙 W) ≫ ((𝟙 A ⊗ₘ x) ⊗ₘ 𝟙 W) ≫ (runit A ⊗ₘ 𝟙 W)) ◁ (braidNat (scalarBox (X := A) s) (𝟙 W)).hom ▷ g ⊗≫
          (((a ⊗ₘ 𝟙 W) ≫ ((𝟙 A ⊗ₘ x) ⊗ₘ 𝟙 W) ≫ (runit A ⊗ₘ 𝟙 W) ≫ braid A W) ◁ (boxExitL W A g s).hom ≫
            (ShadowEvents.braidPassCell a (𝟙 A ⊗ₘ x) (runit A) W).hom ▷ (g ≫ s)) ⊗≫ 𝟙 _ := by
        rw [hex]
    _ = _ := by bicategory

end Cattrace.BraidedMonoidalBicategory
