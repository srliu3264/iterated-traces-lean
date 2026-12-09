import Cattrace.Paper.UmbraSquareBWeak.Leaves.BaseClose
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerNatural
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSource
import Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSnd
import Cattrace.Paper.UmbraSquareBWeak.TargetPassengersOfPassengers
import Cattrace.Paper.PenumbraFunctorsB
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The closing of the base word and the source passenger are natural in the box

Five theorems, proved, no `sorry` (proved by SHEAF G4 hand RF2, 2026-12-02). Two are formal lemmas over an arbitrary bicategory,
Mathlib only: `shPassSrc_natural_box_abs` (a 2-cell of the box against "re-bracket, then a merge `τ`", given the naturality of the merge) and
`bigSqBaseClose_natural_abs` (a closing cell "the box through `b'` by a crossing cell inverted, then `ν'`" against a 2-cell of the box,
given the naturality of the crossing cell; one interchange). The three statements about the monoidal bicategory, for a 2-cell
`θ : X ⟶ X'` between boxes:

* `ShadowEvents.shMap_sourceCell dR χ θ` — for events `dR : ShadowEvents R` and a 2-cell `χ : dR.coev ⟶ c'` of the source: `dR.shMap θ`
  followed by `χ` whiskered by the rest of the word at `X'` equals `χ` whiskered by the rest of the word at `X` followed by
  `(dR.withSource c').shMap θ`. One interchange (`whisker_exchange`).
* `ShadowEvents.shPassSrc_natural_box dR z θ` — the source passenger `dR.shPassSrc z X`
  (`Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSnd`) is natural in the 2-cell of the box: `shMap θ` at the source
  `dR.coev ⊙ (z ⊗ U)` followed by `shPassSrc z X'` equals `shPassSrc z X` followed by `dR.shMap (z ◁ θ)`. From the landed
  `tensorRightComp_natural_right` (`Cattrace.Bicategory.Monoidal.TensoratorCellsNatural`) and `shPassSrc_natural_box_abs`.
* `TwoDualizableData.bigSqBaseClose_natural d θ` — `(bigSqEvBase d).shMap θ ≫ bigSqBaseClose d Z' = bigSqBaseClose d Z ≫ d.esh.map θ` for
  the closing `bigSqBaseClose` of the base word (`Cattrace.Paper.UmbraSquareBWeak.Leaves.BaseClose`). From the landed
  `braidNat_natural_inv` (`Cattrace.Bicategory.Monoidal.BraidingNaturality`) at the 2-cells `𝟙 (𝟙 A*)`, `θ` and
  `bigSqBaseClose_natural_abs`, whose interchange is with the syllepsis `ν_{A*,A}`.

**The class.** The three statements bind `SymmetricMonoidalBicategoryWeak`.

**Source.** No document states them; they are used in `Cattrace.Paper.UmbraSquareBWeak.Leaves.TargetPassengersTgt`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

/-! ### Formal lemmas (any bicategory) -/

/-- The source passenger square in the box: a 2-cell `m` of the box against "re-bracket, then the merge `τ`", given the naturality
`hτ` of the merge. -/
theorem shPassSrc_natural_box_abs {B' : Type u} [Bicategory.{w, v} B'] {i x j : B'} (c0 : i ⟶ x) {z f f' zf zf' : x ⟶ x}
    {v : x ⟶ j} (m : f ⟶ f') (τ : z ≫ f ⟶ zf) (τ' : z ≫ f' ⟶ zf') (mz : zf ⟶ zf') (hτ : z ◁ m ≫ τ' = τ ≫ mz) :
    (c0 ≫ z) ◁ (m ▷ v) ≫ (α_ c0 z (f' ≫ v)).hom ≫ c0 ◁ ((α_ z f' v).inv ≫ τ' ▷ v) =
      ((α_ c0 z (f ≫ v)).hom ≫ c0 ◁ ((α_ z f v).inv ≫ τ ▷ v)) ≫ c0 ◁ (mz ▷ v) := by
  calc _ = 𝟙 _ ⊗≫ c0 ◁ ((z ◁ m ≫ τ') ▷ v) := by
        bicategory
    _ = _ := by
        rw [hτ]; bicategory

/-- The closing cell `cl = (the box through b′ by bn⁻¹) ; ν′` against a 2-cell of the box (`mθ` before the crossing, `lθ` behind it),
given the naturality `hbn` of the crossing cell. One interchange. -/
theorem bigSqBaseClose_natural_abs {B' : Type u} [Bicategory.{w, v} B'] {i x y : B'}
    {es : i ⟶ y} {b' : y ⟶ x} {b : x ⟶ y} {e : y ⟶ i} {z z' : x ⟶ x} {lz lz' : y ⟶ y}
    (ν' : b' ≫ b ⟶ 𝟙 y) (bn : lz ≫ b' ≅ b' ≫ z) (bn' : lz' ≫ b' ≅ b' ≫ z') (mθ : z ⟶ z') (lθ : lz ⟶ lz')
    (cl : (es ≫ b') ≫ (z ≫ (b ≫ e)) ⟶ es ≫ (lz ≫ e)) (cl' : (es ≫ b') ≫ (z' ≫ (b ≫ e)) ⟶ es ≫ (lz' ≫ e))
    (hcl : cl = 𝟙 _ ⊗≫ es ◁ (bn.inv ▷ (b ≫ e)) ⊗≫ es ◁ (lz ◁ (ν' ▷ e)) ⊗≫ 𝟙 _)
    (hcl' : cl' = 𝟙 _ ⊗≫ es ◁ (bn'.inv ▷ (b ≫ e)) ⊗≫ es ◁ (lz' ◁ (ν' ▷ e)) ⊗≫ 𝟙 _)
    (hbn : b' ◁ mθ ≫ bn'.inv = bn.inv ≫ lθ ▷ b') :
    (es ≫ b') ◁ (mθ ▷ (b ≫ e)) ≫ cl' = cl ≫ es ◁ (lθ ▷ e) := by
  subst hcl hcl'
  calc _ = 𝟙 _ ⊗≫ es ◁ ((b' ◁ mθ ≫ bn'.inv) ▷ (b ≫ e)) ⊗≫ es ◁ (lz' ◁ (ν' ▷ e)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ es ◁ (bn.inv ▷ (b ≫ e)) ⊗≫ es ◁ (lθ ▷ ((b' ≫ b) ≫ e) ≫ lz' ◁ (ν' ▷ e)) ⊗≫ 𝟙 _ := by
        rw [hbn]; bicategory
    _ = 𝟙 _ ⊗≫ es ◁ (bn.inv ▷ (b ≫ e)) ⊗≫ es ◁ (lz ◁ (ν' ▷ e) ≫ lθ ▷ (𝟙 y ≫ e)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

namespace ShadowEvents

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R : B} (dR : ShadowEvents R)

/-- **A 2-cell of the closure source commutes with a 2-cell of the box**: `Sh_{(C', E')}(θ) ; (χ at the source, box X') =
(χ at the source, box X) ; Sh_{(c', E')}(θ)`. One interchange (`whisker_exchange`). -/
theorem shMap_sourceCell {c' : unitObj B ⟶ R ⊗ dR.dual} (χ : dR.coev ⟶ c') {X X' : R ⟶ R} (θ : X ⟶ X') :
    dR.shMap θ ≫ χ ▷ ((X' ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)) =
      χ ▷ ((X ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)) ≫ (dR.withSource c').shMap θ := by
  simp only [shMap]
  exact whisker_exchange χ _

/-- **The source passenger is natural in the 2-cell of the box**: `Sh_{(C' ⊙ (z ⊗ U), E')}(θ) ; shPassSrc(z, X') =
shPassSrc(z, X) ; Sh_{(C', E')}(z ◁ θ)`. Steps: `tensorRightComp_natural_right`, coherence. -/
theorem shPassSrc_natural_box (z : R ⟶ R) {X X' : R ⟶ R} (θ : X ⟶ X') :
    (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))).shMap θ ≫ (dR.shPassSrc z X').hom =
      (dR.shPassSrc z X).hom ≫ dR.shMap (z ◁ θ) := by
  simp only [shPassSrc, shMap, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  exact shPassSrc_natural_box_abs dR.coev _ _ _ _ (tensorRightComp_natural_right z θ dR.dual)

end ShadowEvents

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A)

/-- **The closing of the base word is natural in the 2-cell of the box**: `Sh_{(E* b′, E)}(θ) ; bigSqBaseClose(Z') =
bigSqBaseClose(Z) ; ⟨θ⟩⟩`. Steps: `braidNat_natural_inv (𝟙 (𝟙 A*)) θ`, one interchange (`bigSqBaseClose_natural_abs`). -/
theorem bigSqBaseClose_natural {Z Z' : A ⟶ A} (θ : Z ⟶ Z') :
    (bigSqEvBase d).shMap θ ≫ bigSqBaseClose d Z' = bigSqBaseClose d Z ≫ d.esh.map θ := by
  simp only [ShadowEvents.shMap, esh_map]
  refine bigSqBaseClose_natural_abs (syllepsis d.dual A).hom (braidNat (𝟙 d.dual) Z) (braidNat (𝟙 d.dual) Z') _ _ _ _
    ?hcl ?hcl' (braidNat_natural_inv (𝟙 (𝟙 d.dual)) θ)
  case hcl =>
    unfold bigSqBaseClose
    bicategory
  case hcl' =>
    unfold bigSqBaseClose
    bicategory

end TwoDualizableData

end Cattrace
