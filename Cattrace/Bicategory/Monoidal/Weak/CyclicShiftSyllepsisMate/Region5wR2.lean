import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region5wR
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Syllepsis

/-!
# Region 5wR-2: the bare RIGHT-whiskered syllepsis is the right-whiskered Bundle⁻¹ with its frames cancelled

Shared brick of the lower chain (Λ_L¹'s `ν_{Z,S} ⊗ R'`, Region6c) and of BB's mirror of Region6c0 (`lem_cyclic_shift_braiding_syllepsis_compat`
and its mirror; G1 hand CR, 2026-11-18; DESIGN57.md §7.3 (6c-i), the right-whiskered twin of CS's `Region6c0`). The block syllepsis
`whiskerRightEquivCounit (syllepsis X (Y ⊗ Z)) W` (`ν_{X,Y⊗Z} ⊗ U_W`) is a bare right-whiskered atom, while the right-whiskered kit identities of
`Region5wR` (`syllepsis_hexR/S_counit_form_whiskerRight`) decompose the FRAMED one, `syllepsisHexR/SBundleWR X Y Z W` (the hexagon frame
`a ⊗ U_W … a• ⊗ U_W`, the inner `(a a•) ⊗ U_W` cancelled). This module bridges the two: the bare whiskered twist equals the framed Bundle⁻¹ with
the frames inserted by `δ⁻¹` and cancelled by `δ` (δ = `whiskerRightEquivCounit (assocCounit …) W` resp. `… (assocUnit …).symm W`) and the inner pair
cancelled by `whiskerRightEquivCounit (assocUnit …).symm W` resp. `… (assocCounit …) W`.

* `whiskerRightEquivCounit_assocCounit_inv`, `whiskerRightEquivCounit_assocUnit_symm_inv`: the two frame counits' inverses as whiskered units
  (`whiskerRightEquivCounit_symm_eq`, ThreeBlockCells/FullMateDemate).
* `whiskerRight_assocInv_triangle X Y Z W`: `(a• ⊗ U_W) ◁ ε₃'⁻¹ ≫ α⁻¹ ≫ δ ▷ (a• ⊗ U_W) = ρ ≫ λ⁻¹` — the left triangle of the whiskered pair
  `(a• ⊗ U_W, a ⊗ U_W)` in inverse form, from `whiskerRightEquiv_left_triangle` (SlotUnitForms/Syllepsis l. 212) applied to
  `assocEquiv_right_triangle_inv`; `whiskerRight_assoc_triangle X Y Z W`: the same for `(a ⊗ U_W, a• ⊗ U_W)` from `assoc_left_triangle`.
* `whiskerRightEquivCounit_syllepsis_inv_eq_hexRBundleWR X Y Z W`:
  `(whiskerRightEquivCounit (syllepsis X (Y ⊗ Z)) W).inv = δ⁻¹ ⊗≫ (a•_{X,Y,Z} ⊗ U_W) ◁ ((syllepsisHexRBundleWR X Y Z W).inv ▷ (a_{X,Y,Z} ⊗ U_W)) ⊗≫ δ ▷ _ ⊗≫
  _ ◁ δ ⊗≫ (b_{X,Y⊗Z} ⊗ U_W) ◁ (ε₁' ▷ (b_{Y⊗Z,X} ⊗ U_W)) ⊗≫ 𝟙 _` with δ = `whiskerRightEquivCounit (assocCounit X Y Z) W`,
  ε₁' = `whiskerRightEquivCounit (assocUnit Y Z X).symm W`; `whiskerRightEquivCounit_syllepsis_inv_eq_hexSBundleWR X Y Z W`: the S-form
  (`syllepsis (X ⊗ Y) Z`, `syllepsisHexSBundleWR`, δ = `… (assocUnit X Y Z).symm W`, ε₁' = `… (assocCounit Z X Y) W`). Instance in the lower chain:
  the S-form at `(R, S', S, R')` (Λ_L¹'s `ν_{Z,S} ⊗ R'`, `Z = R ⊗ S'`).

**Proof**: CS's `Region6c0` template letter for letter with the whiskering slot exchanged (`𝟙 W ⊗ₘ x ↦ x ⊗ₘ 𝟙 W`, `whiskerLeftEquivCounit W ε ↦
whiskerRightEquivCounit ε W`, `whiskerLeftEquiv_left_triangle W … ↦ whiskerRightEquiv_left_triangle … W`, `syllepsisHexR/SBundleW W X Y Z ↦
syllepsisHexR/SBundleWR X Y Z W`); the composition structure in `B` and every tactic line are unchanged: unfold the Bundle (`compCounit₂`), three
pinned interchanges, the whiskered triangle, the two inverse pairs cancelled, `bicategory`. Not the mirror in BB's sense (which also exchanges
`hexR ↔ hexS`, `assocUnit ↔ assocCounit`): the same lower-chain identities, whiskered on the other side.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryWeak B]

/-- `δ⁻¹` as a whiskered unit: `(whiskerRightEquivCounit (assocCounit X Y Z) W).inv = (whiskerRightEquivUnit (assocCounit X Y Z).symm W).hom`. -/
theorem whiskerRightEquivCounit_assocCounit_inv (X Y Z W : B) :
    (whiskerRightEquivCounit (assocCounit X Y Z) W).inv = (whiskerRightEquivUnit (assocCounit X Y Z).symm W).hom := by
  have h := whiskerRightEquivCounit_symm_eq (assocCounit X Y Z).symm W
  rw [Iso.symm_symm_eq] at h
  rw [h]; rfl

/-- The left triangle of the right-whiskered associator pair `(a• ⊗ U_W, a ⊗ U_W)`, inverse form:
`(a• ⊗ U_W) ◁ ε₃'⁻¹ ≫ α⁻¹ ≫ δ ▷ (a• ⊗ U_W) = ρ ≫ λ⁻¹`. -/
theorem whiskerRight_assocInv_triangle (X Y Z W : B) :
    (assocInv X Y Z ⊗ₘ 𝟙 W) ◁ (whiskerRightEquivCounit (assocUnit X Y Z).symm W).inv ≫ (α_ (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc X Y Z ⊗ₘ 𝟙 W) (assocInv X Y Z ⊗ₘ 𝟙 W)).inv ≫ (whiskerRightEquivCounit (assocCounit X Y Z) W).hom ▷ (assocInv X Y Z ⊗ₘ 𝟙 W) =
      (ρ_ (assocInv X Y Z ⊗ₘ 𝟙 W)).hom ≫ (λ_ (assocInv X Y Z ⊗ₘ 𝟙 W)).inv := by
  have tri := whiskerRightEquiv_left_triangle (assocCounit X Y Z).symm (assocUnit X Y Z).symm
    (assocEquiv_right_triangle_inv X Y Z) W
  rw [← whiskerRightEquivCounit_assocCounit_inv] at tri
  rw [← cancel_epi ((whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ◁ (whiskerRightEquivCounit (assocUnit X Y Z).symm W).hom)]
  conv_rhs => rw [tri]
  simp only [Category.assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, inv_hom_whiskerRight]
  simp

/-- The bare right-whiskered syllepsis `(ν_{X,Y⊗Z} ⊗ U_W)⁻¹` is the right-whiskered R-form Bundle⁻¹ with its associator frames cancelled. -/
theorem whiskerRightEquivCounit_syllepsis_inv_eq_hexRBundleWR (X Y Z W : B) :
    (whiskerRightEquivCounit (syllepsis X (Y ⊗ Z)) W).inv = (whiskerRightEquivCounit (assocCounit X Y Z) W).inv ⊗≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ◁ ((syllepsisHexRBundleWR X Y Z W).inv ▷ (assoc X Y Z ⊗ₘ 𝟙 W)) ⊗≫ (whiskerRightEquivCounit (assocCounit X Y Z) W).hom ▷ ((braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ (assoc Y Z X ⊗ₘ 𝟙 W) ≫ (assocInv Y Z X ⊗ₘ 𝟙 W) ≫ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W)) ⊗≫ ((braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ (assoc Y Z X ⊗ₘ 𝟙 W) ≫ (assocInv Y Z X ⊗ₘ 𝟙 W) ≫ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W)) ◁ (whiskerRightEquivCounit (assocCounit X Y Z) W).hom ⊗≫ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ◁ ((whiskerRightEquivCounit (assocUnit Y Z X).symm W).hom ▷ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 ((braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W)) := by
  symm
  calc _ = (whiskerRightEquivCounit (assocCounit X Y Z) W).inv ⊗≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ◁ ((whiskerRightEquivCounit (assocUnit X Y Z).symm W).inv ▷ (assoc X Y Z ⊗ₘ 𝟙 W)) ⊗≫ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W)) ◁ ((whiskerRightEquivCounit (syllepsis X (Y ⊗ Z)) W).inv ▷ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W))) ⊗≫ (((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W)) ◁ (((braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ◁ ((whiskerRightEquivCounit (assocUnit Y Z X).symm W).inv ▷ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W))) ▷ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W))) ≫ (whiskerRightEquivCounit (assocCounit X Y Z) W).hom ▷ (((braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ ((assoc Y Z X ⊗ₘ 𝟙 W) ≫ (assocInv Y Z X ⊗ₘ 𝟙 W)) ≫ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W)) ≫ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W)))) ⊗≫ ((braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ (assoc Y Z X ⊗ₘ 𝟙 W) ≫ (assocInv Y Z X ⊗ₘ 𝟙 W) ≫ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W)) ◁ (whiskerRightEquivCounit (assocCounit X Y Z) W).hom ⊗≫ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ◁ ((whiskerRightEquivCounit (assocUnit Y Z X).symm W).hom ▷ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 ((braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W)) := by
        simp only [syllepsisHexRBundleWR, compCounit₂, Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Iso.symm_inv]
        bicategory
    _ = (whiskerRightEquivCounit (assocCounit X Y Z) W).inv ⊗≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ◁ ((whiskerRightEquivCounit (assocUnit X Y Z).symm W).inv ▷ (assoc X Y Z ⊗ₘ 𝟙 W)) ⊗≫ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W)) ◁ ((whiskerRightEquivCounit (syllepsis X (Y ⊗ Z)) W).inv ▷ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W))) ⊗≫ ((whiskerRightEquivCounit (assocCounit X Y Z) W).hom ▷ (((braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ 𝟙 (((Y ⊗ Z) ⊗ X) ⊗ W) ≫ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W)) ≫ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W))) ≫ 𝟙 ((X ⊗ (Y ⊗ Z)) ⊗ W) ◁ (((braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ◁ ((whiskerRightEquivCounit (assocUnit Y Z X).symm W).inv ▷ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W))) ▷ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W)))) ⊗≫ ((braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ (assoc Y Z X ⊗ₘ 𝟙 W) ≫ (assocInv Y Z X ⊗ₘ 𝟙 W) ≫ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W)) ◁ (whiskerRightEquivCounit (assocCounit X Y Z) W).hom ⊗≫ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ◁ ((whiskerRightEquivCounit (assocUnit Y Z X).symm W).hom ▷ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 ((braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W)) := by
        rw [whisker_exchange (whiskerRightEquivCounit (assocCounit X Y Z) W).hom (((braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ◁ ((whiskerRightEquivCounit (assocUnit Y Z X).symm W).inv ▷ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W))) ▷ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W)))]
    _ = (whiskerRightEquivCounit (assocCounit X Y Z) W).inv ⊗≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ◁ ((whiskerRightEquivCounit (assocUnit X Y Z).symm W).inv ▷ (assoc X Y Z ⊗ₘ 𝟙 W)) ⊗≫ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W)) ◁ ((whiskerRightEquivCounit (syllepsis X (Y ⊗ Z)) W).inv ▷ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W))) ⊗≫ (whiskerRightEquivCounit (assocCounit X Y Z) W).hom ▷ (((braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ 𝟙 (((Y ⊗ Z) ⊗ X) ⊗ W) ≫ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W)) ≫ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W))) ⊗≫ (((braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ◁ ((whiskerRightEquivCounit (assocUnit Y Z X).symm W).inv ▷ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W))) ▷ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W)) ≫ ((braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ ((assoc Y Z X ⊗ₘ 𝟙 W) ≫ (assocInv Y Z X ⊗ₘ 𝟙 W)) ≫ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W)) ◁ (whiskerRightEquivCounit (assocCounit X Y Z) W).hom) ⊗≫ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ◁ ((whiskerRightEquivCounit (assocUnit Y Z X).symm W).hom ▷ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 ((braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W)) := by
        bicategory
    _ = (whiskerRightEquivCounit (assocCounit X Y Z) W).inv ⊗≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ◁ ((whiskerRightEquivCounit (assocUnit X Y Z).symm W).inv ▷ (assoc X Y Z ⊗ₘ 𝟙 W)) ⊗≫ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W)) ◁ ((whiskerRightEquivCounit (syllepsis X (Y ⊗ Z)) W).inv ▷ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W))) ⊗≫ (whiskerRightEquivCounit (assocCounit X Y Z) W).hom ▷ (((braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ 𝟙 (((Y ⊗ Z) ⊗ X) ⊗ W) ≫ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W)) ≫ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W))) ⊗≫ (((braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ 𝟙 (((Y ⊗ Z) ⊗ X) ⊗ W) ≫ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W)) ◁ (whiskerRightEquivCounit (assocCounit X Y Z) W).hom ≫ ((braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ◁ ((whiskerRightEquivCounit (assocUnit Y Z X).symm W).inv ▷ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W))) ▷ 𝟙 ((X ⊗ (Y ⊗ Z)) ⊗ W)) ⊗≫ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ◁ ((whiskerRightEquivCounit (assocUnit Y Z X).symm W).hom ▷ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 ((braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W)) := by
        rw [← whisker_exchange ((braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ◁ ((whiskerRightEquivCounit (assocUnit Y Z X).symm W).inv ▷ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W))) (whiskerRightEquivCounit (assocCounit X Y Z) W).hom]
    _ = (whiskerRightEquivCounit (assocCounit X Y Z) W).inv ⊗≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ◁ ((whiskerRightEquivCounit (assocUnit X Y Z).symm W).inv ▷ (assoc X Y Z ⊗ₘ 𝟙 W)) ⊗≫ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W)) ◁ ((whiskerRightEquivCounit (syllepsis X (Y ⊗ Z)) W).inv ▷ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W))) ⊗≫ (whiskerRightEquivCounit (assocCounit X Y Z) W).hom ▷ (((braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ 𝟙 (((Y ⊗ Z) ⊗ X) ⊗ W) ≫ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W)) ≫ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W))) ⊗≫ ((braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ 𝟙 (((Y ⊗ Z) ⊗ X) ⊗ W) ≫ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W)) ◁ (whiskerRightEquivCounit (assocCounit X Y Z) W).hom ⊗≫ ((braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ◁ ((whiskerRightEquivCounit (assocUnit Y Z X).symm W).inv ▷ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W)) ≫ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ◁ ((whiskerRightEquivCounit (assocUnit Y Z X).symm W).hom ▷ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W))) ⊗≫ 𝟙 ((braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W)) := by
        bicategory
    _ = (whiskerRightEquivCounit (assocCounit X Y Z) W).inv ⊗≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ◁ ((whiskerRightEquivCounit (assocUnit X Y Z).symm W).inv ▷ (assoc X Y Z ⊗ₘ 𝟙 W)) ⊗≫ (((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W)) ◁ ((whiskerRightEquivCounit (syllepsis X (Y ⊗ Z)) W).inv ▷ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W))) ≫ (whiskerRightEquivCounit (assocCounit X Y Z) W).hom ▷ (((braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W)) ≫ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W)))) ⊗≫ ((braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W)) ◁ (whiskerRightEquivCounit (assocCounit X Y Z) W).hom ⊗≫ 𝟙 ((braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W)) := by
        simp only [← whiskerLeft_comp, inv_hom_whiskerRight, whiskerLeft_id]
        bicategory
    _ = (whiskerRightEquivCounit (assocCounit X Y Z) W).inv ⊗≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ◁ ((whiskerRightEquivCounit (assocUnit X Y Z).symm W).inv ▷ (assoc X Y Z ⊗ₘ 𝟙 W)) ⊗≫ ((whiskerRightEquivCounit (assocCounit X Y Z) W).hom ▷ (𝟙 ((X ⊗ (Y ⊗ Z)) ⊗ W) ≫ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W))) ≫ 𝟙 ((X ⊗ (Y ⊗ Z)) ⊗ W) ◁ ((whiskerRightEquivCounit (syllepsis X (Y ⊗ Z)) W).inv ▷ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W)))) ⊗≫ ((braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W)) ◁ (whiskerRightEquivCounit (assocCounit X Y Z) W).hom ⊗≫ 𝟙 ((braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W)) := by
        rw [whisker_exchange (whiskerRightEquivCounit (assocCounit X Y Z) W).hom ((whiskerRightEquivCounit (syllepsis X (Y ⊗ Z)) W).inv ▷ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W)))]
    _ = (whiskerRightEquivCounit (assocCounit X Y Z) W).inv ⊗≫ (((assocInv X Y Z ⊗ₘ 𝟙 W) ◁ (whiskerRightEquivCounit (assocUnit X Y Z).symm W).inv ≫ (α_ (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc X Y Z ⊗ₘ 𝟙 W) (assocInv X Y Z ⊗ₘ 𝟙 W)).inv ≫ (whiskerRightEquivCounit (assocCounit X Y Z) W).hom ▷ (assocInv X Y Z ⊗ₘ 𝟙 W)) ▷ (assoc X Y Z ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 ((X ⊗ (Y ⊗ Z)) ⊗ W) ◁ ((whiskerRightEquivCounit (syllepsis X (Y ⊗ Z)) W).inv ▷ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W))) ⊗≫ ((braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W)) ◁ (whiskerRightEquivCounit (assocCounit X Y Z) W).hom ⊗≫ 𝟙 ((braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W)) := by
        bicategory
    _ = (whiskerRightEquivCounit (assocCounit X Y Z) W).inv ⊗≫ (((ρ_ (assocInv X Y Z ⊗ₘ 𝟙 W)).hom ≫ (λ_ (assocInv X Y Z ⊗ₘ 𝟙 W)).inv) ▷ (assoc X Y Z ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 ((X ⊗ (Y ⊗ Z)) ⊗ W) ◁ ((whiskerRightEquivCounit (syllepsis X (Y ⊗ Z)) W).inv ▷ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W))) ⊗≫ ((braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W)) ◁ (whiskerRightEquivCounit (assocCounit X Y Z) W).hom ⊗≫ 𝟙 ((braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W)) := by
        rw [whiskerRight_assocInv_triangle]
    _ = 𝟙 (𝟙 ((X ⊗ (Y ⊗ Z)) ⊗ W)) ⊗≫ (𝟙 ((X ⊗ (Y ⊗ Z)) ⊗ W) ◁ (whiskerRightEquivCounit (assocCounit X Y Z) W).inv ≫ (whiskerRightEquivCounit (syllepsis X (Y ⊗ Z)) W).inv ▷ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W))) ⊗≫ ((braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W)) ◁ (whiskerRightEquivCounit (assocCounit X Y Z) W).hom ⊗≫ 𝟙 ((braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W)) := by
        bicategory
    _ = 𝟙 (𝟙 ((X ⊗ (Y ⊗ Z)) ⊗ W)) ⊗≫ ((whiskerRightEquivCounit (syllepsis X (Y ⊗ Z)) W).inv ▷ 𝟙 ((X ⊗ (Y ⊗ Z)) ⊗ W) ≫ ((braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W)) ◁ (whiskerRightEquivCounit (assocCounit X Y Z) W).inv) ⊗≫ ((braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W)) ◁ (whiskerRightEquivCounit (assocCounit X Y Z) W).hom ⊗≫ 𝟙 ((braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W)) := by
        rw [whisker_exchange (whiskerRightEquivCounit (syllepsis X (Y ⊗ Z)) W).inv (whiskerRightEquivCounit (assocCounit X Y Z) W).inv]
    _ = 𝟙 (𝟙 ((X ⊗ (Y ⊗ Z)) ⊗ W)) ⊗≫ (whiskerRightEquivCounit (syllepsis X (Y ⊗ Z)) W).inv ⊗≫ (((braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W)) ◁ (whiskerRightEquivCounit (assocCounit X Y Z) W).inv ≫ ((braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W)) ◁ (whiskerRightEquivCounit (assocCounit X Y Z) W).hom) ⊗≫ 𝟙 ((braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W)) := by
        bicategory
    _ = _ := by
        simp only [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]
        bicategory

/-- `(whiskerRightEquivCounit (assocUnit X Y Z).symm W).inv = (whiskerRightEquivUnit (assocUnit X Y Z) W).hom`. -/
theorem whiskerRightEquivCounit_assocUnit_symm_inv (X Y Z W : B) :
    (whiskerRightEquivCounit (assocUnit X Y Z).symm W).inv = (whiskerRightEquivUnit (assocUnit X Y Z) W).hom := by
  rw [whiskerRightEquivCounit_symm_eq]; rfl

/-- The left triangle of the right-whiskered associator pair `(a ⊗ U_W, a• ⊗ U_W)`, inverse form. -/
theorem whiskerRight_assoc_triangle (X Y Z W : B) :
    (assoc X Y Z ⊗ₘ 𝟙 W) ◁ (whiskerRightEquivCounit (assocCounit X Y Z) W).inv ≫ (α_ (assoc X Y Z ⊗ₘ 𝟙 W) (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc X Y Z ⊗ₘ 𝟙 W)).inv ≫ (whiskerRightEquivCounit (assocUnit X Y Z).symm W).hom ▷ (assoc X Y Z ⊗ₘ 𝟙 W) =
      (ρ_ (assoc X Y Z ⊗ₘ 𝟙 W)).hom ≫ (λ_ (assoc X Y Z ⊗ₘ 𝟙 W)).inv := by
  have tri := whiskerRightEquiv_left_triangle (assocUnit X Y Z) (assocCounit X Y Z) (assoc_left_triangle X Y Z) W
  rw [← whiskerRightEquivCounit_assocUnit_symm_inv] at tri
  rw [← cancel_epi ((whiskerRightEquivCounit (assocUnit X Y Z).symm W).inv ▷ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ◁ (whiskerRightEquivCounit (assocCounit X Y Z) W).hom)]
  conv_rhs => rw [tri]
  simp only [Category.assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, inv_hom_whiskerRight]
  simp

/-- The bare right-whiskered syllepsis `(ν_{X⊗Y,Z} ⊗ U_W)⁻¹` is the right-whiskered S-form Bundle⁻¹ with its associator frames cancelled
(S-form; the lower chain's instance is `R S' S R'`). -/
theorem whiskerRightEquivCounit_syllepsis_inv_eq_hexSBundleWR (X Y Z W : B) :
    (whiskerRightEquivCounit (syllepsis (X ⊗ Y) Z) W).inv = (whiskerRightEquivCounit (assocUnit X Y Z).symm W).inv ⊗≫ (assoc X Y Z ⊗ₘ 𝟙 W) ◁ ((syllepsisHexSBundleWR X Y Z W).inv ▷ (assocInv X Y Z ⊗ₘ 𝟙 W)) ⊗≫ (whiskerRightEquivCounit (assocUnit X Y Z).symm W).hom ▷ ((braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ (assocInv Z X Y ⊗ₘ 𝟙 W) ≫ (assoc Z X Y ⊗ₘ 𝟙 W) ≫ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)) ⊗≫ ((braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ (assocInv Z X Y ⊗ₘ 𝟙 W) ≫ (assoc Z X Y ⊗ₘ 𝟙 W) ≫ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W)) ◁ (whiskerRightEquivCounit (assocUnit X Y Z).symm W).hom ⊗≫ (braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ◁ ((whiskerRightEquivCounit (assocCounit Z X Y) W).hom ▷ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 ((braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W)) := by
  symm
  calc _ = (whiskerRightEquivCounit (assocUnit X Y Z).symm W).inv ⊗≫ (assoc X Y Z ⊗ₘ 𝟙 W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assocInv X Y Z ⊗ₘ 𝟙 W)) ⊗≫ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)) ◁ ((whiskerRightEquivCounit (syllepsis (X ⊗ Y) Z) W).inv ▷ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W))) ⊗≫ (((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)) ◁ (((braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ◁ ((whiskerRightEquivCounit (assocCounit Z X Y) W).inv ▷ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W))) ▷ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W))) ≫ (whiskerRightEquivCounit (assocUnit X Y Z).symm W).hom ▷ (((braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ ((assocInv Z X Y ⊗ₘ 𝟙 W) ≫ (assoc Z X Y ⊗ₘ 𝟙 W)) ≫ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W)) ≫ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)))) ⊗≫ ((braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ (assocInv Z X Y ⊗ₘ 𝟙 W) ≫ (assoc Z X Y ⊗ₘ 𝟙 W) ≫ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W)) ◁ (whiskerRightEquivCounit (assocUnit X Y Z).symm W).hom ⊗≫ (braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ◁ ((whiskerRightEquivCounit (assocCounit Z X Y) W).hom ▷ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 ((braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W)) := by
        simp only [syllepsisHexSBundleWR, compCounit₂, Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Iso.symm_inv]
        bicategory
    _ = (whiskerRightEquivCounit (assocUnit X Y Z).symm W).inv ⊗≫ (assoc X Y Z ⊗ₘ 𝟙 W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assocInv X Y Z ⊗ₘ 𝟙 W)) ⊗≫ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)) ◁ ((whiskerRightEquivCounit (syllepsis (X ⊗ Y) Z) W).inv ▷ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W))) ⊗≫ ((whiskerRightEquivCounit (assocUnit X Y Z).symm W).hom ▷ (((braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ 𝟙 ((Z ⊗ (X ⊗ Y)) ⊗ W) ≫ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W)) ≫ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W))) ≫ 𝟙 (((X ⊗ Y) ⊗ Z) ⊗ W) ◁ (((braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ◁ ((whiskerRightEquivCounit (assocCounit Z X Y) W).inv ▷ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W))) ▷ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)))) ⊗≫ ((braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ (assocInv Z X Y ⊗ₘ 𝟙 W) ≫ (assoc Z X Y ⊗ₘ 𝟙 W) ≫ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W)) ◁ (whiskerRightEquivCounit (assocUnit X Y Z).symm W).hom ⊗≫ (braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ◁ ((whiskerRightEquivCounit (assocCounit Z X Y) W).hom ▷ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 ((braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W)) := by
        rw [whisker_exchange (whiskerRightEquivCounit (assocUnit X Y Z).symm W).hom (((braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ◁ ((whiskerRightEquivCounit (assocCounit Z X Y) W).inv ▷ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W))) ▷ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)))]
    _ = (whiskerRightEquivCounit (assocUnit X Y Z).symm W).inv ⊗≫ (assoc X Y Z ⊗ₘ 𝟙 W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assocInv X Y Z ⊗ₘ 𝟙 W)) ⊗≫ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)) ◁ ((whiskerRightEquivCounit (syllepsis (X ⊗ Y) Z) W).inv ▷ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W))) ⊗≫ (whiskerRightEquivCounit (assocUnit X Y Z).symm W).hom ▷ (((braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ 𝟙 ((Z ⊗ (X ⊗ Y)) ⊗ W) ≫ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W)) ≫ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W))) ⊗≫ (((braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ◁ ((whiskerRightEquivCounit (assocCounit Z X Y) W).inv ▷ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W))) ▷ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)) ≫ ((braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ ((assocInv Z X Y ⊗ₘ 𝟙 W) ≫ (assoc Z X Y ⊗ₘ 𝟙 W)) ≫ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W)) ◁ (whiskerRightEquivCounit (assocUnit X Y Z).symm W).hom) ⊗≫ (braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ◁ ((whiskerRightEquivCounit (assocCounit Z X Y) W).hom ▷ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 ((braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W)) := by
        bicategory
    _ = (whiskerRightEquivCounit (assocUnit X Y Z).symm W).inv ⊗≫ (assoc X Y Z ⊗ₘ 𝟙 W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assocInv X Y Z ⊗ₘ 𝟙 W)) ⊗≫ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)) ◁ ((whiskerRightEquivCounit (syllepsis (X ⊗ Y) Z) W).inv ▷ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W))) ⊗≫ (whiskerRightEquivCounit (assocUnit X Y Z).symm W).hom ▷ (((braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ 𝟙 ((Z ⊗ (X ⊗ Y)) ⊗ W) ≫ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W)) ≫ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W))) ⊗≫ (((braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ 𝟙 ((Z ⊗ (X ⊗ Y)) ⊗ W) ≫ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W)) ◁ (whiskerRightEquivCounit (assocUnit X Y Z).symm W).hom ≫ ((braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ◁ ((whiskerRightEquivCounit (assocCounit Z X Y) W).inv ▷ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W))) ▷ 𝟙 (((X ⊗ Y) ⊗ Z) ⊗ W)) ⊗≫ (braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ◁ ((whiskerRightEquivCounit (assocCounit Z X Y) W).hom ▷ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 ((braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W)) := by
        rw [← whisker_exchange ((braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ◁ ((whiskerRightEquivCounit (assocCounit Z X Y) W).inv ▷ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W))) (whiskerRightEquivCounit (assocUnit X Y Z).symm W).hom]
    _ = (whiskerRightEquivCounit (assocUnit X Y Z).symm W).inv ⊗≫ (assoc X Y Z ⊗ₘ 𝟙 W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assocInv X Y Z ⊗ₘ 𝟙 W)) ⊗≫ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)) ◁ ((whiskerRightEquivCounit (syllepsis (X ⊗ Y) Z) W).inv ▷ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W))) ⊗≫ (whiskerRightEquivCounit (assocUnit X Y Z).symm W).hom ▷ (((braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ 𝟙 ((Z ⊗ (X ⊗ Y)) ⊗ W) ≫ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W)) ≫ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W))) ⊗≫ ((braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ 𝟙 ((Z ⊗ (X ⊗ Y)) ⊗ W) ≫ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W)) ◁ (whiskerRightEquivCounit (assocUnit X Y Z).symm W).hom ⊗≫ ((braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ◁ ((whiskerRightEquivCounit (assocCounit Z X Y) W).inv ▷ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W)) ≫ (braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ◁ ((whiskerRightEquivCounit (assocCounit Z X Y) W).hom ▷ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W))) ⊗≫ 𝟙 ((braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W)) := by
        bicategory
    _ = (whiskerRightEquivCounit (assocUnit X Y Z).symm W).inv ⊗≫ (assoc X Y Z ⊗ₘ 𝟙 W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assocInv X Y Z ⊗ₘ 𝟙 W)) ⊗≫ (((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)) ◁ ((whiskerRightEquivCounit (syllepsis (X ⊗ Y) Z) W).inv ▷ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W))) ≫ (whiskerRightEquivCounit (assocUnit X Y Z).symm W).hom ▷ (((braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W)) ≫ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)))) ⊗≫ ((braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W)) ◁ (whiskerRightEquivCounit (assocUnit X Y Z).symm W).hom ⊗≫ 𝟙 ((braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W)) := by
        simp only [← whiskerLeft_comp, inv_hom_whiskerRight, whiskerLeft_id]
        bicategory
    _ = (whiskerRightEquivCounit (assocUnit X Y Z).symm W).inv ⊗≫ (assoc X Y Z ⊗ₘ 𝟙 W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assocInv X Y Z ⊗ₘ 𝟙 W)) ⊗≫ ((whiskerRightEquivCounit (assocUnit X Y Z).symm W).hom ▷ (𝟙 (((X ⊗ Y) ⊗ Z) ⊗ W) ≫ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W))) ≫ 𝟙 (((X ⊗ Y) ⊗ Z) ⊗ W) ◁ ((whiskerRightEquivCounit (syllepsis (X ⊗ Y) Z) W).inv ▷ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)))) ⊗≫ ((braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W)) ◁ (whiskerRightEquivCounit (assocUnit X Y Z).symm W).hom ⊗≫ 𝟙 ((braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W)) := by
        rw [whisker_exchange (whiskerRightEquivCounit (assocUnit X Y Z).symm W).hom ((whiskerRightEquivCounit (syllepsis (X ⊗ Y) Z) W).inv ▷ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)))]
    _ = (whiskerRightEquivCounit (assocUnit X Y Z).symm W).inv ⊗≫ (((assoc X Y Z ⊗ₘ 𝟙 W) ◁ (whiskerRightEquivCounit (assocCounit X Y Z) W).inv ≫ (α_ (assoc X Y Z ⊗ₘ 𝟙 W) (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc X Y Z ⊗ₘ 𝟙 W)).inv ≫ (whiskerRightEquivCounit (assocUnit X Y Z).symm W).hom ▷ (assoc X Y Z ⊗ₘ 𝟙 W)) ▷ (assocInv X Y Z ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 (((X ⊗ Y) ⊗ Z) ⊗ W) ◁ ((whiskerRightEquivCounit (syllepsis (X ⊗ Y) Z) W).inv ▷ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W))) ⊗≫ ((braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W)) ◁ (whiskerRightEquivCounit (assocUnit X Y Z).symm W).hom ⊗≫ 𝟙 ((braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W)) := by
        bicategory
    _ = (whiskerRightEquivCounit (assocUnit X Y Z).symm W).inv ⊗≫ (((ρ_ (assoc X Y Z ⊗ₘ 𝟙 W)).hom ≫ (λ_ (assoc X Y Z ⊗ₘ 𝟙 W)).inv) ▷ (assocInv X Y Z ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 (((X ⊗ Y) ⊗ Z) ⊗ W) ◁ ((whiskerRightEquivCounit (syllepsis (X ⊗ Y) Z) W).inv ▷ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W))) ⊗≫ ((braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W)) ◁ (whiskerRightEquivCounit (assocUnit X Y Z).symm W).hom ⊗≫ 𝟙 ((braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W)) := by
        rw [whiskerRight_assoc_triangle]
    _ = 𝟙 (𝟙 (((X ⊗ Y) ⊗ Z) ⊗ W)) ⊗≫ (𝟙 (((X ⊗ Y) ⊗ Z) ⊗ W) ◁ (whiskerRightEquivCounit (assocUnit X Y Z).symm W).inv ≫ (whiskerRightEquivCounit (syllepsis (X ⊗ Y) Z) W).inv ▷ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W))) ⊗≫ ((braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W)) ◁ (whiskerRightEquivCounit (assocUnit X Y Z).symm W).hom ⊗≫ 𝟙 ((braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W)) := by
        bicategory
    _ = 𝟙 (𝟙 (((X ⊗ Y) ⊗ Z) ⊗ W)) ⊗≫ ((whiskerRightEquivCounit (syllepsis (X ⊗ Y) Z) W).inv ▷ 𝟙 (((X ⊗ Y) ⊗ Z) ⊗ W) ≫ ((braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W)) ◁ (whiskerRightEquivCounit (assocUnit X Y Z).symm W).inv) ⊗≫ ((braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W)) ◁ (whiskerRightEquivCounit (assocUnit X Y Z).symm W).hom ⊗≫ 𝟙 ((braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W)) := by
        rw [whisker_exchange (whiskerRightEquivCounit (syllepsis (X ⊗ Y) Z) W).inv (whiskerRightEquivCounit (assocUnit X Y Z).symm W).inv]
    _ = 𝟙 (𝟙 (((X ⊗ Y) ⊗ Z) ⊗ W)) ⊗≫ (whiskerRightEquivCounit (syllepsis (X ⊗ Y) Z) W).inv ⊗≫ (((braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W)) ◁ (whiskerRightEquivCounit (assocUnit X Y Z).symm W).inv ≫ ((braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W)) ◁ (whiskerRightEquivCounit (assocUnit X Y Z).symm W).hom) ⊗≫ 𝟙 ((braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W)) := by
        bicategory
    _ = _ := by
        simp only [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]
        bicategory

end BraidedMonoidalBicategory
end Cattrace
