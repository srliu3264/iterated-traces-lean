import Cattrace.Bicategory.Monoidal.Weak.SyllepsisCounitFormsWhisker
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Syllepsis

/-!
# Region 6c-0: the bare whiskered syllepsis is the whiskered Bundle⁻¹ with its frames cancelled

Brick for Regions 6c/6d of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-11-18; DESIGN57.md §7.3 (6c-i)). The block
syllepses left in `M₂` and in `Θ'` are tensor-whiskered atoms `(W ⊗ ν_{X,Y⊗Z})⁻¹` / `(W ⊗ ν_{X⊗Y,Z})⁻¹` (`whiskerLeftEquivCounit W (syllepsis …)`),
while SW's whiskered kit identities (`Cattrace.Bicategory.Monoidal.Weak.SyllepsisCounitFormsWhisker`: `syllepsis_hexR/S_counit_form_whiskerLeft`)
decompose the FRAMED whiskered syllepsis `syllepsisHexR/SBundleW W X Y Z` (the hexagon frame `W ⊗ a … W ⊗ a•`, the inner `W ⊗ a a•` cancelled).
This module bridges the two: the bare whiskered twist equals the framed Bundle⁻¹ with the frames inserted by `δ⁻¹` and cancelled by `δ`
(δ = `whiskerLeftEquivCounit W (assocCounit …)` resp. `… (assocUnit …).symm`) and the inner pair cancelled by `whiskerLeftEquivCounit W (assocUnit …).symm`
resp. `… (assocCounit …)`. The whiskered version of the triangle step of Region4a/4b.

* `whiskerLeftEquivCounit_assocCounit_inv`, `whiskerLeftEquivCounit_assocUnit_symm_inv`: the two frame counits' inverses as whiskered units
  (`whiskerLeftEquivCounit_symm_eq`, ThreeBlockCells/FullMateDemate).
* `whiskerLeft_assocInv_triangle W X Y Z`: `(W ⊗ a•) ◁ ε₃'⁻¹ ≫ α⁻¹ ≫ δ ▷ (W ⊗ a•) = ρ ≫ λ⁻¹` — the left triangle of the whiskered pair
  `(W ⊗ a•, W ⊗ a)` in inverse form, from `whiskerLeftEquiv_left_triangle` (SlotUnitForms/Syllepsis l. 179) applied to `assocEquiv_right_triangle_inv`;
  `whiskerLeft_assoc_triangle W X Y Z`: the same for `(W ⊗ a, W ⊗ a•)` from `assoc_left_triangle`.
* `whiskerLeftEquivCounit_syllepsis_inv_eq_hexRBundleW W X Y Z`:
  `(whiskerLeftEquivCounit W (syllepsis X (Y ⊗ Z))).inv = δ⁻¹ ⊗≫ (W ⊗ a•_{X,Y,Z}) ◁ ((syllepsisHexRBundleW W X Y Z).inv ▷ (W ⊗ a_{X,Y,Z})) ⊗≫ δ ▷ _ ⊗≫ _ ◁ δ ⊗≫ (W ⊗ b_{X,Y⊗Z}) ◁ (ε₁' ▷ (W ⊗ b_{Y⊗Z,X})) ⊗≫ 𝟙 _`
  with δ = `whiskerLeftEquivCounit W (assocCounit X Y Z)`, ε₁' = `whiskerLeftEquivCounit W (assocUnit Y Z X).symm`;
  `whiskerLeftEquivCounit_syllepsis_inv_eq_hexSBundleW W X Y Z`: the S-form (`syllepsis (X ⊗ Y) Z`, `syllepsisHexSBundleW`, δ = `… (assocUnit X Y Z).symm`,
  ε₁' = `… (assocCounit Z X Y)`).
  Instances: 6c uses the R-form at `(S', S, R', R)` (KitR¹'s `(S' ⊗ ν_{S,W})⁻¹`); 6d the R-form at `(R, S', S, R')` (L5''s `R ⊗ ν_{S',Q}`, read backwards)
  and the S-form at `(R, S', S, R')` (R7''s `R ⊗ ν_{V,R'}`).

**Proof** (both forms, one template): unfold the Bundle (`compCounit₂`), three pinned interchanges (the inner pair's insertion past the two δ-cancellations,
the twist past the front δ-cancellation), the whiskered triangle, the two inverse pairs cancelled (`inv_hom_whiskerRight`, `Iso.inv_hom_id`), `bicategory`.

**Mirror dictionary for BB.** The mirror of a LEFT-whiskered twist is a RIGHT-whiskered one (`whiskerRightEquivCounit (syllepsis …) W`); the mirror
module is the right-whiskered twin of this one over CR's Region5wR (`syllepsisHexR/SBundleWR`, `whiskerRightEquiv_left_triangle` SlotUnitForms/Syllepsis
l. 212, `whiskerRightEquivCounit_symm_eq`), with `hexR ↔ hexS`, `assocUnit ↔ assocCounit` — needed by the lower chain too (Λ_L¹'s `ν_{Z,S} ⊗ R'`), so it
is a shared brick: whoever writes it first (CR with 5wR, or BB) delivers it once. Triangles: `whiskerLeft_assocInv_triangle ↦ whiskerRight_assoc_triangle`
(the OTHER associator triangle, `assoc_left_triangle`, right-whiskered) and vice versa.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryWeak B]

theorem whiskerLeftEquivCounit_assocCounit_inv (W X Y Z : B) :
    (whiskerLeftEquivCounit W (assocCounit X Y Z)).inv = (whiskerLeftEquivUnit W (assocCounit X Y Z).symm).hom := by
  have h := whiskerLeftEquivCounit_symm_eq W (assocCounit X Y Z).symm
  rw [Iso.symm_symm_eq] at h
  rw [h]; rfl

/-- The left triangle of the whiskered associator pair `(W ⊗ a•, W ⊗ a)`, inverse form:
`(W ⊗ a•) ◁ ε₃'⁻¹ ≫ α⁻¹ ≫ δ ▷ (W ⊗ a•) = ρ ≫ λ⁻¹`. -/
theorem whiskerLeft_assocInv_triangle (W X Y Z : B) :
    (𝟙 W ⊗ₘ assocInv X Y Z) ◁ (whiskerLeftEquivCounit W (assocUnit X Y Z).symm).inv ≫ (α_ (𝟙 W ⊗ₘ assocInv X Y Z) (𝟙 W ⊗ₘ assoc X Y Z) (𝟙 W ⊗ₘ assocInv X Y Z)).inv ≫ (whiskerLeftEquivCounit W (assocCounit X Y Z)).hom ▷ (𝟙 W ⊗ₘ assocInv X Y Z) =
      (ρ_ (𝟙 W ⊗ₘ assocInv X Y Z)).hom ≫ (λ_ (𝟙 W ⊗ₘ assocInv X Y Z)).inv := by
  have tri := whiskerLeftEquiv_left_triangle W (assocCounit X Y Z).symm (assocUnit X Y Z).symm
    (assocEquiv_right_triangle_inv X Y Z)
  rw [← whiskerLeftEquivCounit_assocCounit_inv] at tri
  rw [← cancel_epi ((whiskerLeftEquivCounit W (assocCounit X Y Z)).inv ▷ (𝟙 W ⊗ₘ assocInv X Y Z) ≫ (α_ _ _ _).hom ≫ (𝟙 W ⊗ₘ assocInv X Y Z) ◁ (whiskerLeftEquivCounit W (assocUnit X Y Z).symm).hom)]
  conv_rhs => rw [tri]
  simp only [Category.assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, inv_hom_whiskerRight]
  simp

theorem whiskerLeftEquivCounit_syllepsis_inv_eq_hexRBundleW (W X Y Z : B) :
    (whiskerLeftEquivCounit W (syllepsis X (Y ⊗ Z))).inv = (whiskerLeftEquivCounit W (assocCounit X Y Z)).inv ⊗≫ (𝟙 W ⊗ₘ assocInv X Y Z) ◁ ((syllepsisHexRBundleW W X Y Z).inv ▷ (𝟙 W ⊗ₘ assoc X Y Z)) ⊗≫ (whiskerLeftEquivCounit W (assocCounit X Y Z)).hom ▷ ((𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ≫ (𝟙 W ⊗ₘ assoc Y Z X) ≫ (𝟙 W ⊗ₘ assocInv Y Z X) ≫ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X) ≫ (𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ assoc X Y Z)) ⊗≫ ((𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ≫ (𝟙 W ⊗ₘ assoc Y Z X) ≫ (𝟙 W ⊗ₘ assocInv Y Z X) ≫ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X)) ◁ (whiskerLeftEquivCounit W (assocCounit X Y Z)).hom ⊗≫ (𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ◁ ((whiskerLeftEquivCounit W (assocUnit Y Z X).symm).hom ▷ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X)) ⊗≫ 𝟙 ((𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ≫ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X)) := by
  symm
  calc _ = (whiskerLeftEquivCounit W (assocCounit X Y Z)).inv ⊗≫ (𝟙 W ⊗ₘ assocInv X Y Z) ◁ ((whiskerLeftEquivCounit W (assocUnit X Y Z).symm).inv ▷ (𝟙 W ⊗ₘ assoc X Y Z)) ⊗≫ ((𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ assoc X Y Z)) ◁ ((whiskerLeftEquivCounit W (syllepsis X (Y ⊗ Z))).inv ▷ ((𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ assoc X Y Z))) ⊗≫ (((𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ assoc X Y Z)) ◁ (((𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ◁ ((whiskerLeftEquivCounit W (assocUnit Y Z X).symm).inv ▷ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X))) ▷ ((𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ assoc X Y Z))) ≫ (whiskerLeftEquivCounit W (assocCounit X Y Z)).hom ▷ (((𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ≫ ((𝟙 W ⊗ₘ assoc Y Z X) ≫ (𝟙 W ⊗ₘ assocInv Y Z X)) ≫ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X)) ≫ ((𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ assoc X Y Z)))) ⊗≫ ((𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ≫ (𝟙 W ⊗ₘ assoc Y Z X) ≫ (𝟙 W ⊗ₘ assocInv Y Z X) ≫ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X)) ◁ (whiskerLeftEquivCounit W (assocCounit X Y Z)).hom ⊗≫ (𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ◁ ((whiskerLeftEquivCounit W (assocUnit Y Z X).symm).hom ▷ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X)) ⊗≫ 𝟙 ((𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ≫ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X)) := by
        simp only [syllepsisHexRBundleW, compCounit₂, Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Iso.symm_inv]
        bicategory
    _ = (whiskerLeftEquivCounit W (assocCounit X Y Z)).inv ⊗≫ (𝟙 W ⊗ₘ assocInv X Y Z) ◁ ((whiskerLeftEquivCounit W (assocUnit X Y Z).symm).inv ▷ (𝟙 W ⊗ₘ assoc X Y Z)) ⊗≫ ((𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ assoc X Y Z)) ◁ ((whiskerLeftEquivCounit W (syllepsis X (Y ⊗ Z))).inv ▷ ((𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ assoc X Y Z))) ⊗≫ ((whiskerLeftEquivCounit W (assocCounit X Y Z)).hom ▷ (((𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ≫ 𝟙 (W ⊗ ((Y ⊗ Z) ⊗ X)) ≫ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X)) ≫ ((𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ assoc X Y Z))) ≫ 𝟙 (W ⊗ (X ⊗ (Y ⊗ Z))) ◁ (((𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ◁ ((whiskerLeftEquivCounit W (assocUnit Y Z X).symm).inv ▷ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X))) ▷ ((𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ assoc X Y Z)))) ⊗≫ ((𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ≫ (𝟙 W ⊗ₘ assoc Y Z X) ≫ (𝟙 W ⊗ₘ assocInv Y Z X) ≫ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X)) ◁ (whiskerLeftEquivCounit W (assocCounit X Y Z)).hom ⊗≫ (𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ◁ ((whiskerLeftEquivCounit W (assocUnit Y Z X).symm).hom ▷ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X)) ⊗≫ 𝟙 ((𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ≫ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X)) := by
        rw [whisker_exchange (whiskerLeftEquivCounit W (assocCounit X Y Z)).hom (((𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ◁ ((whiskerLeftEquivCounit W (assocUnit Y Z X).symm).inv ▷ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X))) ▷ ((𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ assoc X Y Z)))]
    _ = (whiskerLeftEquivCounit W (assocCounit X Y Z)).inv ⊗≫ (𝟙 W ⊗ₘ assocInv X Y Z) ◁ ((whiskerLeftEquivCounit W (assocUnit X Y Z).symm).inv ▷ (𝟙 W ⊗ₘ assoc X Y Z)) ⊗≫ ((𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ assoc X Y Z)) ◁ ((whiskerLeftEquivCounit W (syllepsis X (Y ⊗ Z))).inv ▷ ((𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ assoc X Y Z))) ⊗≫ (whiskerLeftEquivCounit W (assocCounit X Y Z)).hom ▷ (((𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ≫ 𝟙 (W ⊗ ((Y ⊗ Z) ⊗ X)) ≫ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X)) ≫ ((𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ assoc X Y Z))) ⊗≫ (((𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ◁ ((whiskerLeftEquivCounit W (assocUnit Y Z X).symm).inv ▷ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X))) ▷ ((𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ assoc X Y Z)) ≫ ((𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ≫ ((𝟙 W ⊗ₘ assoc Y Z X) ≫ (𝟙 W ⊗ₘ assocInv Y Z X)) ≫ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X)) ◁ (whiskerLeftEquivCounit W (assocCounit X Y Z)).hom) ⊗≫ (𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ◁ ((whiskerLeftEquivCounit W (assocUnit Y Z X).symm).hom ▷ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X)) ⊗≫ 𝟙 ((𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ≫ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X)) := by
        bicategory
    _ = (whiskerLeftEquivCounit W (assocCounit X Y Z)).inv ⊗≫ (𝟙 W ⊗ₘ assocInv X Y Z) ◁ ((whiskerLeftEquivCounit W (assocUnit X Y Z).symm).inv ▷ (𝟙 W ⊗ₘ assoc X Y Z)) ⊗≫ ((𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ assoc X Y Z)) ◁ ((whiskerLeftEquivCounit W (syllepsis X (Y ⊗ Z))).inv ▷ ((𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ assoc X Y Z))) ⊗≫ (whiskerLeftEquivCounit W (assocCounit X Y Z)).hom ▷ (((𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ≫ 𝟙 (W ⊗ ((Y ⊗ Z) ⊗ X)) ≫ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X)) ≫ ((𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ assoc X Y Z))) ⊗≫ (((𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ≫ 𝟙 (W ⊗ ((Y ⊗ Z) ⊗ X)) ≫ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X)) ◁ (whiskerLeftEquivCounit W (assocCounit X Y Z)).hom ≫ ((𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ◁ ((whiskerLeftEquivCounit W (assocUnit Y Z X).symm).inv ▷ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X))) ▷ 𝟙 (W ⊗ (X ⊗ (Y ⊗ Z)))) ⊗≫ (𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ◁ ((whiskerLeftEquivCounit W (assocUnit Y Z X).symm).hom ▷ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X)) ⊗≫ 𝟙 ((𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ≫ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X)) := by
        rw [← whisker_exchange ((𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ◁ ((whiskerLeftEquivCounit W (assocUnit Y Z X).symm).inv ▷ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X))) (whiskerLeftEquivCounit W (assocCounit X Y Z)).hom]
    _ = (whiskerLeftEquivCounit W (assocCounit X Y Z)).inv ⊗≫ (𝟙 W ⊗ₘ assocInv X Y Z) ◁ ((whiskerLeftEquivCounit W (assocUnit X Y Z).symm).inv ▷ (𝟙 W ⊗ₘ assoc X Y Z)) ⊗≫ ((𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ assoc X Y Z)) ◁ ((whiskerLeftEquivCounit W (syllepsis X (Y ⊗ Z))).inv ▷ ((𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ assoc X Y Z))) ⊗≫ (whiskerLeftEquivCounit W (assocCounit X Y Z)).hom ▷ (((𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ≫ 𝟙 (W ⊗ ((Y ⊗ Z) ⊗ X)) ≫ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X)) ≫ ((𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ assoc X Y Z))) ⊗≫ ((𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ≫ 𝟙 (W ⊗ ((Y ⊗ Z) ⊗ X)) ≫ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X)) ◁ (whiskerLeftEquivCounit W (assocCounit X Y Z)).hom ⊗≫ ((𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ◁ ((whiskerLeftEquivCounit W (assocUnit Y Z X).symm).inv ▷ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X)) ≫ (𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ◁ ((whiskerLeftEquivCounit W (assocUnit Y Z X).symm).hom ▷ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X))) ⊗≫ 𝟙 ((𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ≫ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X)) := by
        bicategory
    _ = (whiskerLeftEquivCounit W (assocCounit X Y Z)).inv ⊗≫ (𝟙 W ⊗ₘ assocInv X Y Z) ◁ ((whiskerLeftEquivCounit W (assocUnit X Y Z).symm).inv ▷ (𝟙 W ⊗ₘ assoc X Y Z)) ⊗≫ (((𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ assoc X Y Z)) ◁ ((whiskerLeftEquivCounit W (syllepsis X (Y ⊗ Z))).inv ▷ ((𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ assoc X Y Z))) ≫ (whiskerLeftEquivCounit W (assocCounit X Y Z)).hom ▷ (((𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ≫ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X)) ≫ ((𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ assoc X Y Z)))) ⊗≫ ((𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ≫ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X)) ◁ (whiskerLeftEquivCounit W (assocCounit X Y Z)).hom ⊗≫ 𝟙 ((𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ≫ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X)) := by
        simp only [← whiskerLeft_comp, inv_hom_whiskerRight, whiskerLeft_id]
        bicategory
    _ = (whiskerLeftEquivCounit W (assocCounit X Y Z)).inv ⊗≫ (𝟙 W ⊗ₘ assocInv X Y Z) ◁ ((whiskerLeftEquivCounit W (assocUnit X Y Z).symm).inv ▷ (𝟙 W ⊗ₘ assoc X Y Z)) ⊗≫ ((whiskerLeftEquivCounit W (assocCounit X Y Z)).hom ▷ (𝟙 (W ⊗ (X ⊗ (Y ⊗ Z))) ≫ ((𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ assoc X Y Z))) ≫ 𝟙 (W ⊗ (X ⊗ (Y ⊗ Z))) ◁ ((whiskerLeftEquivCounit W (syllepsis X (Y ⊗ Z))).inv ▷ ((𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ assoc X Y Z)))) ⊗≫ ((𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ≫ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X)) ◁ (whiskerLeftEquivCounit W (assocCounit X Y Z)).hom ⊗≫ 𝟙 ((𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ≫ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X)) := by
        rw [whisker_exchange (whiskerLeftEquivCounit W (assocCounit X Y Z)).hom ((whiskerLeftEquivCounit W (syllepsis X (Y ⊗ Z))).inv ▷ ((𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ assoc X Y Z)))]
    _ = (whiskerLeftEquivCounit W (assocCounit X Y Z)).inv ⊗≫ (((𝟙 W ⊗ₘ assocInv X Y Z) ◁ (whiskerLeftEquivCounit W (assocUnit X Y Z).symm).inv ≫ (α_ (𝟙 W ⊗ₘ assocInv X Y Z) (𝟙 W ⊗ₘ assoc X Y Z) (𝟙 W ⊗ₘ assocInv X Y Z)).inv ≫ (whiskerLeftEquivCounit W (assocCounit X Y Z)).hom ▷ (𝟙 W ⊗ₘ assocInv X Y Z)) ▷ (𝟙 W ⊗ₘ assoc X Y Z)) ⊗≫ 𝟙 (W ⊗ (X ⊗ (Y ⊗ Z))) ◁ ((whiskerLeftEquivCounit W (syllepsis X (Y ⊗ Z))).inv ▷ ((𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ assoc X Y Z))) ⊗≫ ((𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ≫ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X)) ◁ (whiskerLeftEquivCounit W (assocCounit X Y Z)).hom ⊗≫ 𝟙 ((𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ≫ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X)) := by
        bicategory
    _ = (whiskerLeftEquivCounit W (assocCounit X Y Z)).inv ⊗≫ (((ρ_ (𝟙 W ⊗ₘ assocInv X Y Z)).hom ≫ (λ_ (𝟙 W ⊗ₘ assocInv X Y Z)).inv) ▷ (𝟙 W ⊗ₘ assoc X Y Z)) ⊗≫ 𝟙 (W ⊗ (X ⊗ (Y ⊗ Z))) ◁ ((whiskerLeftEquivCounit W (syllepsis X (Y ⊗ Z))).inv ▷ ((𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ assoc X Y Z))) ⊗≫ ((𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ≫ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X)) ◁ (whiskerLeftEquivCounit W (assocCounit X Y Z)).hom ⊗≫ 𝟙 ((𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ≫ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X)) := by
        rw [whiskerLeft_assocInv_triangle]
    _ = 𝟙 (𝟙 (W ⊗ (X ⊗ (Y ⊗ Z)))) ⊗≫ (𝟙 (W ⊗ (X ⊗ (Y ⊗ Z))) ◁ (whiskerLeftEquivCounit W (assocCounit X Y Z)).inv ≫ (whiskerLeftEquivCounit W (syllepsis X (Y ⊗ Z))).inv ▷ ((𝟙 W ⊗ₘ assocInv X Y Z) ≫ (𝟙 W ⊗ₘ assoc X Y Z))) ⊗≫ ((𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ≫ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X)) ◁ (whiskerLeftEquivCounit W (assocCounit X Y Z)).hom ⊗≫ 𝟙 ((𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ≫ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X)) := by
        bicategory
    _ = 𝟙 (𝟙 (W ⊗ (X ⊗ (Y ⊗ Z)))) ⊗≫ ((whiskerLeftEquivCounit W (syllepsis X (Y ⊗ Z))).inv ▷ 𝟙 (W ⊗ (X ⊗ (Y ⊗ Z))) ≫ ((𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ≫ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X)) ◁ (whiskerLeftEquivCounit W (assocCounit X Y Z)).inv) ⊗≫ ((𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ≫ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X)) ◁ (whiskerLeftEquivCounit W (assocCounit X Y Z)).hom ⊗≫ 𝟙 ((𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ≫ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X)) := by
        rw [whisker_exchange (whiskerLeftEquivCounit W (syllepsis X (Y ⊗ Z))).inv (whiskerLeftEquivCounit W (assocCounit X Y Z)).inv]
    _ = 𝟙 (𝟙 (W ⊗ (X ⊗ (Y ⊗ Z)))) ⊗≫ (whiskerLeftEquivCounit W (syllepsis X (Y ⊗ Z))).inv ⊗≫ (((𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ≫ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X)) ◁ (whiskerLeftEquivCounit W (assocCounit X Y Z)).inv ≫ ((𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ≫ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X)) ◁ (whiskerLeftEquivCounit W (assocCounit X Y Z)).hom) ⊗≫ 𝟙 ((𝟙 W ⊗ₘ braid X (Y ⊗ Z)) ≫ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X)) := by
        bicategory
    _ = _ := by
        simp only [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]
        bicategory

theorem whiskerLeftEquivCounit_assocUnit_symm_inv (W X Y Z : B) :
    (whiskerLeftEquivCounit W (assocUnit X Y Z).symm).inv = (whiskerLeftEquivUnit W (assocUnit X Y Z)).hom := by
  rw [whiskerLeftEquivCounit_symm_eq]; rfl

/-- The left triangle of the whiskered associator pair `(W ⊗ a, W ⊗ a•)`, inverse form. -/
theorem whiskerLeft_assoc_triangle (W X Y Z : B) :
    (𝟙 W ⊗ₘ assoc X Y Z) ◁ (whiskerLeftEquivCounit W (assocCounit X Y Z)).inv ≫ (α_ (𝟙 W ⊗ₘ assoc X Y Z) (𝟙 W ⊗ₘ assocInv X Y Z) (𝟙 W ⊗ₘ assoc X Y Z)).inv ≫ (whiskerLeftEquivCounit W (assocUnit X Y Z).symm).hom ▷ (𝟙 W ⊗ₘ assoc X Y Z) =
      (ρ_ (𝟙 W ⊗ₘ assoc X Y Z)).hom ≫ (λ_ (𝟙 W ⊗ₘ assoc X Y Z)).inv := by
  have tri := whiskerLeftEquiv_left_triangle W (assocUnit X Y Z) (assocCounit X Y Z) (assoc_left_triangle X Y Z)
  rw [← whiskerLeftEquivCounit_assocUnit_symm_inv] at tri
  rw [← cancel_epi ((whiskerLeftEquivCounit W (assocUnit X Y Z).symm).inv ▷ (𝟙 W ⊗ₘ assoc X Y Z) ≫ (α_ _ _ _).hom ≫ (𝟙 W ⊗ₘ assoc X Y Z) ◁ (whiskerLeftEquivCounit W (assocCounit X Y Z)).hom)]
  conv_rhs => rw [tri]
  simp only [Category.assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, inv_hom_whiskerRight]
  simp

/-- The bare whiskered syllepsis `(W ⊗ ν)⁻¹` is the whiskered S-form Bundle⁻¹ with its associator frames cancelled (S-form). -/
theorem whiskerLeftEquivCounit_syllepsis_inv_eq_hexSBundleW (W X Y Z : B) :
    (whiskerLeftEquivCounit W (syllepsis (X ⊗ Y) Z)).inv = (whiskerLeftEquivCounit W (assocUnit X Y Z).symm).inv ⊗≫ (𝟙 W ⊗ₘ assoc X Y Z) ◁ ((syllepsisHexSBundleW W X Y Z).inv ▷ (𝟙 W ⊗ₘ assocInv X Y Z)) ⊗≫ (whiskerLeftEquivCounit W (assocUnit X Y Z).symm).hom ▷ ((𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ≫ (𝟙 W ⊗ₘ assocInv Z X Y) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ braid Z (X ⊗ Y)) ≫ (𝟙 W ⊗ₘ assoc X Y Z) ≫ (𝟙 W ⊗ₘ assocInv X Y Z)) ⊗≫ ((𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ≫ (𝟙 W ⊗ₘ assocInv Z X Y) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ braid Z (X ⊗ Y))) ◁ (whiskerLeftEquivCounit W (assocUnit X Y Z).symm).hom ⊗≫ (𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ◁ ((whiskerLeftEquivCounit W (assocCounit Z X Y)).hom ▷ (𝟙 W ⊗ₘ braid Z (X ⊗ Y))) ⊗≫ 𝟙 ((𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ≫ (𝟙 W ⊗ₘ braid Z (X ⊗ Y))) := by
  symm
  calc _ = (whiskerLeftEquivCounit W (assocUnit X Y Z).symm).inv ⊗≫ (𝟙 W ⊗ₘ assoc X Y Z) ◁ ((whiskerLeftEquivCounit W (assocCounit X Y Z)).inv ▷ (𝟙 W ⊗ₘ assocInv X Y Z)) ⊗≫ ((𝟙 W ⊗ₘ assoc X Y Z) ≫ (𝟙 W ⊗ₘ assocInv X Y Z)) ◁ ((whiskerLeftEquivCounit W (syllepsis (X ⊗ Y) Z)).inv ▷ ((𝟙 W ⊗ₘ assoc X Y Z) ≫ (𝟙 W ⊗ₘ assocInv X Y Z))) ⊗≫ (((𝟙 W ⊗ₘ assoc X Y Z) ≫ (𝟙 W ⊗ₘ assocInv X Y Z)) ◁ (((𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ◁ ((whiskerLeftEquivCounit W (assocCounit Z X Y)).inv ▷ (𝟙 W ⊗ₘ braid Z (X ⊗ Y)))) ▷ ((𝟙 W ⊗ₘ assoc X Y Z) ≫ (𝟙 W ⊗ₘ assocInv X Y Z))) ≫ (whiskerLeftEquivCounit W (assocUnit X Y Z).symm).hom ▷ (((𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ≫ ((𝟙 W ⊗ₘ assocInv Z X Y) ≫ (𝟙 W ⊗ₘ assoc Z X Y)) ≫ (𝟙 W ⊗ₘ braid Z (X ⊗ Y))) ≫ ((𝟙 W ⊗ₘ assoc X Y Z) ≫ (𝟙 W ⊗ₘ assocInv X Y Z)))) ⊗≫ ((𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ≫ (𝟙 W ⊗ₘ assocInv Z X Y) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ braid Z (X ⊗ Y))) ◁ (whiskerLeftEquivCounit W (assocUnit X Y Z).symm).hom ⊗≫ (𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ◁ ((whiskerLeftEquivCounit W (assocCounit Z X Y)).hom ▷ (𝟙 W ⊗ₘ braid Z (X ⊗ Y))) ⊗≫ 𝟙 ((𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ≫ (𝟙 W ⊗ₘ braid Z (X ⊗ Y))) := by
        simp only [syllepsisHexSBundleW, compCounit₂, Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Iso.symm_inv]
        bicategory
    _ = (whiskerLeftEquivCounit W (assocUnit X Y Z).symm).inv ⊗≫ (𝟙 W ⊗ₘ assoc X Y Z) ◁ ((whiskerLeftEquivCounit W (assocCounit X Y Z)).inv ▷ (𝟙 W ⊗ₘ assocInv X Y Z)) ⊗≫ ((𝟙 W ⊗ₘ assoc X Y Z) ≫ (𝟙 W ⊗ₘ assocInv X Y Z)) ◁ ((whiskerLeftEquivCounit W (syllepsis (X ⊗ Y) Z)).inv ▷ ((𝟙 W ⊗ₘ assoc X Y Z) ≫ (𝟙 W ⊗ₘ assocInv X Y Z))) ⊗≫ ((whiskerLeftEquivCounit W (assocUnit X Y Z).symm).hom ▷ (((𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ≫ 𝟙 (W ⊗ (Z ⊗ (X ⊗ Y))) ≫ (𝟙 W ⊗ₘ braid Z (X ⊗ Y))) ≫ ((𝟙 W ⊗ₘ assoc X Y Z) ≫ (𝟙 W ⊗ₘ assocInv X Y Z))) ≫ 𝟙 (W ⊗ ((X ⊗ Y) ⊗ Z)) ◁ (((𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ◁ ((whiskerLeftEquivCounit W (assocCounit Z X Y)).inv ▷ (𝟙 W ⊗ₘ braid Z (X ⊗ Y)))) ▷ ((𝟙 W ⊗ₘ assoc X Y Z) ≫ (𝟙 W ⊗ₘ assocInv X Y Z)))) ⊗≫ ((𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ≫ (𝟙 W ⊗ₘ assocInv Z X Y) ≫ (𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ braid Z (X ⊗ Y))) ◁ (whiskerLeftEquivCounit W (assocUnit X Y Z).symm).hom ⊗≫ (𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ◁ ((whiskerLeftEquivCounit W (assocCounit Z X Y)).hom ▷ (𝟙 W ⊗ₘ braid Z (X ⊗ Y))) ⊗≫ 𝟙 ((𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ≫ (𝟙 W ⊗ₘ braid Z (X ⊗ Y))) := by
        rw [whisker_exchange (whiskerLeftEquivCounit W (assocUnit X Y Z).symm).hom (((𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ◁ ((whiskerLeftEquivCounit W (assocCounit Z X Y)).inv ▷ (𝟙 W ⊗ₘ braid Z (X ⊗ Y)))) ▷ ((𝟙 W ⊗ₘ assoc X Y Z) ≫ (𝟙 W ⊗ₘ assocInv X Y Z)))]
    _ = (whiskerLeftEquivCounit W (assocUnit X Y Z).symm).inv ⊗≫ (𝟙 W ⊗ₘ assoc X Y Z) ◁ ((whiskerLeftEquivCounit W (assocCounit X Y Z)).inv ▷ (𝟙 W ⊗ₘ assocInv X Y Z)) ⊗≫ ((𝟙 W ⊗ₘ assoc X Y Z) ≫ (𝟙 W ⊗ₘ assocInv X Y Z)) ◁ ((whiskerLeftEquivCounit W (syllepsis (X ⊗ Y) Z)).inv ▷ ((𝟙 W ⊗ₘ assoc X Y Z) ≫ (𝟙 W ⊗ₘ assocInv X Y Z))) ⊗≫ (whiskerLeftEquivCounit W (assocUnit X Y Z).symm).hom ▷ (((𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ≫ 𝟙 (W ⊗ (Z ⊗ (X ⊗ Y))) ≫ (𝟙 W ⊗ₘ braid Z (X ⊗ Y))) ≫ ((𝟙 W ⊗ₘ assoc X Y Z) ≫ (𝟙 W ⊗ₘ assocInv X Y Z))) ⊗≫ (((𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ◁ ((whiskerLeftEquivCounit W (assocCounit Z X Y)).inv ▷ (𝟙 W ⊗ₘ braid Z (X ⊗ Y)))) ▷ ((𝟙 W ⊗ₘ assoc X Y Z) ≫ (𝟙 W ⊗ₘ assocInv X Y Z)) ≫ ((𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ≫ ((𝟙 W ⊗ₘ assocInv Z X Y) ≫ (𝟙 W ⊗ₘ assoc Z X Y)) ≫ (𝟙 W ⊗ₘ braid Z (X ⊗ Y))) ◁ (whiskerLeftEquivCounit W (assocUnit X Y Z).symm).hom) ⊗≫ (𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ◁ ((whiskerLeftEquivCounit W (assocCounit Z X Y)).hom ▷ (𝟙 W ⊗ₘ braid Z (X ⊗ Y))) ⊗≫ 𝟙 ((𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ≫ (𝟙 W ⊗ₘ braid Z (X ⊗ Y))) := by
        bicategory
    _ = (whiskerLeftEquivCounit W (assocUnit X Y Z).symm).inv ⊗≫ (𝟙 W ⊗ₘ assoc X Y Z) ◁ ((whiskerLeftEquivCounit W (assocCounit X Y Z)).inv ▷ (𝟙 W ⊗ₘ assocInv X Y Z)) ⊗≫ ((𝟙 W ⊗ₘ assoc X Y Z) ≫ (𝟙 W ⊗ₘ assocInv X Y Z)) ◁ ((whiskerLeftEquivCounit W (syllepsis (X ⊗ Y) Z)).inv ▷ ((𝟙 W ⊗ₘ assoc X Y Z) ≫ (𝟙 W ⊗ₘ assocInv X Y Z))) ⊗≫ (whiskerLeftEquivCounit W (assocUnit X Y Z).symm).hom ▷ (((𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ≫ 𝟙 (W ⊗ (Z ⊗ (X ⊗ Y))) ≫ (𝟙 W ⊗ₘ braid Z (X ⊗ Y))) ≫ ((𝟙 W ⊗ₘ assoc X Y Z) ≫ (𝟙 W ⊗ₘ assocInv X Y Z))) ⊗≫ (((𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ≫ 𝟙 (W ⊗ (Z ⊗ (X ⊗ Y))) ≫ (𝟙 W ⊗ₘ braid Z (X ⊗ Y))) ◁ (whiskerLeftEquivCounit W (assocUnit X Y Z).symm).hom ≫ ((𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ◁ ((whiskerLeftEquivCounit W (assocCounit Z X Y)).inv ▷ (𝟙 W ⊗ₘ braid Z (X ⊗ Y)))) ▷ 𝟙 (W ⊗ ((X ⊗ Y) ⊗ Z))) ⊗≫ (𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ◁ ((whiskerLeftEquivCounit W (assocCounit Z X Y)).hom ▷ (𝟙 W ⊗ₘ braid Z (X ⊗ Y))) ⊗≫ 𝟙 ((𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ≫ (𝟙 W ⊗ₘ braid Z (X ⊗ Y))) := by
        rw [← whisker_exchange ((𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ◁ ((whiskerLeftEquivCounit W (assocCounit Z X Y)).inv ▷ (𝟙 W ⊗ₘ braid Z (X ⊗ Y)))) (whiskerLeftEquivCounit W (assocUnit X Y Z).symm).hom]
    _ = (whiskerLeftEquivCounit W (assocUnit X Y Z).symm).inv ⊗≫ (𝟙 W ⊗ₘ assoc X Y Z) ◁ ((whiskerLeftEquivCounit W (assocCounit X Y Z)).inv ▷ (𝟙 W ⊗ₘ assocInv X Y Z)) ⊗≫ ((𝟙 W ⊗ₘ assoc X Y Z) ≫ (𝟙 W ⊗ₘ assocInv X Y Z)) ◁ ((whiskerLeftEquivCounit W (syllepsis (X ⊗ Y) Z)).inv ▷ ((𝟙 W ⊗ₘ assoc X Y Z) ≫ (𝟙 W ⊗ₘ assocInv X Y Z))) ⊗≫ (whiskerLeftEquivCounit W (assocUnit X Y Z).symm).hom ▷ (((𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ≫ 𝟙 (W ⊗ (Z ⊗ (X ⊗ Y))) ≫ (𝟙 W ⊗ₘ braid Z (X ⊗ Y))) ≫ ((𝟙 W ⊗ₘ assoc X Y Z) ≫ (𝟙 W ⊗ₘ assocInv X Y Z))) ⊗≫ ((𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ≫ 𝟙 (W ⊗ (Z ⊗ (X ⊗ Y))) ≫ (𝟙 W ⊗ₘ braid Z (X ⊗ Y))) ◁ (whiskerLeftEquivCounit W (assocUnit X Y Z).symm).hom ⊗≫ ((𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ◁ ((whiskerLeftEquivCounit W (assocCounit Z X Y)).inv ▷ (𝟙 W ⊗ₘ braid Z (X ⊗ Y))) ≫ (𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ◁ ((whiskerLeftEquivCounit W (assocCounit Z X Y)).hom ▷ (𝟙 W ⊗ₘ braid Z (X ⊗ Y)))) ⊗≫ 𝟙 ((𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ≫ (𝟙 W ⊗ₘ braid Z (X ⊗ Y))) := by
        bicategory
    _ = (whiskerLeftEquivCounit W (assocUnit X Y Z).symm).inv ⊗≫ (𝟙 W ⊗ₘ assoc X Y Z) ◁ ((whiskerLeftEquivCounit W (assocCounit X Y Z)).inv ▷ (𝟙 W ⊗ₘ assocInv X Y Z)) ⊗≫ (((𝟙 W ⊗ₘ assoc X Y Z) ≫ (𝟙 W ⊗ₘ assocInv X Y Z)) ◁ ((whiskerLeftEquivCounit W (syllepsis (X ⊗ Y) Z)).inv ▷ ((𝟙 W ⊗ₘ assoc X Y Z) ≫ (𝟙 W ⊗ₘ assocInv X Y Z))) ≫ (whiskerLeftEquivCounit W (assocUnit X Y Z).symm).hom ▷ (((𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ≫ (𝟙 W ⊗ₘ braid Z (X ⊗ Y))) ≫ ((𝟙 W ⊗ₘ assoc X Y Z) ≫ (𝟙 W ⊗ₘ assocInv X Y Z)))) ⊗≫ ((𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ≫ (𝟙 W ⊗ₘ braid Z (X ⊗ Y))) ◁ (whiskerLeftEquivCounit W (assocUnit X Y Z).symm).hom ⊗≫ 𝟙 ((𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ≫ (𝟙 W ⊗ₘ braid Z (X ⊗ Y))) := by
        simp only [← whiskerLeft_comp, inv_hom_whiskerRight, whiskerLeft_id]
        bicategory
    _ = (whiskerLeftEquivCounit W (assocUnit X Y Z).symm).inv ⊗≫ (𝟙 W ⊗ₘ assoc X Y Z) ◁ ((whiskerLeftEquivCounit W (assocCounit X Y Z)).inv ▷ (𝟙 W ⊗ₘ assocInv X Y Z)) ⊗≫ ((whiskerLeftEquivCounit W (assocUnit X Y Z).symm).hom ▷ (𝟙 (W ⊗ ((X ⊗ Y) ⊗ Z)) ≫ ((𝟙 W ⊗ₘ assoc X Y Z) ≫ (𝟙 W ⊗ₘ assocInv X Y Z))) ≫ 𝟙 (W ⊗ ((X ⊗ Y) ⊗ Z)) ◁ ((whiskerLeftEquivCounit W (syllepsis (X ⊗ Y) Z)).inv ▷ ((𝟙 W ⊗ₘ assoc X Y Z) ≫ (𝟙 W ⊗ₘ assocInv X Y Z)))) ⊗≫ ((𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ≫ (𝟙 W ⊗ₘ braid Z (X ⊗ Y))) ◁ (whiskerLeftEquivCounit W (assocUnit X Y Z).symm).hom ⊗≫ 𝟙 ((𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ≫ (𝟙 W ⊗ₘ braid Z (X ⊗ Y))) := by
        rw [whisker_exchange (whiskerLeftEquivCounit W (assocUnit X Y Z).symm).hom ((whiskerLeftEquivCounit W (syllepsis (X ⊗ Y) Z)).inv ▷ ((𝟙 W ⊗ₘ assoc X Y Z) ≫ (𝟙 W ⊗ₘ assocInv X Y Z)))]
    _ = (whiskerLeftEquivCounit W (assocUnit X Y Z).symm).inv ⊗≫ (((𝟙 W ⊗ₘ assoc X Y Z) ◁ (whiskerLeftEquivCounit W (assocCounit X Y Z)).inv ≫ (α_ (𝟙 W ⊗ₘ assoc X Y Z) (𝟙 W ⊗ₘ assocInv X Y Z) (𝟙 W ⊗ₘ assoc X Y Z)).inv ≫ (whiskerLeftEquivCounit W (assocUnit X Y Z).symm).hom ▷ (𝟙 W ⊗ₘ assoc X Y Z)) ▷ (𝟙 W ⊗ₘ assocInv X Y Z)) ⊗≫ 𝟙 (W ⊗ ((X ⊗ Y) ⊗ Z)) ◁ ((whiskerLeftEquivCounit W (syllepsis (X ⊗ Y) Z)).inv ▷ ((𝟙 W ⊗ₘ assoc X Y Z) ≫ (𝟙 W ⊗ₘ assocInv X Y Z))) ⊗≫ ((𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ≫ (𝟙 W ⊗ₘ braid Z (X ⊗ Y))) ◁ (whiskerLeftEquivCounit W (assocUnit X Y Z).symm).hom ⊗≫ 𝟙 ((𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ≫ (𝟙 W ⊗ₘ braid Z (X ⊗ Y))) := by
        bicategory
    _ = (whiskerLeftEquivCounit W (assocUnit X Y Z).symm).inv ⊗≫ (((ρ_ (𝟙 W ⊗ₘ assoc X Y Z)).hom ≫ (λ_ (𝟙 W ⊗ₘ assoc X Y Z)).inv) ▷ (𝟙 W ⊗ₘ assocInv X Y Z)) ⊗≫ 𝟙 (W ⊗ ((X ⊗ Y) ⊗ Z)) ◁ ((whiskerLeftEquivCounit W (syllepsis (X ⊗ Y) Z)).inv ▷ ((𝟙 W ⊗ₘ assoc X Y Z) ≫ (𝟙 W ⊗ₘ assocInv X Y Z))) ⊗≫ ((𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ≫ (𝟙 W ⊗ₘ braid Z (X ⊗ Y))) ◁ (whiskerLeftEquivCounit W (assocUnit X Y Z).symm).hom ⊗≫ 𝟙 ((𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ≫ (𝟙 W ⊗ₘ braid Z (X ⊗ Y))) := by
        rw [whiskerLeft_assoc_triangle]
    _ = 𝟙 (𝟙 (W ⊗ ((X ⊗ Y) ⊗ Z))) ⊗≫ (𝟙 (W ⊗ ((X ⊗ Y) ⊗ Z)) ◁ (whiskerLeftEquivCounit W (assocUnit X Y Z).symm).inv ≫ (whiskerLeftEquivCounit W (syllepsis (X ⊗ Y) Z)).inv ▷ ((𝟙 W ⊗ₘ assoc X Y Z) ≫ (𝟙 W ⊗ₘ assocInv X Y Z))) ⊗≫ ((𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ≫ (𝟙 W ⊗ₘ braid Z (X ⊗ Y))) ◁ (whiskerLeftEquivCounit W (assocUnit X Y Z).symm).hom ⊗≫ 𝟙 ((𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ≫ (𝟙 W ⊗ₘ braid Z (X ⊗ Y))) := by
        bicategory
    _ = 𝟙 (𝟙 (W ⊗ ((X ⊗ Y) ⊗ Z))) ⊗≫ ((whiskerLeftEquivCounit W (syllepsis (X ⊗ Y) Z)).inv ▷ 𝟙 (W ⊗ ((X ⊗ Y) ⊗ Z)) ≫ ((𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ≫ (𝟙 W ⊗ₘ braid Z (X ⊗ Y))) ◁ (whiskerLeftEquivCounit W (assocUnit X Y Z).symm).inv) ⊗≫ ((𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ≫ (𝟙 W ⊗ₘ braid Z (X ⊗ Y))) ◁ (whiskerLeftEquivCounit W (assocUnit X Y Z).symm).hom ⊗≫ 𝟙 ((𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ≫ (𝟙 W ⊗ₘ braid Z (X ⊗ Y))) := by
        rw [whisker_exchange (whiskerLeftEquivCounit W (syllepsis (X ⊗ Y) Z)).inv (whiskerLeftEquivCounit W (assocUnit X Y Z).symm).inv]
    _ = 𝟙 (𝟙 (W ⊗ ((X ⊗ Y) ⊗ Z))) ⊗≫ (whiskerLeftEquivCounit W (syllepsis (X ⊗ Y) Z)).inv ⊗≫ (((𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ≫ (𝟙 W ⊗ₘ braid Z (X ⊗ Y))) ◁ (whiskerLeftEquivCounit W (assocUnit X Y Z).symm).inv ≫ ((𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ≫ (𝟙 W ⊗ₘ braid Z (X ⊗ Y))) ◁ (whiskerLeftEquivCounit W (assocUnit X Y Z).symm).hom) ⊗≫ 𝟙 ((𝟙 W ⊗ₘ braid (X ⊗ Y) Z) ≫ (𝟙 W ⊗ₘ braid Z (X ⊗ Y))) := by
        bicategory
    _ = _ := by
        simp only [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]
        bicategory

end BraidedMonoidalBicategory
end Cattrace
