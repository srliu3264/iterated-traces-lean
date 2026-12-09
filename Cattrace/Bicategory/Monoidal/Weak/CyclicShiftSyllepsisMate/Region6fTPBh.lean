import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3GBv
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.PentRevVariationRoundTrips
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT12

/-!
# Region 6fTPBh: the head identity of brick PB'Θ, in place

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand RB, 2026-11-18; DESIGN57.md §7.5.D''Θ pair 4, brick PB'Θ, `thetaPBpLHS_eq_frame` of Region6fTPB). The kill's unit `(whiskerLeftEquivUnit R (assocUnit S' S R'))⁻¹` under `R ⊗ a•_{S',S,R'}` — it kills `R ⊗ a_{S',S,R'}` and the hexagon's `R ⊗ a•_{S',S,R'}` — is the counit `whiskerLeftEquivCounit R (assocCounit S' S R')` on the first two letters, the hexagon's letter untouched: the right triangle of `R ⊗ a ⊣ R ⊗ a•` (`counit_hom_whiskerRight_of_triangle`, `whiskerLeftEquiv_assocInv_left_triangle R S' S R'`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- (PB'Θ-head) `(R ⊗ a•_{S',S,R'}) ◁ ((R ⊗ η_{S',S,R'})⁻¹ ▷ rest) = (R ⊗ ε_{S',S,R'}) ▷ ((R ⊗ a•_{S',S,R'}) ≫ rest)`. -/
theorem tpb_head (R R' S S' : B) :
    ((𝟙 R ⊗ₘ assocInv S' S R')) ◁ (((whiskerLeftEquivUnit R (assocUnit S' S R')).inv) ▷ ((𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R' ⊗ R) S' S)) =
    𝟙 _ ⊗≫ ((whiskerLeftEquivCounit R (assocCounit S' S R')).hom) ▷ ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R' ⊗ R) S' S) ⊗≫ 𝟙 _ := by
  have h := counit_hom_whiskerRight_of_triangle (whiskerLeftEquivUnit R (assocUnit S' S R')) (whiskerLeftEquivCounit R (assocCounit S' S R'))
    (whiskerLeftEquiv_assocInv_left_triangle R S' S R')
  have h' : (𝟙 R ⊗ₘ assocInv S' S R') ◁ (whiskerLeftEquivUnit R (assocUnit S' S R')).inv =
      (α_ _ _ _).inv ≫ (whiskerLeftEquivCounit R (assocCounit S' S R')).hom ▷ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
    rw [h]; simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Iso.hom_inv_id, Category.comp_id]
  calc _ = 𝟙 _ ⊗≫ ((𝟙 R ⊗ₘ assocInv S' S R') ◁ (whiskerLeftEquivUnit R (assocUnit S' S R')).inv) ▷ ((𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R' ⊗ R) S' S) ⊗≫ 𝟙 _ := by
          bicategory
    _ = _ := by
          rw [h']
          bicategory


end BraidedMonoidalBicategory
end Cattrace
