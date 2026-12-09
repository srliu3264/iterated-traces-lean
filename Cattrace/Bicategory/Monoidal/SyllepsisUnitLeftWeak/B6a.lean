import Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeak.B4

/-!
# Region B6a: the loop at `Q ⊙ Q' ⊙ (I⊗b'^•) ⊙ L_{Z⊗I} ⊙ R_Z` — the two halves cancel

Part module of DAG node `lem_syllepsis_unit_left_weak` (G1 hand SU2, 2026-11-18; `PAPER_W.md` §7.4, the loop at its innermost base).
`braidUnitLoop₃`: `β ; (α₀ ▷ (L_{Z⊗I} ⊙ R_Z)) = 𝟙` — the ζ-half `β = ε_Q ▷ …` (B4) against the u-half `α₀ = ε_Q⁻¹ ▷ (I⊗b'^•)` (B3c). Conventions as in
`SyllepsisUnitLeftWeak`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- **The loop at `Q ⊙ Q' ⊙ (I⊗b'^•) ⊙ L_{Z⊗I} ⊙ R_Z` is the identity**: `β ; (α₀ ▷ (L_{Z⊗I} ⊙ R_Z)) = 𝟙` (`PAPER_W.md` §7.4). -/
theorem braidUnitLoop₃ (Z : B) :
    (𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ hexRSrc Z (unitObj B) (unitObj B)) ≫ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z))) ⊗≫ (hexSSrc (unitObj B) (unitObj B) Z ≫ hexRSrc Z (unitObj B) (unitObj B)) ◁ ((lunitNat (braidInv Z (unitObj B))).hom ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((assoc Z (unitObj B) (unitObj B) ≫ braid Z ((unitObj B) ⊗ (unitObj B))) ◁ (((leftTwoUnitor (unitObj B) Z).inv ▷ braidInv Z (unitObj B)) ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (assoc Z (unitObj B) (unitObj B) ◁ (((braidNat (𝟙 Z) (lunit (unitObj B))).inv ▷ braidInv Z (unitObj B)) ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((assoc Z (unitObj B) (unitObj B) ≫ (𝟙 Z ⊗ₘ lunit (unitObj B))) ◁ ((braidUnit Z (unitObj B)).inv ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((middleTwoUnitor Z (unitObj B)).inv ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (runitNat (runit Z)).hom ⊗≫
        (braidUnitOmegaIso Z).inv ▷ runit Z ⊗≫
        (lunit ((unitObj B) ⊗ Z) ◁ (syllepsisMate (unitObj B) Z).hom) ▷ runit Z ⊗≫
        (lunitNat (braidInv Z (unitObj B))).inv ▷ runit Z ⊗≫ 𝟙 ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z))) ⊗≫
        (𝟙 (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ⊗≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocCounit (unitObj B) Z (unitObj B)).inv ⊗≫
          (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocInv (unitObj B) Z (unitObj B) ◁ ((whiskerRightEquivUnit (braidUnit (unitObj B) Z) (unitObj B)).hom ▷ assoc (unitObj B) Z (unitObj B))) ⊗≫
          (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocInv (unitObj B) Z (unitObj B) ◁ ((tensorRightIso₁₁ (syllepsisMate (unitObj B) Z).symm (unitObj B)).inv ▷ ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)))) ⊗≫
          ((hexRRev Z (unitObj B) (unitObj B)).inv ≫ (assocInv (unitObj B) (unitObj B) Z ◁ ((syllepsisMate ((unitObj B) ⊗ (unitObj B)) Z).inv ▷ assocInv Z (unitObj B) (unitObj B)))) ▷ ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ⊗≫
          hexSSrc (unitObj B) (unitObj B) Z ◁ ((tensorRightIso₁₁ (syllepsisMateInv (unitObj B) Z) (unitObj B)).hom ▷ assoc (unitObj B) Z (unitObj B)) ⊗≫
          hexSSrc (unitObj B) (unitObj B) Z ◁ (((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ◁ (whiskerLeftEquivUnit (unitObj B) (braidUnit Z (unitObj B))).hom) ⊗≫
          hexSSrc (unitObj B) (unitObj B) Z ◁ ((hexR Z (unitObj B) (unitObj B)).inv ▷ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B))) ⊗≫ 𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ hexRSrc Z (unitObj B) (unitObj B)) ≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)))) ▷ (lunit (Z ⊗ (unitObj B)) ≫ runit Z) ⊗≫
        𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ hexRSrc Z (unitObj B) (unitObj B)) ≫ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z))) =
      𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ hexRSrc Z (unitObj B) (unitObj B)) ≫ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z))) := by
  rw [braidUnitZetaHalf_eq_counit, braidUnitUHalf_eq_counit_inv]
  calc _ = 𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ hexRSrc Z (unitObj B) (unitObj B)) ≫ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z))) ⊗≫
          ((hexSSrcSyllepsisCounit Z).hom ▷ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)) ≫ (hexSSrcSyllepsisCounit Z).inv ▷ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z))) ⊗≫ 𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ hexRSrc Z (unitObj B) (unitObj B)) ≫ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z))) := by
        bicategory
    _ = _ := by
        rw [hom_inv_whiskerRight]; all_goals bicategory

end BraidedMonoidalBicategory
end Cattrace
