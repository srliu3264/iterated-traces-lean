import Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeak.Heads
import Cattrace.Bicategory.Monoidal.Weak.SyllepsisMateInverse

/-!
# The u-side segment of (W) with the tail collapsed, and the right side of (W) in the mate-inverse form

Part module of DAG node `lem_syllepsis_unit_left_weak` (G1 hand SU2, 2026-11-17). Imports the Heads part (`braidUnitUPsi_eq_heads`, BB) and G4's
kit `Weak.SyllepsisMateInverse` (`syllepsisMateInv`, `braid_whiskerLeft_syllepsisMateInv_comp_unit_inv`).

* `braidUnitUPsi_eq_omega_tail`: `Ψ_Z = (L_b⁻¹ ▷ R_Z) ; ((I⊗b) ◁ L_{R_Z}⁻¹) ; (Head ▷ L_Z) ; ((Ω_Z⁻¹ ▷ b^•) ▷ L_Z) ; ((L ◁ (η^b)⁻¹) ▷ L_Z)` up to the
  structure cells of `B` — `braidUnitUPsi_eq_heads` with `Φ_Z = Head ; (Ω⁻¹ ▷ b^•) ; (L ◁ η⁻¹) ; r° ; θ₁⁻¹` (`braidUnitUPhi_eq_omega`) and the tail's
  `θ₁⁻¹ ▷ L_Z ; L_{L_Z} = 𝟙`, since `θ₁ ▷ L_Z = L_{L_Z}` (`Bicategory.whiskerRight_rightCancel` with the left triangle of the adjoint equivalence `L_Z`;
  `lem_whisker_cancel_equivalence_section`). This is the whole u-side of (W) after `Ω⁻¹ ▷ R_Z` (PAPER_W.md §2, §6): the hexagon `S_{I,I,Z}` sits in `Head`.
* `syllepsis_whiskerRight_lunit_eq_mateInv`: the right side's `(ν_{I,Z} ▷ L_Z) ; l° = (((b ◁ v̄⁻¹) ; (η^b_{I,Z})⁻¹) ▷ L_Z) ; l°` with `v̄ = syllepsisMateInv I Z :
  b^•_{I,Z} ≅ b_{Z,I}` — G4's `braid_whiskerLeft_syllepsisMateInv_comp_unit_inv I Z` (no symmetry axiom): the `(η^b_{I,Z})⁻¹` is the one the u-side tail
  carries (`L ◁ η⁻¹` above), so the two sides of (W) end alike; what is left to match is `v̄⁻¹` against the ζ-segment and `Head`'s `v`'s (regions B5, B4, B3).

Binders: the braided data (`BraidedMonoidalBicategoryHexStructWeak`) for the first, the sylleptic data for the second; no axiom is used here.
Conventions as in `SyllepsisUnitLeftWeak`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section USide

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- `θ₁^Z ▷ L_Z = L_{L_Z}`: the right cancellation along the adjoint equivalence `L_Z` is a section of the right whiskering
(`Bicategory.whiskerRight_rightCancel` with the left triangle identity of `L_Z`). -/
theorem lunitRightCancel_whiskerRight_lunit (Z : B) :
    (lunitRightCancel Z).hom ▷ lunit Z = (lunitNat (lunit Z)).hom :=
  Bicategory.whiskerRight_rightCancel (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) Z)
    (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) Z) ((lunitEquiv B).app Z).left_triangle_hom
    (lunitNat (lunit Z)).hom

/-- **`Ψ_Z` with `Φ_Z` through `Ω_Z` and the tail collapsed**: `Ψ_Z = (L_b⁻¹ ▷ R_Z) ; ((I⊗b) ◁ L_{R_Z}⁻¹) ; (Head ▷ L_Z) ; ((Ω⁻¹ ▷ b^•) ▷ L_Z) ;
((L ◁ (η^b)⁻¹) ▷ L_Z)` up to the structure cells of `B` — the `θ₁⁻¹ ▷ L_Z` of `Φ_Z`'s tail cancels against `L_{L_Z}` (`lunitRightCancel_whiskerRight_lunit`). -/
theorem braidUnitUPsi_eq_omega_tail (Z : B) :
    braidUnitUPsi Z =
      𝟙 (lunit (unitObj B ⊗ Z) ≫ (braid (unitObj B) Z ≫ runit Z)) ⊗≫
        (lunitNat (braid (unitObj B) Z)).inv ▷ runit Z ⊗≫
        (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) Z) ◁ (lunitNat (runit Z)).inv ⊗≫
        (braidUnitUPhiHead Z).hom ▷ lunit Z ⊗≫
        ((braidUnitOmegaIso Z).inv ▷ braidInv (unitObj B) Z) ▷ lunit Z ⊗≫
        (lunit (unitObj B ⊗ Z) ◁ (braidUnit (unitObj B) Z).inv) ▷ lunit Z ⊗≫
        𝟙 (lunit (unitObj B ⊗ Z) ≫ lunit Z) := by
  rw [braidUnitUPsi_eq_heads, braidUnitUPhi_eq_omega, ← lunitRightCancel_whiskerRight_lunit]
  simp only [bicategoricalComp, comp_whiskerRight, Category.assoc]
  bicategory
  all_goals simp [inv_hom_whiskerRight]

end USide

section RightSide

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- **The right side of (W) in the mate-inverse form**: `(ν_{I,Z} ▷ L_Z) ; l° = (((b ◁ v̄⁻¹) ; (η^b_{I,Z})⁻¹) ▷ L_Z) ; l°` with
`v̄ = syllepsisMateInv I Z` (G4's `braid_whiskerLeft_syllepsisMateInv_comp_unit_inv`, no symmetry axiom). -/
theorem syllepsis_whiskerRight_lunit_eq_mateInv (Z : B) :
    (syllepsis (unitObj B) Z).hom ▷ lunit Z ≫ (λ_ (lunit Z)).hom =
      (braid (unitObj B) Z ◁ (syllepsisMateInv (unitObj B) Z).inv ≫ (braidUnit (unitObj B) Z).inv) ▷ lunit Z ≫
        (λ_ (lunit Z)).hom := by
  rw [braid_whiskerLeft_syllepsisMateInv_comp_unit_inv]

end RightSide

end BraidedMonoidalBicategory
end Cattrace
