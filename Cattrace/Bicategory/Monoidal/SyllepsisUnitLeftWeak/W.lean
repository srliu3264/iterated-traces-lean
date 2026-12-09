import Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeakBricks
import Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeak.B6d

/-!
# (W): the whiskered claim of `lem_syllepsis_unit_left_weak` — the target of regions B3–B6

Part module of DAG node `lem_syllepsis_unit_left_weak` (G1 hand SU2, 2026-11-17). The statement below is, word for word, the hypothesis `h` of the
landed `syllepsis_unit_left_weak_of_whiskered` (region B1, `Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeakBricks`): the claim
`a° ; (b ◁ ζ_Z) ; u_Z = (ν_{I,Z} ▷ L_Z) ; l°` whiskered on the left by `L_{I⊗Z}`, with `L_{I⊗Z} ◁ u_Z = Ψ_Z` and `(L_{I⊗Z} ⊙ b) ◁ ζ_Z = Ω_Z ; (Q ◁ Ψ'_Z) ; Ω_Z⁻¹`
substituted, so that `u_Z` and `ζ_Z` no longer occur: an equation of `B(I ⊗ (I ⊗ Z), Z)` between `L_{I⊗Z} ⊙ ((b ⊙ b') ⊙ L_Z)` and `L_{I⊗Z} ⊙ L_Z` in the
cells `Ω_Z`, `Ψ'_Z` (the hexagon `R_{Z,I,I}` and the λ-dressing of `ζ_Z`), `Ψ_Z` (the hexagon `S_{I,I,Z}` and the ρ-dressing of `u_Z`) and `ν_{I,Z}`.
Once proved, `syllepsis_unit_left_weak Z := syllepsis_unit_left_weak_of_whiskered Z (syllepsis_unit_left_weak_W Z)` closes the node.

The proof is regions B2–B6 of the node (`lean/.sandbox/G1/direct_plans/SU2/PLAN.md` §2; the paper derivation `PAPER_W.md`): B2 the sylleptic axiom (3)
at `(I, I, Z)` in `Φ_Z` (`braidUnitUPhiHead_eq_sylleptic`), B3 the reversal `R^•_{Z,I,I}` and the cancellation of the hexagon `R_{Z,I,I}`, B5 the five
syllepsis cells against `ν_{I,Z}` (`lem_syllepsis_mate_unit_transport`, G4's `syllepsisMateInv`), B4a the braiding's pseudonaturality at the unit 1-cells
(`braidNat_natural (𝟙 (𝟙 Z)) υ_I`, G4's `braidInvNat_eq_vmate`), B4b the three unit identities (`unit_identity_rho_mu_upsilon_weak Z`,
`unit_identity_lambda_mu_upsilon Z`, `unit_identity_lambda_rho_naturality Z`), B6 the assembly. BINDER: the sylleptic AXIOMS class
`SyllepticMonoidalBicategoryWeak` (Stay's axiom (3) is used in B2; (W) is a coherence law for `ν` that the data alone does not imply — BB's finding,
2026-11-17 21:03Z); the reduction `syllepsis_unit_left_weak_of_whiskered` stays over the data class, and `_of_W` below inherits the axioms binder. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryWeak B]

/-- **(W)** — the hypothesis of `syllepsis_unit_left_weak_of_whiskered`, as a named theorem: the target of regions B3–B6 of
`lem_syllepsis_unit_left_weak`. PROOF (`PAPER_W.md` §7.3): with `Ψ'_Z` split (`braidUnitZetaPsi_eq_split`), `Ψ_Z` in slide form (`braidUnitUPsi_eq_slide`),
`UDress` through `v̄` (`braidUnitUDress_eq_mateInv`) and the right side through `v̄` (`syllepsis_whiskerRight_lunit_eq_mateInv`), the left side is
`Ω ▷ … ; (LOOP) ; ((Q ⊙ R_{Z⊗I}) ◁ v̄⁻¹ ; Ω⁻¹ ▷ b^•) ▷ L_Z ; (L ◁ (η^b)⁻¹) ▷ L_Z`; the loop is the identity (`braidUnitLoop₀`, B6d, which rests on the
u-half B3 and the ζ-half B4), `v̄⁻¹` passes `Ω⁻¹` by the interchange law, `Ω ; Ω⁻¹` cancels, and what is left is the right side. -/
theorem syllepsis_unit_left_weak_W (Z : B) :
    lunit (unitObj B ⊗ Z) ◁ (α_ (braid (unitObj B) Z) (braid Z (unitObj B)) (lunit Z)).hom ≫
        (α_ (lunit (unitObj B ⊗ Z)) (braid (unitObj B) Z) (braid Z (unitObj B) ≫ lunit Z)).inv ≫
        (braidUnitOmegaIso Z).hom ▷ (braid Z (unitObj B) ≫ lunit Z) ≫
        (α_ (hexSSrc (unitObj B) (unitObj B) Z) (runit (Z ⊗ unitObj B)) (braid Z (unitObj B) ≫ lunit Z)).hom ≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ braidUnitZetaPsi Z ≫
        (α_ (hexSSrc (unitObj B) (unitObj B) Z) (runit (Z ⊗ unitObj B)) (runit Z)).inv ≫
        (braidUnitOmegaIso Z).inv ▷ runit Z ≫
        (α_ (lunit (unitObj B ⊗ Z)) (braid (unitObj B) Z) (runit Z)).hom ≫
        braidUnitUPsi Z =
      lunit (unitObj B ⊗ Z) ◁ ((syllepsis (unitObj B) Z).hom ▷ lunit Z ≫ (λ_ (lunit Z)).hom) := by
  rw [braidUnitZetaPsi_eq_split, braidUnitUPsi_eq_slide, braidUnitUDress_eq_mateInv, syllepsis_whiskerRight_lunit_eq_mateInv]
  calc _ = 𝟙 (lunit ((unitObj B) ⊗ Z) ≫ ((braid (unitObj B) Z ≫ (braid Z (unitObj B))) ≫ lunit Z)) ⊗≫ (braidUnitOmegaIso Z).hom ▷ ((braid Z (unitObj B)) ≫ lunit Z) ⊗≫ (𝟙 (hexSSrc (unitObj B) (unitObj B) Z ≫ (runit (Z ⊗ (unitObj B)) ≫ ((braid Z (unitObj B)) ≫ lunit Z))) ⊗≫ hexSSrc (unitObj B) (unitObj B) Z ◁ ((runitNat (braid Z (unitObj B))).inv ▷ lunit Z) ⊗≫ hexSSrc (unitObj B) (unitObj B) Z ◁ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (runitNat (lunit Z)).inv) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((braidUnitZetaHead Z).hom ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (((hexR Z (unitObj B) (unitObj B)).inv ▷ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ assocInv (unitObj B) Z (unitObj B) ≫ (lunit Z ⊗ₘ 𝟙 (unitObj B)))) ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((braidUnitZetaDress Z).hom ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (runitNat (runit Z)).hom ⊗≫ (braidUnitOmegaIso Z).inv ▷ runit Z ⊗≫ (lunit ((unitObj B) ⊗ Z) ◁ (syllepsisMate (unitObj B) Z).hom) ▷ runit Z ⊗≫ (lunitNat (braidInv Z (unitObj B))).inv ▷ runit Z ⊗≫
        (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (lunitNat (runit Z)).inv ⊗≫ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (braidUnitUInsert Z).hom) ▷ lunit Z ⊗≫ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ assocInv (unitObj B) Z (unitObj B) ◁ (tensorRightIso₁₁ (syllepsisMate (unitObj B) Z).symm (unitObj B)).inv) ▷ (((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit Z)) ≫ lunit Z) ⊗≫ (((hexRRev Z (unitObj B) (unitObj B)).inv ≫ (assocInv (unitObj B) (unitObj B) Z ◁ ((syllepsisMate ((unitObj B) ⊗ (unitObj B)) Z).inv ▷ assocInv Z (unitObj B) (unitObj B)))) ▷ ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit Z))) ▷ lunit Z ⊗≫ (hexSSrc (unitObj B) (unitObj B) Z ◁ ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ◁ (rightTwoUnitor (unitObj B) Z).inv)) ▷ lunit Z ⊗≫ (hexSSrc (unitObj B) (unitObj B) Z ◁ ((tensorRightIso₁₁ (syllepsisMateInv (unitObj B) Z) (unitObj B)).hom ▷ runit ((unitObj B) ⊗ Z))) ▷ lunit Z ⊗≫ (hexSSrc (unitObj B) (unitObj B) Z ◁ (runitNat (braid Z (unitObj B))).hom) ▷ lunit Z ⊗≫ 𝟙 (hexSSrc (unitObj B) (unitObj B) Z ≫ (runit (Z ⊗ (unitObj B)) ≫ ((braid Z (unitObj B)) ≫ lunit Z)))) ⊗≫
        (((hexSSrc (unitObj B) (unitObj B) Z ≫ runit (Z ⊗ (unitObj B))) ◁ (syllepsisMateInv (unitObj B) Z).inv) ≫ ((braidUnitOmegaIso Z).inv ▷ braidInv (unitObj B) Z)) ▷ lunit Z ⊗≫ (lunit ((unitObj B) ⊗ Z) ◁ (braidUnit (unitObj B) Z).inv) ▷ lunit Z ⊗≫ 𝟙 (lunit ((unitObj B) ⊗ Z) ≫ lunit Z) := by
        bicategory
    _ = 𝟙 (lunit ((unitObj B) ⊗ Z) ≫ ((braid (unitObj B) Z ≫ (braid Z (unitObj B))) ≫ lunit Z)) ⊗≫ (braidUnitOmegaIso Z).hom ▷ ((braid Z (unitObj B)) ≫ lunit Z) ⊗≫ 𝟙 (hexSSrc (unitObj B) (unitObj B) Z ≫ (runit (Z ⊗ (unitObj B)) ≫ ((braid Z (unitObj B)) ≫ lunit Z))) ⊗≫
        (((hexSSrc (unitObj B) (unitObj B) Z ≫ runit (Z ⊗ (unitObj B))) ◁ (syllepsisMateInv (unitObj B) Z).inv) ≫ ((braidUnitOmegaIso Z).inv ▷ braidInv (unitObj B) Z)) ▷ lunit Z ⊗≫ (lunit ((unitObj B) ⊗ Z) ◁ (braidUnit (unitObj B) Z).inv) ▷ lunit Z ⊗≫ 𝟙 (lunit ((unitObj B) ⊗ Z) ≫ lunit Z) := by
        rw [braidUnitLoop₀]
    _ = 𝟙 (lunit ((unitObj B) ⊗ Z) ≫ ((braid (unitObj B) Z ≫ (braid Z (unitObj B))) ≫ lunit Z)) ⊗≫ (braidUnitOmegaIso Z).hom ▷ ((braid Z (unitObj B)) ≫ lunit Z) ⊗≫ 𝟙 (hexSSrc (unitObj B) (unitObj B) Z ≫ (runit (Z ⊗ (unitObj B)) ≫ ((braid Z (unitObj B)) ≫ lunit Z))) ⊗≫
        (((braidUnitOmegaIso Z).inv ▷ (braid Z (unitObj B))) ≫ ((lunit ((unitObj B) ⊗ Z) ≫ braid (unitObj B) Z) ◁ (syllepsisMateInv (unitObj B) Z).inv)) ▷ lunit Z ⊗≫ (lunit ((unitObj B) ⊗ Z) ◁ (braidUnit (unitObj B) Z).inv) ▷ lunit Z ⊗≫ 𝟙 (lunit ((unitObj B) ⊗ Z) ≫ lunit Z) := by
        rw [whisker_exchange]
    _ = 𝟙 (lunit ((unitObj B) ⊗ Z) ≫ ((braid (unitObj B) Z ≫ (braid Z (unitObj B))) ≫ lunit Z)) ⊗≫ ((braidUnitOmegaIso Z).hom ▷ ((braid Z (unitObj B)) ≫ lunit Z) ≫ (braidUnitOmegaIso Z).inv ▷ ((braid Z (unitObj B)) ≫ lunit Z)) ⊗≫
        ((lunit ((unitObj B) ⊗ Z) ≫ braid (unitObj B) Z) ◁ (syllepsisMateInv (unitObj B) Z).inv) ▷ lunit Z ⊗≫ (lunit ((unitObj B) ⊗ Z) ◁ (braidUnit (unitObj B) Z).inv) ▷ lunit Z ⊗≫ 𝟙 (lunit ((unitObj B) ⊗ Z) ≫ lunit Z) := by
        bicategory
    _ = _ := by
        rw [hom_inv_whiskerRight]; all_goals bicategory

/-- The closing step: the claim from (W) (`syllepsis_unit_left_weak_of_whiskered`). Kept here as a check that (W)'s statement is the hypothesis
of the landed reduction; the node's theorem itself is proved in the statement module from this. -/
theorem syllepsis_unit_left_weak_of_W (Z : B) :
    (Bicategory.associator (braid (unitObj B) Z) (braid Z (unitObj B)) (lunit Z)).hom ≫
        braid (unitObj B) Z ◁ braidUnitZeta Z ≫ braidUnitU Z =
      (syllepsis (unitObj B) Z).hom ▷ lunit Z ≫ (Bicategory.leftUnitor (lunit Z)).hom :=
  syllepsis_unit_left_weak_of_whiskered Z (syllepsis_unit_left_weak_W Z)

end BraidedMonoidalBicategory
end Cattrace
