import Cattrace.Paper.ShadowEitherSide
import Cattrace.Bicategory.Monoidal.ShadowIsomorphismUpper
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Paper.ShadowUpperTransport
import Cattrace.Bicategory.Shadow
import Cattrace.Paper.ShadowTriangleRotationUpper
import Cattrace.Paper.ShadowRearrangementUnitContractionUpper

/-!
# The unit axiom of the either-side shadow isomorphism, `U_A` on the right (upper side)

DAG node `lem_shadow_either_side_unit_upper` (G1's node, G3's claim; the upper half of `lem_shadow_either_side_unit`,
split by side on the maintainer's ruling): the first half of axiom (U) of `lem_shadow_either_side_upper` for the
upper shadow, the left triangle of the unit diagram of Definition 2.12 (Campbell–Ponto, *Iterated traces in
2-categories and Lefschetz theorems*, `literature/iterated_traces-src/iterated_traces.tex` lines 324-329), for
the shadow isomorphism `θ^{up}` of the upper side (`Cattrace.ShadowDatum.thetaUpper`,
`Cattrace.Bicategory.Monoidal.ShadowIsomorphismUpper`): for a 0-cell `A`, an upper one-sided dualizability
datum `d` for `A` (`Cattrace.ShadowDatum .upper A`: `C' ∈ B(I, A' ⊗ A)`, `E' ∈ B(A ⊗ A', I)`, triangle 1-cell
`T = d.T = R_A⁻¹ ⊙ (U_A ⊗ C') ⊙ a⁻¹ ⊙ (E' ⊗ U_A) ⊙ L_A`, upper shadow functor
`Sh_A(M) = C' ⊙ b_{A',A} ⊙ (M ⊗ U_{A'}) ⊙ E'`) and `M ∈ B(A, A)`,

`θ^{up}_{M,U_A} ; Sh_A(l°_M) = Sh_A(r°_M)` as 2-cells `Sh_A(M ⊙ U_A) ⇒ Sh_A(M)`.

This is the unit condition the paper draws (line 1110, Figure `fig:shadow_isomorphism_unit`,
`II-shadow_isomorphism_unit.tex`; PDF Figure 6.15, p. 21), for the lower side; for the upper shadow it says no
more than "Proposition 6.11 implies there is a second shadow" (proof of Theorem 6.18, line 1244, PDF Figure
6.26 (B), whose shadow isomorphism `θ^{up}` is, `lem_dual_shadow`). The figure is read for the upper side: its
B-column is the mirror functor `Sh°_A` of `Cattrace.Paper.ShadowUpperTransport`, reached by the transports
`β⁻¹`, `β`. It is stated in exactly the shape of the field `Cattrace.ShadowStructure.θ_leftUnitor` of
`Cattrace.Bicategory.Shadow`, the upper analogue of the lower module's `shadowStructure_leftUnitor`
(`Cattrace.Paper.ShadowEitherSideShadow`), so that the upper shadow structure `shadowStructureUpper`
(`Cattrace.Paper.ShadowEitherSideShadowUpper`, for data `δ : ∀ A, ShadowDatum .upper A`) takes it as that field
in one application, `θ_leftUnitor M := thetaUpper_leftUnitor (δ _) M`. The second half,
`θ^{up}_{U_A,M} ; Sh_A(r°_M) = Sh_A(l°_M)` (the field `θ_rightUnitor`), is G4's `thetaUpper_rightUnitor`
(`Cattrace.Paper.ShadowEitherSideUnitLeftUpper`, `lem_shadow_either_side_unit_left_upper`), whose layout this
module mirrors.

Conventions as in `Cattrace.Bicategory.Monoidal.ShadowIsomorphismUpper`: composition is diagrammatic
(`f ≫ g` is the paper's `f ⊙ g`, `α ≫ β` its `α ; β`), `λ_` and `ρ_` are the unitors `l°`, `r°` of `B` for
`⊙`, `M ◁ α` and `α ▷ N` the whiskerings; `Sh_A = shadowFunctor d`, `T = d.T`, `△ = d.triangle`, `U = 𝟙 A`;
`θ^{up}_{M,U} = thetaUpper d d M (𝟙 A)`, with the datum `d` of `A` in both places; `γ^{up} = gammaUpper d d`,
the upper rearrangement `β⁻¹ ; γ° ; β` (`Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper`), with `β` the
transport `Sh° ≅ Sh` of `Cattrace.Paper.ShadowUpperTransport` (`shadowTransportIso`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : ShadowDatum .upper A) (M : A ⟶ A)

/-- Axiom (U), first triangle of Definition 2.12 (ii) (DAG node `lem_shadow_either_side_upper` step 5,
`lem_shadow_either_side_unit_upper`; Figure 6.15 read for the upper side): `θ^{up}_{M,U_A} ; Sh_A(l°_M) = Sh_A(r°_M)`
as 2-cells `Sh_A(M ⊙ U_A) ⇒ Sh_A(M)` (the field `θ_leftUnitor`). The mirror of `shadowStructure_leftUnitor`
(`Cattrace.Paper.ShadowEitherSideShadow`).

**Proof** (the six steps of `lem_shadow_either_side_unit_upper`; `U := U_A`, `T := T_A` the upper triangle
1-cell, `Sh := Sh_A`, `γ := γ^{up}`). (2) Region `Z2-Z3-A2-A1`: `Sh(M ◁ (l°_U⁻¹ ; △ ▷ U)) ; Sh(M ◁ r°_T) =
Sh(r°_M) ; Sh(r°_M⁻¹ ; M ◁ △)`, by `unitors_equal` (`l°_U = r°_U`) and `rightUnitor_naturality` at `△`, both
sides being `Sh(M ◁ △)`. (3) Region `Z3-Y3-A3-A2` (definitional): `γ_{M,U} ; Sh(l°_{T⊙M}) = Sh(M ◁ r°_T) ; γ'_M`
with `γ'_M := Sh(M ◁ r°_T⁻¹) ; γ_{M,U} ; Sh(l°_{T⊙M})` of `lem_shadow_rearrangement_unit_contraction_upper`.
(4) Region `Y3-X5-A4-A3`: `Sh(U ◁ ψ) ; Sh(l°_M) = Sh(l°_{T⊙M}) ; Sh(ψ)` for `ψ := (△⁻¹ ▷ M) ; l°_M`, by
`leftUnitor_naturality`. (5) The contraction region `A2-A3-A4`: `γ'_M ; Sh((△⁻¹ ▷ M) ; l°_M) = Sh((M ◁ △⁻¹) ; r°_M)`
(`lem_shadow_rearrangement_unit_contraction_upper`, resting on (ZZ) of `lem_shadow_triangle_rotation_upper`,
proved from the upper datum with `△'`; in the figure it runs through the mirror functor `Sh°` by the
transports `β⁻¹`, `β` of `Cattrace.Paper.ShadowUpperTransport`, whose squares commute by
`shadowTransportIso_naturality`). (6) Assembly: `θ^{up}_{M,U} ; Sh(l°_M)` = [4] = [3] = [2] = [5]
`Sh(r°_M) ; Sh(r°_M⁻¹ ; M ◁ (△ ; △⁻¹) ; r°_M) = Sh(r°_M)` by functoriality, `△ ; △⁻¹ = 1`, `r°_M⁻¹ ; r°_M = 1`. -/
theorem thetaUpper_leftUnitor :
    (thetaUpper d d M (𝟙 A)).hom ≫ (shadowFunctor d).map (λ_ M).hom =
      (shadowFunctor d).map (ρ_ M).hom := by
  -- Step (2), in `B(A, A)`: `(l°_U⁻¹ ; (△ ▷ U)) ; r°_T = △`.
  have h1 : ((λ_ (𝟙 A)).inv ≫ d.triangle.hom ▷ 𝟙 A) ≫ (ρ_ d.T).hom = d.triangle.hom := by
    rw [Category.assoc, rightUnitor_naturality, unitors_inv_equal, Iso.inv_hom_id_assoc]
  -- Step (3): `γ_{M,U} ; Sh(l°_{T⊙M}) = Sh(M ◁ r°_T) ; γ'_M` (the definition of `gammaPrimeUpper` read backwards).
  have h2 : (gammaUpper d d M (𝟙 A)).hom ≫ (shadowFunctor d).map (λ_ (d.T ≫ M)).hom =
      (shadowFunctor d).map (M ◁ (ρ_ d.T).hom) ≫ (gammaPrimeUpper d M).hom := by
    simp only [gammaPrimeUpper, Iso.trans_hom, Functor.mapIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
    rw [← Category.assoc, ← Functor.map_comp, whiskerLeft_hom_inv, Functor.map_id, Category.id_comp]
  -- Step (4): naturality of `l°` at `ψ = (△⁻¹ ▷ M) ; l°_M`.
  have h3 : (shadowFunctor d).map (𝟙 A ◁ (d.triangle.inv ▷ M ≫ (λ_ M).hom)) ≫
        (shadowFunctor d).map (λ_ M).hom =
      (shadowFunctor d).map (λ_ (d.T ≫ M)).hom ≫
        (shadowFunctor d).map (d.triangle.inv ▷ M ≫ (λ_ M).hom) := by
    rw [← Functor.map_comp, ← Functor.map_comp, leftUnitor_naturality]
  calc (thetaUpper d d M (𝟙 A)).hom ≫ (shadowFunctor d).map (λ_ M).hom
      = (shadowFunctor d).map (M ◁ ((λ_ (𝟙 A)).inv ≫ d.triangle.hom ▷ 𝟙 A)) ≫
          (gammaUpper d d M (𝟙 A)).hom ≫
            ((shadowFunctor d).map (𝟙 A ◁ (d.triangle.inv ▷ M ≫ (λ_ M).hom)) ≫
              (shadowFunctor d).map (λ_ M).hom) := by
        rw [thetaUpper_hom]; simp only [Category.assoc]
    _ = (shadowFunctor d).map (M ◁ ((λ_ (𝟙 A)).inv ≫ d.triangle.hom ▷ 𝟙 A)) ≫
          ((gammaUpper d d M (𝟙 A)).hom ≫ (shadowFunctor d).map (λ_ (d.T ≫ M)).hom) ≫
            (shadowFunctor d).map (d.triangle.inv ▷ M ≫ (λ_ M).hom) := by
        rw [h3]; simp only [Category.assoc]
    _ = ((shadowFunctor d).map (M ◁ ((λ_ (𝟙 A)).inv ≫ d.triangle.hom ▷ 𝟙 A)) ≫
          (shadowFunctor d).map (M ◁ (ρ_ d.T).hom)) ≫
            ((gammaPrimeUpper d M).hom ≫ (shadowFunctor d).map (d.triangle.inv ▷ M ≫ (λ_ M).hom)) := by
        rw [h2]; simp only [Category.assoc]
    -- Step (5), the contraction `gammaPrimeUpper_contraction`; step (2) on the first factor.
    _ = (shadowFunctor d).map (M ◁ d.triangle.hom) ≫
          (shadowFunctor d).map (M ◁ d.triangle.inv ≫ (ρ_ M).hom) := by
        rw [gammaPrimeUpper_contraction, ← Functor.map_comp, ← whiskerLeft_comp, h1]
    -- Step (6): `△ ; △⁻¹ = 1` under `M ◁ −`.
    _ = (shadowFunctor d).map (ρ_ M).hom := by
        rw [← Functor.map_comp, whiskerLeft_hom_inv_assoc]

end ShadowDatum

end Cattrace
