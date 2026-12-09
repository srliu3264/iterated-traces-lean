import Cattrace.Paper.ShadowEitherSide
import Cattrace.Bicategory.Monoidal.ShadowIsomorphismUpper
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Paper.ShadowUpperTransport
import Cattrace.Bicategory.Shadow
import Cattrace.Paper.ShadowTriangleRotationUpper
import Cattrace.Paper.ShadowZigzagTransportUpper
import Cattrace.Paper.ShadowRearrangementUnitContractionLeftUpper

/-!
# The unit axiom of the either-side shadow isomorphism, `U_A` on the left (upper side)

DAG node `lem_shadow_either_side_unit_left_upper` (G1; the upper half of `lem_shadow_either_side_unit_left`,
split by side on the maintainer's ruling): the second half of axiom (U) of `lem_shadow_either_side` for the
upper shadow, the right triangle of the unit diagram of Definition 2.12 (Campbell–Ponto, *Iterated traces in
2-categories and Lefschetz theorems*, `literature/iterated_traces-src/iterated_traces.tex` lines 328-331),
for the shadow isomorphism `θ^{up}` of the upper side (`Cattrace.ShadowDatum.thetaUpper`,
`Cattrace.Bicategory.Monoidal.ShadowIsomorphismUpper`): for a 0-cell `A`, an upper one-sided dualizability
datum `d` for `A` (`Cattrace.ShadowDatum .upper A`: `C' ∈ B(I, A' ⊗ A)`, `E' ∈ B(A ⊗ A', I)`, triangle 1-cell
`T = d.T = R_A⁻¹ ⊙ (U_A ⊗ C') ⊙ a⁻¹ ⊙ (E' ⊗ U_A) ⊙ L_A`, upper shadow functor
`Sh_A(M) = C' ⊙ b_{A',A} ⊙ (M ⊗ U_{A'}) ⊙ E'`) and `M ∈ B(A, A)`,

`θ^{up}_{U_A,M} ; Sh_A(r°_M) = Sh_A(l°_M)` as 2-cells `Sh_A(U_A ⊙ M) ⇒ Sh_A(M)`.

The paper draws only one of the two unit conditions (line 1110, Figure `fig:shadow_isomorphism_unit`, PDF
Figure 6.15, p. 21, lower side) and says of the upper shadow no more than "Proposition 6.11 implies there is a
second shadow" (proof of Theorem 6.18, line 1244); this is the other unit condition, in mirror image in the
`⊙`-direction (`U_A` before `M`), read for the upper side (braiding before the box, as PDF Figure 6.26 (B)
draws the second shadow `⟨⟨−⟩⟩` of Theorem 6.18, whose shadow isomorphism `θ^{up}` is, `lem_dual_shadow`).
It is stated in exactly the shape of the field `Cattrace.ShadowStructure.θ_rightUnitor` of
`Cattrace.Bicategory.Shadow`, the upper analogue of G4's `Cattrace.ShadowDatum.thetaLower_rightUnitor`
(`Cattrace.Paper.ShadowEitherSideUnitLeft`), so that the upper shadow structure (the analogue of
`Cattrace.Paper.ShadowEitherSideShadow`'s `shadowStructure` for data `δ : ∀ A, ShadowDatum .upper A`) can take
it as that field in one application, `θ_rightUnitor M := thetaUpper_rightUnitor (d := δ _) (M := M)`. The first
half, `θ^{up}_{M,U_A} ; Sh_A(l°_M) = Sh_A(r°_M)` (the field `θ_leftUnitor`), is the node
`lem_shadow_either_side_unit_upper`.

Conventions as in `Cattrace.Bicategory.Monoidal.ShadowIsomorphismUpper`: composition is diagrammatic
(`f ≫ g` is the paper's `f ⊙ g`, `α ≫ β` its `α ; β`), `λ_` and `ρ_` are the unitors `l°`, `r°` of `B` for
`⊙`, `M ◁ α` and `α ▷ N` the whiskerings; `Sh_A = shadowFunctor d`, `T = d.T`, `△ = d.triangle`, `U = 𝟙 A`;
`θ^{up}_{U,M} = thetaUpper d d (𝟙 A) M`, with the datum `d` of `A` in both places; `γ^{up} = gammaUpper d d`,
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

/-- The second unit triangle for the shadow isomorphism `θ^{up}` of Proposition 6.11, upper side (DAG node
`lem_shadow_either_side_unit_left_upper`; axiom (ii) of Definition 2.12, right triangle, lines 328-331; the
unit condition the paper does not draw, line 1110, for the second shadow of Theorem 6.18, line 1244):
`θ^{up}_{U_A,M} ; Sh_A(r°_M) = Sh_A(l°_M)` as 2-cells `Sh_A(U_A ⊙ M) ⇒ Sh_A(M)`, in the shape of the field
`ShadowStructure.θ_rightUnitor`.

**Proof** (the node's six steps, the mirror image of the lower proof `thetaLower_rightUnitor` for the upper
`Sh`, `T`, `γ^{up}`, `θ^{up}`; the mirror image in the `⊙`-direction of Figure 6.15, with `U := 𝟙 A` before `M`:
nodes `Z2' = Sh(U M)`, `Z3' = Sh(U T M)`, `Y3' = Sh(M T U)`, `X5' = Sh(M U)` in the left column,
`A1' = Sh(M)`, `A2' = Sh(T M)`, `A3' = Sh(M T)`, `A4' = Sh(M)` in the right one, all with the upper `Sh`).

1. *Unfolding.* Put `φ := l°_M⁻¹ ; (△ ▷ M) : M ⇒ U ⊙ M ⇒ T ⊙ M` and
   `ψ := (△⁻¹ ▷ U) ; l°_U : T ⊙ U ⇒ U ⊙ U ⇒ U`. By definition (`thetaUpper_hom` at `(M, N) := (U, M)`),
   `θ^{up}_{U,M} = Sh(U ◁ φ) ; γ_{U,M} ; Sh(M ◁ ψ)` with `γ_{U,M} = gammaUpper d d (𝟙 A) M`; the left side
   of the claim is `L := Sh(U ◁ φ) ; γ_{U,M} ; Sh(M ◁ ψ) ; Sh(r°_M)`. The transport `β` enters only inside
   `γ^{up} = β⁻¹ ; γ° ; β` (`gammaUpper_eq`), unexpanded here and in step 4, and in the contraction region of
   step 5. (Route: the direct one; the transport route through the mirror shadow `(Sh°, θ°)` conjugated by
   `β`, `lem_shadow_transport_nat_iso`, is equivalent and not taken.)
2. *Region `Z2'-Z3'-A2'-A1'`:* `Sh(U ◁ φ) = Sh(l°_M) ; Sh(φ) ; Sh(l°⁻¹_{T ⊙ M})`, by the naturality of the left
   unitor at `φ`, `(U ◁ φ) ; l°_{T ⊙ M} = l°_M ; φ` (`Bicategory.leftUnitor_naturality`), composed with
   `l°⁻¹_{T ⊙ M}` and mapped by the functor `Sh` (`Functor.map_comp`). Side-independent.
3. *Region `Y3'-X5'-A4'-A3'`:* `Sh(M ◁ ψ) ; Sh(r°_M) = Sh(M ◁ r°_T) ; Sh((M ◁ △⁻¹) ; r°_M)`: `l°_U = r°_U` for
   the unit 1-cell (`Bicategory.unitors_equal`), so `ψ = (△⁻¹ ▷ U) ; r°_U = r°_T ; △⁻¹` by the naturality of the
   right unitor at `△⁻¹` (`Bicategory.rightUnitor_naturality`); whiskering is functorial
   (`Bicategory.whiskerLeft_comp`); then `Sh` and reassociation. Side-independent.
4. *Region `Z3'-Y3'-A3'-A2'` (definitional):* `Sh(l°⁻¹_{T ⊙ M}) ; γ_{U,M} ; Sh(M ◁ r°_T) = γ''_M`, the 2-cell
   `γ''_M : Sh(T ⊙ M) ⇒ Sh(M ⊙ T)` of the node `lem_shadow_rearrangement_unit_contraction_left_upper`
   (`gammaDoublePrimeUpper d M`, `Cattrace.Paper.ShadowZigzagTransportUpper`; the same `γ''_M` as in (ZZ') of `lem_shadow_triangle_rotation_upper`), by its definition, with the
   upper functor and the upper rearrangement `γ^{up}`.
5. *Region `A2'-A3'-A4'` (the contraction region):* `γ''_M ; Sh((M ◁ △⁻¹) ; r°_M) = Sh((△⁻¹ ▷ M) ; l°_M)` as
   2-cells `Sh(T ⊙ M) ⇒ Sh(M)`, by `lem_shadow_rearrangement_unit_contraction_left_upper`
   (`gammaDoublePrimeUpper_contraction d M`, `Cattrace.Paper.ShadowRearrangementUnitContractionLeftUpper`),
   which rests on (ZZ') of `lem_shadow_triangle_rotation_upper` (`triangleRotationUpper'`, whose `sorry` is in
   `triangleRotationMirror'`), proved from the upper datum
   with `△'`. Where `β` enters: in the mirror figure this region runs through the B-column, the mirror functor
   `Sh°`, `A2' → B2' = Sh°(T ⊙ M)` by the transport `β⁻¹_{T ⊙ M}` (`(shadowTransportIso d _).inv`, the
   pseudonaturality 2-cell of `b` at `(U_{A'}, T ⊙ M)`), `B2' → C2' = Sh°(M)` by `Sh°((△⁻¹ ▷ M) ; l°_M)` and
   `C2' → A4'` by `β_M`; by the naturality of `β` (`shadowTransportIso_naturality`,
   `Cattrace.Paper.ShadowUpperTransport`) the transports cancel and the region is the stated equality.
6. *Assembly.* `L = Sh(l°_M) ; Sh(φ) ; Sh(l°⁻¹_{T ⊙ M}) ; γ_{U,M} ; Sh(M ◁ r°_T) ; Sh((M ◁ △⁻¹) ; r°_M)`
   (steps 2, 3) `= Sh(l°_M) ; Sh(φ) ; γ''_M ; Sh((M ◁ △⁻¹) ; r°_M)` (step 4)
   `= Sh(l°_M) ; Sh(φ) ; Sh((△⁻¹ ▷ M) ; l°_M)` (step 5)
   `= Sh(l°_M) ; Sh(l°_M⁻¹ ; (△ ▷ M) ; (△⁻¹ ▷ M) ; l°_M) = Sh(l°_M) ; Sh(id_M) = Sh(l°_M)`, by the
   functoriality of `Sh` (`Functor.map_comp`, `Functor.map_id`), `(△ ▷ M) ; (△⁻¹ ▷ M) = id`
   (`Bicategory.comp_whiskerRight`, `id_whiskerRight`) and `l°_M⁻¹ ; l°_M = id`. This is the claim; with the
   upper data `(A*, E*, C*, △*_A)` of `def_triangle_star`, `Sh_A` is `⟨⟨−⟩⟩` of `def_penumbra_functors_B` and
   `θ^{up}` its shadow isomorphism (`lem_dual_shadow`). ∎ -/
@[reassoc]
theorem thetaUpper_rightUnitor :
    (thetaUpper d d (𝟙 A) M).hom ≫ (shadowFunctor d).map (ρ_ M).hom =
      (shadowFunctor d).map (λ_ M).hom := by
  -- step 2: the naturality of the left unitor at `φ`, under `Sh`
  have h2 : (shadowFunctor d).map (𝟙 A ◁ ((λ_ M).inv ≫ d.triangle.hom ▷ M)) =
      (shadowFunctor d).map (λ_ M).hom ≫
        (shadowFunctor d).map ((λ_ M).inv ≫ d.triangle.hom ▷ M) ≫
        (shadowFunctor d).map (λ_ (d.T ≫ M)).inv := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    rw [← Category.assoc, Iso.eq_comp_inv, leftUnitor_naturality]
  -- step 3: `l°_U = r°_U` and the naturality of the right unitor at `△⁻¹`, under `Sh`
  have h3 : (shadowFunctor d).map (M ◁ (d.triangle.inv ▷ 𝟙 A ≫ (λ_ (𝟙 A)).hom)) ≫
      (shadowFunctor d).map (ρ_ M).hom =
      (shadowFunctor d).map (M ◁ (ρ_ d.T).hom) ≫
        (shadowFunctor d).map (M ◁ d.triangle.inv ≫ (ρ_ M).hom) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    rw [unitors_equal, rightUnitor_naturality, whiskerLeft_comp, Category.assoc]
  -- step 4 (definitional): the middle block is `γ''_M`
  have h4 : (shadowFunctor d).map (λ_ (d.T ≫ M)).inv ≫ (gammaUpper d d (𝟙 A) M).hom ≫
      (shadowFunctor d).map (M ◁ (ρ_ d.T).hom) = (gammaDoublePrimeUpper d M).hom := by
    simp only [gammaDoublePrimeUpper, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
      whiskerLeftIso_hom]
  calc (thetaUpper d d (𝟙 A) M).hom ≫ (shadowFunctor d).map (ρ_ M).hom
      = (shadowFunctor d).map (𝟙 A ◁ ((λ_ M).inv ≫ d.triangle.hom ▷ M)) ≫
          (gammaUpper d d (𝟙 A) M).hom ≫
          ((shadowFunctor d).map (M ◁ (d.triangle.inv ▷ 𝟙 A ≫ (λ_ (𝟙 A)).hom)) ≫
            (shadowFunctor d).map (ρ_ M).hom) := by
        rw [thetaUpper_hom, Category.assoc, Category.assoc]
    -- steps 2 and 3
    _ = (shadowFunctor d).map (λ_ M).hom ≫
          (shadowFunctor d).map ((λ_ M).inv ≫ d.triangle.hom ▷ M) ≫
          ((shadowFunctor d).map (λ_ (d.T ≫ M)).inv ≫ (gammaUpper d d (𝟙 A) M).hom ≫
            (shadowFunctor d).map (M ◁ (ρ_ d.T).hom)) ≫
          (shadowFunctor d).map (M ◁ d.triangle.inv ≫ (ρ_ M).hom) := by
        rw [h2, h3]
        simp only [Category.assoc]
    -- steps 4 and 5: the block is `γ''_M`, and the contraction
    _ = (shadowFunctor d).map (λ_ M).hom ≫
          (shadowFunctor d).map ((λ_ M).inv ≫ d.triangle.hom ▷ M) ≫
          (shadowFunctor d).map (d.triangle.inv ▷ M ≫ (λ_ M).hom) := by
        rw [h4, gammaDoublePrimeUpper_contraction]
    -- step 6: functoriality of `Sh` and the cancellations
    _ = (shadowFunctor d).map (λ_ M).hom := by
        rw [← Functor.map_comp, ← Functor.map_comp]
        congr 1
        simp only [Category.assoc, hom_inv_whiskerRight_assoc, Iso.hom_inv_id_assoc]

end ShadowDatum

end Cattrace
