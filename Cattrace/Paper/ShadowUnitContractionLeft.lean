import Cattrace.Paper.ShadowTriangleRotation

/-!
# The unit contraction of the double loop, left form (lower side)

DAG node `lem_shadow_rearrangement_unit_contraction_left_lower` (G1; the lower side of
`lem_shadow_rearrangement_unit_contraction_left`, split by side on the maintainer's ruling). Let
`d = (A', C', E', △, △') : Cattrace.ShadowDatum .lower A` be a lower one-sided dualizability datum for the 0-cell `A` of
a symmetric monoidal bicategory `B` (`def_shadow_functor_either_side`; the paper's side, Proposition 6.11 as written),
with triangle 2-cell `△ = d.triangle : U_A ≅ T`, triangle 1-cell `T = d.T = L_A^• ⊙ (C' ⊗ U_A) ⊙ a ⊙ (U_A ⊗ E') ⊙ R_A`,
shadow functor `Sh = shadowFunctor d : B(A, A) ⥤ B(I, I)`, `Sh(M) = C' ⊙ (M ⊗ U_{A'}) ⊙ b_{A,A'} ⊙ E'`
(`Cattrace.Paper.ShadowEitherSide`), rearrangement `γ = gammaLower d d` (`def_shadow_rearrangement_either_side_lower`,
`Cattrace.Bicategory.Monoidal.ShadowRearrangement`) and, for `M : A ⟶ A`,

* `γ''_M = gammaDoublePrime d M = Sh(l°_{T⊙M}⁻¹) ; γ_{U_A,M} ; Sh(M ◁ r°_T) : Sh(T ⊙ M) ≅ Sh(M ⊙ T)`

(`Cattrace.Paper.ShadowZigzagTransport`): the rearrangement of the double loop at `(M, N) := (U_A, M)`, conjugated by the
unitors — the mirror image in the `⊙`-direction of the arrow `A2 ↔ A3` of Figure 6.15 (the same closed circuit with
two copies of `(C', E')` and one box `M`, drawn with either copy as the outer loop, the box now standing after the
inner loop instead of before it). Composition is diagrammatic (`f ≫ g` = `f ⊙ g`, "f then g"); `λ_`, `ρ_` are the
unitors `l°`, `r°` of `B` for `⊙`, `◁`, `▷` the whiskerings.

## The claim

`γ''_M ; Sh((M ◁ △⁻¹) ; r°_M) = Sh((△⁻¹ ▷ M) ; l°_M)` as 2-cells `Sh(T ⊙ M) ⇒ Sh(M)` of `B(I, I)`
(`ShadowDatum.unitContractionLeft`): contracting the inner pair of the double loop `Sh(T ⊙ M)` by `△⁻¹` (and the
unitor `l°`), and rotating the loop by `γ''` so that the other pair becomes the inner one and contracting that
(with `r°`), give the same 2-cell. Equivalent forms: (i) `γ''_M = Sh(c_M⁻¹)` with `c_M = (M ◁ △⁻¹) ; r°_M ; l°_M⁻¹ ; (△ ▷ M) :
M ⊙ T ⇒ T ⊙ M` the `△`-conjugated unit swap (`unitContractionLeft_eq`); (ii) given `γ'_M = Sh(c_M)`
(`lem_shadow_rearrangement_unit_contraction_lower`), the claim is equivalent to `γ'_M ; γ''_M = id`, i.e. to
`γ_{M,U_A} ; γ_{U_A,M} = id`: the rearrangement of the double loop with the one box, applied twice, is the identity.
The claim is not a formal consequence of `lem_shadow_rearrangement_unit_contraction` alone: `Sh(M) = C' ⊙ (M ⊗ U_{A'})
⊙ b ⊙ E'` has no left-right symmetry exchanging the two statements. It is the region that the second unit axiom
of the shadow of Proposition 6.11 (`lem_shadow_either_side_unit_left_lower`, the unit triangle for `θ_{U_A,M}`,
Definition 2.12 lines 328-331) reduces to; the paper draws only "one of the unit conditions" (line 1110), the one
for `θ_{M,U_A}` (Figure `fig:shadow_isomorphism_unit`, `II-shadow_isomorphism_unit.tex`; PDF Figure 6.15, p. 21), and
this is the corresponding region for `θ_{U_A,M}`, read in mirror image.

## Proof (the node's three steps; `proof_source.by = "agent"`; carried out below, no `sorry`)

1. By (ZZ') of `lem_shadow_triangle_rotation_lower` (`triangleRotation'`, `Cattrace.Paper.ShadowTriangleRotation`, whose
   proof is where the datum's second triangle 2-cell `△'` and Pstrągowski's coherent dual pairs enter):
   `Sh(l°_M⁻¹ ; (△ ▷ M)) ; γ''_M = Sh(r°_M⁻¹ ; (M ◁ △))` as 2-cells `Sh(M) ⇒ Sh(M ⊙ T)`.
2. Precompose both sides with `Sh((△⁻¹ ▷ M) ; l°_M) : Sh(T ⊙ M) ⇒ Sh(M)`. On the left,
   `Sh((△⁻¹ ▷ M) ; l°_M) ; Sh(l°_M⁻¹ ; (△ ▷ M)) = Sh((△⁻¹ ▷ M) ; l°_M ; l°_M⁻¹ ; (△ ▷ M)) = Sh((△⁻¹ ; △) ▷ M) = Sh(id) = id`
   by the functoriality of `Sh` (`Functor.map_comp`, `map_id`), `l°_M` and `△` being invertible and `− ▷ M` functorial
   (`inv_hom_whiskerRight`); so the left side becomes `γ''_M`. The right side becomes
   `Sh((△⁻¹ ▷ M) ; l°_M ; r°_M⁻¹ ; (M ◁ △)) = Sh(c_M⁻¹)`: form (i), `unitContractionLeft_eq`.
3. Postcompose `γ''_M = Sh(c_M⁻¹)` with `Sh((M ◁ △⁻¹) ; r°_M)`:
   `γ''_M ; Sh((M ◁ △⁻¹) ; r°_M) = Sh(c_M⁻¹ ; (M ◁ △⁻¹) ; r°_M) = Sh((△⁻¹ ▷ M) ; l°_M ; r°_M⁻¹ ; (M ◁ △) ; (M ◁ △⁻¹) ; r°_M)
   = Sh((△⁻¹ ▷ M) ; l°_M)` by the functoriality of `Sh` and of `M ◁ −` (`whiskerLeft_hom_inv`) and the invertibility of
   `r°_M`: the claim. Route (as for `lem_shadow_rearrangement_unit_contraction_lower`, one argument for both): the direct
   one through the slide identities (ZZ), (ZZ') of `lem_shadow_triangle_rotation_lower`, which are literally the two
   statements with `△` at the two positions; the alternative through the involution `γ_{M,U} ; γ_{U,M} = id` would need
   in addition `σ(M,U) ; σ(U,M) = id` on the necklace and still (ZZ) for one of the two.

Sources: Campbell–Ponto, `literature/iterated_traces-src/iterated_traces.tex`, Definition 2.12 (lines 328-331, the
right unit triangle), proof of Proposition 6.11 (lines 1110-1111) and Figure `fig:shadow_isomorphism_unit` (PDF Figure
6.15, p. 21), read in mirror image for `θ_{U_A,M}`.

## Upper side

`lem_shadow_rearrangement_unit_contraction_left_upper` (G3's split): the same three steps for the upper functor and
`gammaDoublePrimeUpper` from (ZZ') of `Cattrace.Paper.ShadowTriangleRotationUpper` (`triangleRotationUpper'`); its module is
not this one.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : ShadowDatum .lower A) (M : A ⟶ A)

/-- **Form (i) of the claim: `γ''_M = Sh(c_M⁻¹)`** (DAG node `lem_shadow_rearrangement_unit_contraction_left_lower`,
step 2): `γ''_M = Sh((△⁻¹ ▷ M) ; l°_M ; r°_M⁻¹ ; (M ◁ △))` as 2-cells `Sh(T ⊙ M) ⇒ Sh(M ⊙ T)`, the inverse of the
`△`-conjugated unit swap `c_M = (M ◁ △⁻¹) ; r°_M ; l°_M⁻¹ ; (△ ▷ M)` carried by the shadow functor. Proof: precompose
(ZZ') `triangleRotation' d M` with `Sh((△⁻¹ ▷ M) ; l°_M)`; the left side collapses to `γ''_M` by the functoriality of
`Sh` and the cancellations `l°_M ; l°_M⁻¹ = id`, `(△⁻¹ ; △) ▷ M = id`. -/
theorem unitContractionLeft_eq :
    (gammaDoublePrime d M).hom =
      (shadowFunctor d).map
        ((d.triangle.inv ▷ M ≫ (λ_ M).hom) ≫ ((ρ_ M).inv ≫ M ◁ d.triangle.hom)) := by
  rw [Functor.map_comp, ← triangleRotation' d M, ← Category.assoc, ← Functor.map_comp]
  have h : (d.triangle.inv ▷ M ≫ (λ_ M).hom) ≫ ((λ_ M).inv ≫ d.triangle.hom ▷ M) = 𝟙 (d.T ≫ M) := by
    simp
  rw [h, Functor.map_id, Category.id_comp]

/-- **The unit contraction of the double loop, left form** (DAG node
`lem_shadow_rearrangement_unit_contraction_left_lower`, the claim): `γ''_M ; Sh((M ◁ △⁻¹) ; r°_M) = Sh((△⁻¹ ▷ M) ; l°_M)` as
2-cells `Sh(T ⊙ M) ⇒ Sh(M)` of `B(I, I)`, for a lower one-sided dualizability datum `d` and `M : A ⟶ A`, with
`Sh = shadowFunctor d`, `△ = d.triangle`, `T = d.T` and `γ''_M = gammaDoublePrime d M`. Contracting the inner pair of the
double loop `Sh(T ⊙ M)` by `△⁻¹`, and rotating the loop by `γ''` so that the other pair becomes the inner one and
contracting that, give the same 2-cell. Proof (the module docstring, steps 1-3): (ZZ') of
`lem_shadow_triangle_rotation_lower` (`triangleRotation'`) gives `γ''_M = Sh(c_M⁻¹)` (`unitContractionLeft_eq`), and
postcomposing with `Sh((M ◁ △⁻¹) ; r°_M)` cancels `(M ◁ △) ; (M ◁ △⁻¹)` and `r°_M⁻¹ ; r°_M` by the functoriality of
`Sh` and of `M ◁ −`. The paper draws only the unit condition for `θ_{M,U_A}` (line 1110); this is the region of
Figure 6.15 for `θ_{U_A,M}`, read in mirror image. -/
theorem unitContractionLeft :
    (gammaDoublePrime d M).hom ≫ (shadowFunctor d).map (M ◁ d.triangle.inv ≫ (ρ_ M).hom) =
      (shadowFunctor d).map (d.triangle.inv ▷ M ≫ (λ_ M).hom) := by
  rw [unitContractionLeft_eq, Functor.map_comp, Category.assoc, ← Functor.map_comp]
  have h : ((ρ_ M).inv ≫ M ◁ d.triangle.hom) ≫ (M ◁ d.triangle.inv ≫ (ρ_ M).hom) = 𝟙 M := by
    simp
  rw [h, Functor.map_id, Category.comp_id]

end ShadowDatum

end Cattrace
