import Cattrace.Paper.ShadowTriangleRotationUpper

/-!
# The unit contraction of the upper rearrangement

DAG node `lem_shadow_rearrangement_unit_contraction_upper` (the upper side of
`lem_shadow_rearrangement_unit_contraction`). Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz
theorems*, Figure `fig:shadow_isomorphism_unit` (`II-shadow_isomorphism_unit.tex`; PDF Figure 6.15, p. 21;
line 1111): the region `A2 → A3 → B3 = A4` against `A2 → B2 → C2 → B3`, drawn by the paper for the lower side of
Proposition 6.11; for the upper side the paper draws nothing (proof of Theorem 6.18, line 1244, asserts the
second shadow as an instance of Proposition 6.11), and this module is that region for the upper functor,
datum and rearrangement.

For an upper one-sided dualizability datum `d : ShadowDatum .upper A` (`Cattrace.Paper.ShadowEitherSide`:
`C' : I → A' ⊗ A`, `E' : A ⊗ A' → I`, `T = d.T`, `△ = d.triangle : U_A ≅ T`), the upper shadow functor
`Sh = shadowFunctor d` (`Sh(M) = C' ⊙ b_{A',A} ⊙ (M ⊗ U_{A'}) ⊙ E'`) and `M : A ⟶ A`, with
`γ'_M = gammaPrimeUpper d M = Sh(M ◁ r°_T⁻¹) ; γ^{up}_{M,U} ; Sh(l°_{T⊙M}) : Sh(M ⊙ T) ≅ Sh(T ⊙ M)`
(`Cattrace.Paper.ShadowZigzagTransportUpper`, built on the upper rearrangement `gammaUpper`), the claim is

`γ'_M ; Sh((△⁻¹ ▷ M) ; l°_M) = Sh((M ◁ △⁻¹) ; r°_M)` as 2-cells `Sh(M ⊙ T) ⇒ Sh(M)`:

contracting the inner pair of the double loop by `△⁻¹`, and rotating the loop so that the other pair becomes
the inner one and contracting that, give the same 2-cell.

## Proof (the node's three steps)

1. (ZZ) of `lem_shadow_triangle_rotation_upper`, `Cattrace.ShadowDatum.triangleRotationUpper`:
   `Sh(r°_M⁻¹ ; (M ◁ △)) ; γ'_M = Sh(l°_M⁻¹ ; (△ ▷ M))` as 2-cells `Sh(M) ⇒ Sh(T ⊙ M)`.
2. Precompose with `Sh((M ◁ △⁻¹) ; r°_M)`: on the left, `Sh((M ◁ △⁻¹) ; r°_M ; r°_M⁻¹ ; (M ◁ △)) = Sh(𝟙) = 𝟙`
   (functoriality of `Sh`, `r°_M` and `△` invertible, `M ◁ −` functorial), so the left side is `γ'_M`; the right
   side is `Sh(c_M)` with `c_M = (M ◁ △⁻¹) ; r°_M ; l°_M⁻¹ ; (△ ▷ M)`. Hence `γ'_M = Sh(c_M)`.
3. Postcompose with `Sh((△⁻¹ ▷ M) ; l°_M)`: `Sh(c_M ; (△⁻¹ ▷ M) ; l°_M) = Sh((M ◁ △⁻¹) ; r°_M)`, since
   `(△ ▷ M) ; (△⁻¹ ▷ M) = 𝟙` and `l°_M⁻¹ ; l°_M = 𝟙`. This is the claim.

The mirror dictionary and the transport `β : Sh° ≅ Sh` enter only inside `γ^{up}` and inside the proof of (ZZ);
the three steps use only the composition structure of `B` for `⊙` and the functoriality of `Sh`, so they are
the lower node's steps verbatim (the lower sibling is `gammaPrime_contraction` in
`Cattrace.Paper.ShadowRearrangementUnitContraction`, proved from `triangleRotation` in the same three steps).
Composition is diagrammatic (`f ≫ g` is the paper's `f ⊙ g`); `λ_`, `ρ_` are the unitors `l°`, `r°` of `B`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : ShadowDatum .upper A) (M : A ⟶ A)

/-- **The contraction identity, upper side** (DAG node `lem_shadow_rearrangement_unit_contraction_upper`; the region
`A2 → A3 → B3` against `A2 → B2 → C2 → B3` of Figure 6.15, read for the second shadow of Theorem 6.18):
`γ'_M ; Sh((△⁻¹ ▷ M) ; l°_M) = Sh((M ◁ △⁻¹) ; r°_M)` as 2-cells `Sh(M ⊙ T) ⇒ Sh(M)`, where `Sh = shadowFunctor d` is
the upper shadow functor, `△ = d.triangle`, `T = d.T` and
`γ'_M = gammaPrimeUpper d M = Sh(M ◁ r°_T⁻¹) ; γ^{up}_{M,U_A} ; Sh(l°_{T⊙M})`. The mirror of `gammaPrime_contraction`.

Proof (the module docstring, steps 1-3): from (ZZ), `Sh(r°_M⁻¹ ; (M ◁ △)) ; γ'_M = Sh(l°_M⁻¹ ; (△ ▷ M))`
(`triangleRotationUpper d M`), by precomposing with `Sh((M ◁ △⁻¹) ; r°_M)` — which cancels the factor
`Sh(r°_M⁻¹ ; (M ◁ △))` — and postcomposing with `Sh((△⁻¹ ▷ M) ; l°_M)` — which cancels `Sh(l°_M⁻¹ ; (△ ▷ M))` —
using the functoriality of `Sh` and the invertibility of `△`, `l°`, `r°`. -/
theorem gammaPrimeUpper_contraction :
    (gammaPrimeUpper d M).hom ≫ (shadowFunctor d).map (d.triangle.inv ▷ M ≫ (λ_ M).hom) =
      (shadowFunctor d).map (M ◁ d.triangle.inv ≫ (ρ_ M).hom) := by
  -- Step 2, the cancellation on the left: `(M ◁ △⁻¹ ; r°) ; (r°⁻¹ ; M ◁ △) = 𝟙`.
  have hX : (M ◁ d.triangle.inv ≫ (ρ_ M).hom) ≫ ((ρ_ M).inv ≫ M ◁ d.triangle.hom) = 𝟙 (M ≫ d.T) := by
    simp
  -- Step 3, the cancellation on the right: `(l°⁻¹ ; △ ▷ M) ; (△⁻¹ ▷ M ; l°) = 𝟙`.
  have hYZ : ((λ_ M).inv ≫ d.triangle.hom ▷ M) ≫ (d.triangle.inv ▷ M ≫ (λ_ M).hom) = 𝟙 M := by
    simp
  calc (gammaPrimeUpper d M).hom ≫ (shadowFunctor d).map (d.triangle.inv ▷ M ≫ (λ_ M).hom)
      = (shadowFunctor d).map (M ◁ d.triangle.inv ≫ (ρ_ M).hom) ≫
          ((shadowFunctor d).map ((ρ_ M).inv ≫ M ◁ d.triangle.hom) ≫ (gammaPrimeUpper d M).hom) ≫
            (shadowFunctor d).map (d.triangle.inv ▷ M ≫ (λ_ M).hom) := by
        rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, hX, Functor.map_id,
          Category.id_comp]
    -- Step 1: (ZZ), upper side.
    _ = (shadowFunctor d).map (M ◁ d.triangle.inv ≫ (ρ_ M).hom) ≫
          (shadowFunctor d).map ((λ_ M).inv ≫ d.triangle.hom ▷ M) ≫
            (shadowFunctor d).map (d.triangle.inv ▷ M ≫ (λ_ M).hom) := by
        rw [triangleRotationUpper d M]
    _ = (shadowFunctor d).map (M ◁ d.triangle.inv ≫ (ρ_ M).hom) := by
        rw [← Functor.map_comp, hYZ, Functor.map_id, Category.comp_id]

end ShadowDatum

end Cattrace
