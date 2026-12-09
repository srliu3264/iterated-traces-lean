import Cattrace.Paper.ShadowEitherSide
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Paper.ShadowZigzagTransport
import Cattrace.Paper.ShadowTriangleRotation

/-!
# The contraction identity of the double loop (lower side)

DAG node `lem_shadow_rearrangement_unit_contraction_lower` (G1): the one region of Figure
`fig:shadow_isomorphism_unit` (Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz theorems*,
PDF Figure 6.15, p. 21; the proof of Proposition 6.11, line 1111, "naturality of the monoidal symmetry map and
the unit maps") that is not a naturality: the region `A2 → A3 → B3 = A4` against `A2 → B2 → C2 → B3`, freed of
the pseudonaturality 2-cells of `b` that the figure's right column carries.

Setting: `B` a symmetric monoidal bicategory, `d : ShadowDatum .lower A` a lower one-sided dualizability datum
`(A', C', E', △ : U_A ≅ T, △')` for the 0-cell `A` (`Cattrace.Paper.ShadowEitherSide`, DAG node
`def_shadow_functor_either_side`; `Sh = shadowFunctor d`, `T = d.T`, `△ = d.triangle`), `M : A ⟶ A`, and
`γ'_M := Sh(M ◁ r°_T⁻¹) ; γ_{M,U_A} ; Sh(l°_{T ⊙ M}) : Sh(M ⊙ T) ≅ Sh(T ⊙ M)` (the arrow `A2 ↔ A3` of the
figure: the same closed circuit with two copies of `(C', E')` and one box `M`, drawn with either copy as the
outer loop), which is exactly `Cattrace.ShadowDatum.gammaPrime d M` of `Cattrace.Paper.ShadowZigzagTransport`
(`(shadowFunctor d).mapIso (whiskerLeftIso M (ρ_ d.T).symm) ≪≫ gammaLower d d M (𝟙 A) ≪≫
(shadowFunctor d).mapIso (λ_ (d.T ≫ M))`), reused here, not redefined.

**Claim** (`gammaPrime_contraction`): `γ'_M ; Sh((△⁻¹ ▷ M) ; l°_M) = Sh((M ◁ △⁻¹) ; r°_M)` as 2-cells
`Sh(M ⊙ T) ⇒ Sh(M)`. In words: contracting the inner pair of the double loop `Sh(M ⊙ T)` by `△⁻¹`, and rotating
the loop so that the other pair becomes the inner one and contracting that, give the same 2-cell.

## Proof (the node's three steps)

1. (ZZ) of `lem_shadow_triangle_rotation_lower` (`Cattrace.ShadowDatum.triangleRotation d M`, whose proof is still
   `sorry` in `Cattrace.Paper.ShadowTriangleRotation`): `Sh(r°_M⁻¹ ; (M ◁ △)) ; γ'_M = Sh(l°_M⁻¹ ; (△ ▷ M))` as
   2-cells `Sh(M) ⇒ Sh(T ⊙ M)`.
2. Precompose both sides with `Sh((M ◁ △⁻¹) ; r°_M) : Sh(M ⊙ T) ⇒ Sh(M)`. On the left,
   `Sh((M ◁ △⁻¹) ; r°_M) ; Sh(r°_M⁻¹ ; (M ◁ △)) = Sh((M ◁ △⁻¹) ; r°_M ; r°_M⁻¹ ; (M ◁ △)) = Sh(𝟙) = 𝟙` by the
   functoriality of `Sh` (`Functor.map_comp`, `Functor.map_id`), `r°` and `△` being invertible
   (`Iso.hom_inv_id`, `whiskerLeft_inv_hom`); so the left side becomes `γ'_M`, and the right side
   `Sh((M ◁ △⁻¹) ; r°_M) ; Sh(l°_M⁻¹ ; (△ ▷ M))`.
3. Postcompose with `Sh((△⁻¹ ▷ M) ; l°_M)`: `γ'_M ; Sh((△⁻¹ ▷ M) ; l°_M) = Sh((M ◁ △⁻¹) ; r°_M) ;
   Sh(l°_M⁻¹ ; (△ ▷ M) ; (△⁻¹ ▷ M) ; l°_M) = Sh((M ◁ △⁻¹) ; r°_M)`, since `(△ ▷ M) ; (△⁻¹ ▷ M) = 𝟙`
   (`hom_inv_whiskerRight`) and `l°_M⁻¹ ; l°_M = 𝟙`.

The theorem is therefore proved outright here; its only unproved input is `triangleRotation` (the identity (ZZ),
DAG node `lem_shadow_triangle_rotation_lower`), whose `sorry` the axioms of `gammaPrime_contraction` carry until
that node is proved.

Conventions as in `Cattrace.Paper.ShadowEitherSide`: composition diagrammatic (`f ≫ g` = "`f` then `g`", the
paper's `f ⊙ g`); `l° = λ_`, `r° = ρ_` the unitors of `B`; `f ◁ η`, `η ▷ g` the whiskerings.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : ShadowDatum .lower A) (M : A ⟶ A)

/-- **The contraction identity** (DAG node `lem_shadow_rearrangement_unit_contraction_lower`; the region
`A2 → A3 → B3` against `A2 → B2 → C2 → B3` of Figure 6.15): `γ'_M ; Sh((△⁻¹ ▷ M) ; l°_M) = Sh((M ◁ △⁻¹) ; r°_M)`
as 2-cells `Sh(M ⊙ T) ⇒ Sh(M)`, where `Sh = shadowFunctor d`, `△ = d.triangle`, `T = d.T` and
`γ'_M = gammaPrime d M = Sh(M ◁ r°_T⁻¹) ; γ_{M,U_A} ; Sh(l°_{T⊙M})`.

Proof (the module docstring, steps 1-3): from (ZZ), `Sh(r°_M⁻¹ ; (M ◁ △)) ; γ'_M = Sh(l°_M⁻¹ ; (△ ▷ M))`
(`triangleRotation d M`), by precomposing with `Sh((M ◁ △⁻¹) ; r°_M)` — which cancels the factor
`Sh(r°_M⁻¹ ; (M ◁ △))` — and postcomposing with `Sh((△⁻¹ ▷ M) ; l°_M)` — which cancels `Sh(l°_M⁻¹ ; (△ ▷ M))` —
using the functoriality of `Sh` and the invertibility of `△`, `l°`, `r°`. -/
theorem gammaPrime_contraction :
    (gammaPrime d M).hom ≫ (shadowFunctor d).map (d.triangle.inv ▷ M ≫ (λ_ M).hom) =
      (shadowFunctor d).map (M ◁ d.triangle.inv ≫ (ρ_ M).hom) := by
  -- Step 2, the cancellation on the left: `(M ◁ △⁻¹ ; r°) ; (r°⁻¹ ; M ◁ △) = 𝟙`.
  have hX : (M ◁ d.triangle.inv ≫ (ρ_ M).hom) ≫ ((ρ_ M).inv ≫ M ◁ d.triangle.hom) = 𝟙 (M ≫ d.T) := by
    simp
  -- Step 3, the cancellation on the right: `(l°⁻¹ ; △ ▷ M) ; (△⁻¹ ▷ M ; l°) = 𝟙`.
  have hYZ : ((λ_ M).inv ≫ d.triangle.hom ▷ M) ≫ (d.triangle.inv ▷ M ≫ (λ_ M).hom) = 𝟙 M := by
    simp
  calc (gammaPrime d M).hom ≫ (shadowFunctor d).map (d.triangle.inv ▷ M ≫ (λ_ M).hom)
      = (shadowFunctor d).map (M ◁ d.triangle.inv ≫ (ρ_ M).hom) ≫
          ((shadowFunctor d).map ((ρ_ M).inv ≫ M ◁ d.triangle.hom) ≫ (gammaPrime d M).hom) ≫
            (shadowFunctor d).map (d.triangle.inv ▷ M ≫ (λ_ M).hom) := by
        rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, hX, Functor.map_id,
          Category.id_comp]
    -- Step 1: (ZZ).
    _ = (shadowFunctor d).map (M ◁ d.triangle.inv ≫ (ρ_ M).hom) ≫
          (shadowFunctor d).map ((λ_ M).inv ≫ d.triangle.hom ▷ M) ≫
            (shadowFunctor d).map (d.triangle.inv ▷ M ≫ (λ_ M).hom) := by
        rw [triangleRotation d M]
    _ = (shadowFunctor d).map (M ◁ d.triangle.inv ≫ (ρ_ M).hom) := by
        rw [← Functor.map_comp, hYZ, Functor.map_id, Category.comp_id]

end ShadowDatum

end Cattrace
