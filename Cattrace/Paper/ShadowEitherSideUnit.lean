import Cattrace.Paper.ShadowEitherSide
import Cattrace.Bicategory.Monoidal.ShadowIsomorphism
import Cattrace.Paper.ShadowRearrangementUnitContraction

/-!
# The first unit triangle of the lower shadow: `θ_{M,U} ; Sh(l°_M) = Sh(r°_M)`

DAG node `lem_shadow_either_side_unit_lower` (the lower side of `lem_shadow_either_side_unit`, the first half
of axiom (U) of `lem_shadow_either_side`). Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz
theorems*, proof of Proposition 6.11 (`literature/iterated_traces-src/iterated_traces.tex` lines 1090-1111) and
Figure `fig:shadow_isomorphism_unit` (`II-shadow_isomorphism_unit.tex`; PDF Figure 6.15, p. 21), whose regions
the paper leaves to "naturality of the monoidal symmetry map and the unit maps".

For a lower one-sided dualizability datum `d : ShadowDatum .lower A` (`Cattrace.Paper.ShadowEitherSide`; `T = d.T`,
`△ = d.triangle : U_A ≅ T`), the lower shadow functor `Sh = shadowFunctor d` and `M : A ⟶ A`, with the shadow
isomorphism `θ_{M,U} = thetaLower d d M (𝟙 A)` (`Cattrace.Bicategory.Monoidal.ShadowIsomorphism`):

`θ_{M,U_A} ; Sh(l°_M) = Sh(r°_M)` as 2-cells `Sh(M ⊙ U_A) ⇒ Sh(M)`,

the field `θ_leftUnitor` of `Cattrace.ShadowStructure` for the lower shadow (`ShadowDatum.shadowStructure`,
`Cattrace.Paper.ShadowEitherSideShadow`, which imports this module and takes `thetaLower_leftUnitor` as that field;
the mirror on the upper side is `thetaUpper_leftUnitor` of `Cattrace.Paper.ShadowEitherSideUnitUpper`). One module per
node (`dag/README.md` § Modules): the statement was first placed in `ShadowEitherSideShadow` as the `sorry` theorem
`shadowStructure_leftUnitor`, so that the shadow structure could be assembled; it now lives here, proved, and
`shadowStructure_leftUnitor` is its one-line instance.

## Proof (the node's five steps; the nodes of Figure 6.15 as the node names them)

`θ_{M,U} = Sh(M ◁ (l°_U⁻¹ ; (△ ▷ U))) ; γ_{M,U} ; Sh(U ◁ ((△⁻¹ ▷ M) ; l°_M))` (`thetaLower_hom`), with
`γ_{M,U} = gammaLower d d M (𝟙 A)` and `γ'_M = gammaPrime d M = Sh(M ◁ r°_T⁻¹) ; γ_{M,U} ; Sh(l°_{T⊙M})`.

1. *Region Z2-Z3-A2-A1* (`rightUnitor_naturality`, `unitors_inv_equal`): `(l°_U⁻¹ ; (△ ▷ U)) ; r°_T = △` in `B(A, A)`,
   since `(△ ▷ U) ; r°_T = r°_U ; △` and `l°_U⁻¹ = r°_U⁻¹` on the unit 1-cell; so
   `Sh(M ◁ (l°_U⁻¹ ; (△ ▷ U))) ; Sh(M ◁ r°_T) = Sh(M ◁ △)`.
2. *Region Z3-Y3-A3-A2* (the definition of `γ'_M`): `γ_{M,U} ; Sh(l°_{T⊙M}) = Sh(M ◁ r°_T) ; γ'_M`, because
   `Sh(M ◁ r°_T) ; Sh(M ◁ r°_T⁻¹) = 𝟙` (`whiskerLeft_hom_inv`).
3. *Region Y3-X5-A4-A3* (`leftUnitor_naturality` at `(△⁻¹ ▷ M) ; l°_M : T ⊙ M ⇒ M`):
   `Sh(U ◁ ((△⁻¹ ▷ M) ; l°_M)) ; Sh(l°_M) = Sh(l°_{T⊙M}) ; Sh((△⁻¹ ▷ M) ; l°_M)`.
4. *The contraction region A2-A3-A4* (`gammaPrime_contraction`, `lem_shadow_rearrangement_unit_contraction_lower`):
   `γ'_M ; Sh((△⁻¹ ▷ M) ; l°_M) = Sh((M ◁ △⁻¹) ; r°_M)`. (The figure draws it with the pseudonaturality 2-cells
   of `b`, which the landed lemma has already absorbed.)
5. *Assembly*: `θ_{M,U} ; Sh(l°_M) = Sh(M ◁ (l°_U⁻¹ ; △ ▷ U)) ; γ_{M,U} ; Sh(l°_{T⊙M}) ; Sh((△⁻¹ ▷ M) ; l°_M)` (step 3)
   `= Sh(M ◁ (l°_U⁻¹ ; △ ▷ U)) ; Sh(M ◁ r°_T) ; γ'_M ; Sh((△⁻¹ ▷ M) ; l°_M)` (step 2)
   `= Sh(M ◁ △) ; γ'_M ; Sh((△⁻¹ ▷ M) ; l°_M)` (step 1) `= Sh(M ◁ △) ; Sh((M ◁ △⁻¹) ; r°_M)` (step 4)
   `= Sh(r°_M)` (`whiskerLeft_hom_inv`, functoriality of `Sh`).

Composition is diagrammatic (`f ≫ g` is the paper's `f ⊙ g`); `λ_`, `ρ_` are the unitors `l°`, `r°` of `B`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : ShadowDatum .lower A) (M : A ⟶ A)

/-- **The first unit triangle of the lower shadow** (DAG node `lem_shadow_either_side_unit_lower`; Figure 6.15):
`θ_{M,U_A} ; Sh(l°_M) = Sh(r°_M)` as 2-cells `Sh(M ⊙ U_A) ⇒ Sh(M)`, where `Sh = shadowFunctor d` is the lower
shadow functor and `θ_{M,U} = thetaLower d d M (𝟙 A)`; the field `θ_leftUnitor` of `ShadowDatum.shadowStructure`.

Proof (the module docstring, steps 1-5): unfold `θ` (`thetaLower_hom`); move `Sh(l°_M)` to the inside by
`leftUnitor_naturality` (step 3); replace `γ_{M,U} ; Sh(l°_{T⊙M})` by `Sh(M ◁ r°_T) ; γ'_M` (step 2, the definition
of `gammaPrime`); contract the first factor to `Sh(M ◁ △)` by `rightUnitor_naturality` and `unitors_inv_equal`
(step 1); apply `gammaPrime_contraction` (step 4); cancel `△ ; △⁻¹` under `M ◁ −` (step 5). -/
theorem thetaLower_leftUnitor :
    (thetaLower d d M (𝟙 A)).hom ≫ (shadowFunctor d).map (λ_ M).hom =
      (shadowFunctor d).map (ρ_ M).hom := by
  -- Step 1, in `B(A, A)`: `(l°_U⁻¹ ; (△ ▷ U)) ; r°_T = △`.
  have h1 : ((λ_ (𝟙 A)).inv ≫ d.triangle.hom ▷ 𝟙 A) ≫ (ρ_ d.T).hom = d.triangle.hom := by
    rw [Category.assoc, rightUnitor_naturality, unitors_inv_equal, Iso.inv_hom_id_assoc]
  -- Step 2: `γ_{M,U} ; Sh(l°_{T⊙M}) = Sh(M ◁ r°_T) ; γ'_M`.
  have h2 : (gammaLower d d M (𝟙 A)).hom ≫ (shadowFunctor d).map (λ_ (d.T ≫ M)).hom =
      (shadowFunctor d).map (M ◁ (ρ_ d.T).hom) ≫ (gammaPrime d M).hom := by
    simp only [gammaPrime, Iso.trans_hom, Functor.mapIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
    rw [← Category.assoc, ← Functor.map_comp, whiskerLeft_hom_inv, Functor.map_id, Category.id_comp]
  -- Step 3: naturality of `l°` at `(△⁻¹ ▷ M) ; l°_M`.
  have h3 : (shadowFunctor d).map (𝟙 A ◁ (d.triangle.inv ▷ M ≫ (λ_ M).hom)) ≫
        (shadowFunctor d).map (λ_ M).hom =
      (shadowFunctor d).map (λ_ (d.T ≫ M)).hom ≫
        (shadowFunctor d).map (d.triangle.inv ▷ M ≫ (λ_ M).hom) := by
    rw [← Functor.map_comp, ← Functor.map_comp, leftUnitor_naturality]
  calc (thetaLower d d M (𝟙 A)).hom ≫ (shadowFunctor d).map (λ_ M).hom
      = (shadowFunctor d).map (M ◁ ((λ_ (𝟙 A)).inv ≫ d.triangle.hom ▷ 𝟙 A)) ≫
          (gammaLower d d M (𝟙 A)).hom ≫
            ((shadowFunctor d).map (𝟙 A ◁ (d.triangle.inv ▷ M ≫ (λ_ M).hom)) ≫
              (shadowFunctor d).map (λ_ M).hom) := by
        rw [thetaLower_hom]; simp only [Category.assoc]
    _ = (shadowFunctor d).map (M ◁ ((λ_ (𝟙 A)).inv ≫ d.triangle.hom ▷ 𝟙 A)) ≫
          ((gammaLower d d M (𝟙 A)).hom ≫ (shadowFunctor d).map (λ_ (d.T ≫ M)).hom) ≫
            (shadowFunctor d).map (d.triangle.inv ▷ M ≫ (λ_ M).hom) := by
        rw [h3]; simp only [Category.assoc]
    _ = ((shadowFunctor d).map (M ◁ ((λ_ (𝟙 A)).inv ≫ d.triangle.hom ▷ 𝟙 A)) ≫
          (shadowFunctor d).map (M ◁ (ρ_ d.T).hom)) ≫
            ((gammaPrime d M).hom ≫ (shadowFunctor d).map (d.triangle.inv ▷ M ≫ (λ_ M).hom)) := by
        rw [h2]; simp only [Category.assoc]
    -- Step 4, the contraction; step 1 on the first factor.
    _ = (shadowFunctor d).map (M ◁ d.triangle.hom) ≫
          (shadowFunctor d).map (M ◁ d.triangle.inv ≫ (ρ_ M).hom) := by
        rw [gammaPrime_contraction, ← Functor.map_comp, ← whiskerLeft_comp, h1]
    -- Step 5.
    _ = (shadowFunctor d).map (ρ_ M).hom := by
        rw [← Functor.map_comp, whiskerLeft_hom_inv_assoc]

end ShadowDatum

end Cattrace
