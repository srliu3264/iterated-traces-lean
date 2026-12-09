import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.UnitSquare
import Cattrace.Paper.ShadowEitherSideUnitWeak
import Cattrace.Bicategory.Monoidal.ShadowIsomorphism
import Cattrace.Paper.ShadowEitherSide
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The unit axiom of the raw lower rotation at the second box `𝟙`: a citation of the landed unit triangle

One theorem; no `sorry` in this module (typed and proved by SHEAF G4 hand S1U, 2026-12-02):

`TwoDualizableData.unitAxiomSnd d X : UnitAxiomSnd d X`

for a 2-dualizable datum `d : TwoDualizableData A` and a box `X : A ⟶ A`. The proposition is that of its statement module, unchanged
(`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.UnitSquare`, where it carries the label (U-a)). With `C`, `E` the source and the
sink of the datum, `⟨φ⟩ = Cattrace.ScalarBox.shLoMap C E φ` the lower word `sh` on a 2-cell `φ` of its box, `△ = d.triangle` the triangle 2-cell,
`T` the zigzag 1-cell, and `Γ = ShadowEvents.gammaLower (lowerEvents d) (lowerEvents d)` the raw lower rotation at the events of the datum, it
reads

`⟨X ◁ (△ ▷ 𝟙)⟩ ; Γ(X, 𝟙) ; ⟨λ_{T ⊙ X} ; (△⁻¹ ▷ X) ; λ_X⟩ = ⟨(X ◁ λ_𝟙) ; ρ_X⟩`, 2-cells `sh(X ⊙ (𝟙 ⊙ 𝟙)) ⟶ sh X`:

the rotation at the second box `𝟙`, between the inserted triangle and the removed one, is the unitor word.

## The class

The theorem binds `SymmetricMonoidalBicategoryWeak`.

## Proof

The statement is the landed first unit triangle of the lower shadow over a weak symmetric monoidal bicategory,
`ShadowDatum.thetaLower_leftUnitor_weak` (`Cattrace.Paper.ShadowEitherSideUnitWeak`, node `lem_shadow_either_side_unit_lower_weak`):
`θ_{X,𝟙} ; Sh(λ_X) = Sh(ρ_X)`, taken at the lower shadow datum `d.toOneDualizableData.toShadowDatum` of `d`
(`Cattrace.Paper.ShadowEitherSide`). The steps:

* `ShadowDatum.thetaLower_hom` (`Cattrace.Bicategory.Monoidal.ShadowIsomorphism`) writes `θ` as: the triangle inserted, the rotation
  `γ`, the triangle removed;
* the insertion `X ◁ (λ_𝟙⁻¹ ; (△ ▷ 𝟙))` behind `X ◁ λ_𝟙` is `X ◁ (△ ▷ 𝟙)`;
* the removal `𝟙 ◁ ((△⁻¹ ▷ X) ; λ_X)` followed by `λ_X` is `λ_{T ⊙ X} ; (△⁻¹ ▷ X) ; λ_X` (Mathlib's `leftUnitor_naturality`);
* the shadow functor respects composition (`Functor.map_comp`);
* the result is the proposition by definition: the rotation `ShadowDatum.gammaLower` and the shadow functor of the library at this
  datum are the raw rotation at `lowerEvents d` and `Cattrace.ScalarBox.shLoMap C E` (the closing `exact`).

**Source.** Campbell–Ponto, the unit triangle of the shadow isomorphism in the proof of Proposition 6.11, through the landed theorem
named above; the form at raw events is that of G4's direct route for the weak big square, where it is the hypothesis `hUa` of
`TwoDualizableData.scalarHeadUnitSquare_of_parts` (`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.UnitSquare`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B} (d : TwoDualizableData A)

/-- **(U-a)** (see `UnitAxiomSnd`): the citation of `ShadowDatum.thetaLower_leftUnitor_weak` at the lower datum of `d`. Steps:
`thetaLower_hom`; the insertion `X ◁ (λ_𝟙⁻¹ ≫ △ ▷ 𝟙)` is `X ◁ λ_𝟙⁻¹` then `X ◁ (△ ▷ 𝟙)`; the removal `𝟙 ◁ (△⁻¹ ▷ X ≫ λ_X)` followed by
`λ_X` is `λ_{T ≫ X} ≫ △⁻¹ ▷ X ≫ λ_X` (`leftUnitor_naturality`); functoriality of the shadow. -/
theorem unitAxiomSnd (X : A ⟶ A) : UnitAxiomSnd d X := by
  have h := ShadowDatum.thetaLower_leftUnitor_weak d.toOneDualizableData.toShadowDatum X
  rw [ShadowDatum.thetaLower_hom] at h
  simp only [Category.assoc] at h
  have e1 : X ◁ (λ_ (𝟙 A)).hom ≫
        X ◁ ((λ_ (𝟙 A)).inv ≫ d.toOneDualizableData.toShadowDatum.triangle.hom ▷ 𝟙 A) =
      X ◁ (d.toOneDualizableData.toShadowDatum.triangle.hom ▷ 𝟙 A) := by
    rw [← Bicategory.whiskerLeft_comp, Iso.hom_inv_id_assoc]
  have e2 : 𝟙 A ◁ (d.toOneDualizableData.toShadowDatum.triangle.inv ▷ X ≫ (λ_ X).hom) ≫ (λ_ X).hom =
      (λ_ (d.toOneDualizableData.toShadowDatum.T ≫ X)).hom ≫
        d.toOneDualizableData.toShadowDatum.triangle.inv ▷ X ≫ (λ_ X).hom := by
    rw [leftUnitor_naturality]
  have key : (ShadowDatum.shadowFunctor d.toOneDualizableData.toShadowDatum).map
          (X ◁ (d.toOneDualizableData.toShadowDatum.triangle.hom ▷ 𝟙 A)) ≫
        (ShadowDatum.gammaLower d.toOneDualizableData.toShadowDatum d.toOneDualizableData.toShadowDatum X (𝟙 A)).hom ≫
        (ShadowDatum.shadowFunctor d.toOneDualizableData.toShadowDatum).map
          ((λ_ (d.toOneDualizableData.toShadowDatum.T ≫ X)).hom ≫
            d.toOneDualizableData.toShadowDatum.triangle.inv ▷ X ≫ (λ_ X).hom) =
      (ShadowDatum.shadowFunctor d.toOneDualizableData.toShadowDatum).map (X ◁ (λ_ (𝟙 A)).hom ≫ (ρ_ X).hom) := by
    rw [← e1, ← e2]
    simp only [Functor.map_comp, Category.assoc]
    rw [h]
  exact key

end TwoDualizableData

end Cattrace
