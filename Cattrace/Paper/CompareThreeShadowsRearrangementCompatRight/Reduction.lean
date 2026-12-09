import Cattrace.Paper.CompareThreeShadowsPentagonRightCells
import Cattrace.Bicategory.Monoidal.UnitEndomorphismCategory

/-! # `CompareThreeShadowsRearrangementCompatRight.Reduction`: the right residue from two bridges and three squares

G3 (right residue worker, 2026-10-30), the right half of the scratch `lean/.sandbox/G3/lem_compare_3_shadows_rearrangement_compat/Reduction.lean`
(a8b00, 2026-10-25), landed so that the reduction of `lem_compare_3_shadows_rearrangement_compat_right` is a part: both sides of the claim
pass through the necklace normal forms, `A3' → C1'^{Z₀'} → N'A^{slot}(Z₀') → N'B^{slot}(Z₀') → B'^{Z₀'} → B3'`
(`pentRRho = pentRA3Open ≪≫ gamma1SlotR (pentRZ0) ≪≫ pentRRhoB`, `gamma1SlotR = g1rA ≪≫ gamma1SlotRXi ≪≫ g1rB⁻¹`) and
`A3' → A4' → 𝔚'_A(Z₀) → N'(Π'_A)(Z₀) → N'(Π'_B)(Z₀) → 𝔚'_B(Z₀) → B3'` (`γ_T ; pre' ; pentRPsi ; F-comp`, `pentRPsi = pentRNormA ≪≫
pentRNA_eq_NB ≪≫ pentRNormB⁻¹`), so the claim follows from two bridges `bridgeA`, `bridgeB` between the normal forms and the three squares
`sideA`, `xi`, `sideB` (`SideA`, `Xi`, `SideB` state them from the `N_full` routes). No `sorry`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory Cattrace.EndMonoidal CategoryTheory.Prod

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

/-- The right residue from two bridges and three squares (`pentRRho = pentRA3Open ; gamma1SlotR (pentRZ0) ; pentRRhoB`,
`gamma1SlotR = g1rA ; Ξ'^Z ; g1rB⁻¹`, `pentRPsi = pentRNormA ; pentRNA_eq_NB ; pentRNormB⁻¹`). -/
theorem compareThreeShadows_rearrangement_compat_right_of_bridges (d : TwoDualizableData A) (M N P : A ⟶ A)
    (bridgeA : gamma1SlotRNA d M N P (pentRZ0 d) ≅ pentRNA d M N P (d.coevDual ≫ d.coev))
    (bridgeB : gamma1SlotRNB d M N P (pentRZ0 d) ≅ pentRNB d M N P (d.coevDual ≫ d.coev))
    (sideA : (pentRA3Open d M N P).hom ≫ (g1rA d M N P (pentRZ0 d)).hom ≫ bridgeA.hom =
      (β_ (pentRS d M N P) (pentRQplus d M N P)).hom ≫ pentRPre d M N P ≫ (pentRNormA d M N P (d.coevDual ≫ d.coev)).hom)
    (xi : bridgeA.hom ≫ (pentRNA_eq_NB d M N P (d.coevDual ≫ d.coev)).hom =
      (gamma1SlotRXi d M N P (pentRZ0 d)).hom ≫ bridgeB.hom)
    (sideB : (g1rB d M N P (pentRZ0 d)).inv ≫ (pentRRhoB d M N P).hom =
      bridgeB.hom ≫ (pentRNormB d M N P (d.coevDual ≫ d.coev)).inv ≫ (pentRFComp d M N P).hom) :
    (pentRRho d M N P).hom =
      (β_ (pentRS d M N P) (pentRQplus d M N P)).hom ≫ pentRPre d M N P ≫
        (pentRPsi d M N P (d.coevDual ≫ d.coev)).hom ≫ (pentRFComp d M N P).hom := by
  simp only [pentRRho, gamma1SlotR, pentRPsi, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [sideB, ← reassoc_of% xi, reassoc_of% sideA]

end TwoDualizableData

end Cattrace
