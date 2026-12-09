import Cattrace.Paper.CompareThreeShadowsPentagonCells
import Cattrace.Bicategory.Monoidal.UnitEndomorphismCategory

/-! # `CompareThreeShadowsRearrangementCompat.Reduction`: the left residue from two bridges and three squares

G3 (RESIDUES worker, 2026-10-30), the left half of the scratch `lean/.sandbox/G3/lem_compare_3_shadows_rearrangement_compat/Reduction.lean`
(a8b00, 2026-10-25), landed as a part of `lem_compare_3_shadows_rearrangement_compat` (the mirror of the right worker's
`…CompatRight.Reduction`): both sides of the claim pass through the necklace normal forms, `A3 → C1^{Z₀'} → NA^{slot}(Z₀') → NB^{slot}(Z₀') →
B^{Z₀'} → B3` (`pentLRho = pentLA3Open ≪≫ gamma1Slot (pentLZ0) ≪≫ pentLRhoB`, `gamma1Slot = g1sA ≪≫ gamma1SlotXi ≪≫ g1sB⁻¹`) and
`A3 → A4 → 𝔚_A(Z₀) → N(Π_A)(Z₀) → N(Π_B)(Z₀) → 𝔚_B(Z₀) → B3` (`γ_T ; pre ; pentLPsi ; F-comp`, `pentLPsi = pentLNormA ≪≫ pentLNA_eq_NB ≪≫
pentLNormB⁻¹`), so the claim follows from two bridges `bridgeA`, `bridgeB` between the normal forms and the three squares `sideA`, `xi`,
`sideB` (`SideA`, `Xi`, `SideB` state them from the `N_full` routes). No `sorry`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory Cattrace.EndMonoidal CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}


/-- The left residue from two bridges and three squares (hom level): `sideA` the opening of `A3` by `γ₁`'s slot program against the symmetry,
`pre` and the `A`-frame normalization; `xi` the two Ξ-blocks across the bridges; `sideB` `g1sB` backwards and the closing `pentLRhoB` against
the `B`-frame normalization backwards and `F-comp`. -/
theorem compareThreeShadows_rearrangement_compat_of_bridges (d : TwoDualizableData A) (M N P : A ⟶ A)
    (bridgeA : gamma1SlotNA d M N P (pentLZ0 d) ≅ pentLNA d M N P (d.coevDual ≫ d.coev))
    (bridgeB : gamma1SlotNB d M N P (pentLZ0 d) ≅ pentLNB d M N P (d.coevDual ≫ d.coev))
    (sideA : (pentLA3Open d M N P).hom ≫ (g1sA d M N P (pentLZ0 d)).hom ≫ bridgeA.hom =
      (β_ (pentLS d M N P) (pentLQplus d M N P)).hom ≫ pentLPre d M N P ≫ (pentLNormA d M N P (d.coevDual ≫ d.coev)).hom)
    (xi : bridgeA.hom ≫ (pentLNA_eq_NB d M N P (d.coevDual ≫ d.coev)).hom =
      (gamma1SlotXi d M N P (pentLZ0 d)).hom ≫ bridgeB.hom)
    (sideB : (g1sB d M N P (pentLZ0 d)).inv ≫ (pentLRhoB d M N P).hom =
      bridgeB.hom ≫ (pentLNormB d M N P (d.coevDual ≫ d.coev)).inv ≫ (pentLFComp d M N P).hom) :
    (pentLRho d M N P).hom =
      (β_ (pentLS d M N P) (pentLQplus d M N P)).hom ≫ pentLPre d M N P ≫
        (pentLPsi d M N P (d.coevDual ≫ d.coev)).hom ≫ (pentLFComp d M N P).hom := by
  simp only [pentLRho, gamma1Slot, pentLPsi, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [sideB, ← reassoc_of% xi, reassoc_of% sideA]

end TwoDualizableData

end Cattrace
