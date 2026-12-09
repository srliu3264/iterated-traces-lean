import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftBraidXiForm
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue.BraidCancel
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.Halves
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraLeft.XiSyllepsisDefs

/-!
# The left tetrahedron T1 of (Σ): the upper side in four-letter form

DAG node `lem_three_block_swaps_residue_tetra_left`, part `TetraLeft/TopForm` (G2 hand t1, 2026-12-02). Source: Campbell–Ponto, proof of
Proposition 6.11, Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111). Letters as in `SwapsResidue.Halves`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

variable (X X' Y Y' Z Z' : B)

/-- REGION T1-top (DAG node `lem_three_block_swaps_residue_tetra_left`): the upper side of the left tetrahedron is the upper route
`xiAssocSyllepsisTop By Z X' Bx` of the four-letter square with one full turn, whiskered by the tail of the shift, followed by the
inverse unit of `a` at `(X', Bx, W)`.

Proof (in words). Rewrite `Θ_L = cyclicShiftBraidL X X' W Y'` inside `swapTopBlockL` by brick G (`cyclicShiftBraidL_eq_xi_syllepsis`):
the unit of `a` at `(W, X', Bx)`, `Ξ⁻¹_{Bx,W,X'}`, `ν_{X',Bx⊗W}`, the inverse unit of `a` at `(X', Bx, W)`. With the first two factors of
`swapTopBlockL` (the counit of `a` at `(Bx, By, Bz)`, the pseudonaturality cell of `b` at `(a•_{By,Z,X'}, U_{Bx})`) and `Ξ_{Bx,By,Bz}`
these are, in this order, the six factors of `xiAssocSyllepsisTop By Z X' Bx` and the closing inverse unit; every factor is whiskered
by the same 1-cells on both sides, so the two `≪⊗≫`-chains differ by associators and unitors of `B` only (`bicategory`). -/
theorem swapsResidue_tetra_left_top_form :
    whiskerRightIso (threeBlockXiIsoA (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X')) (cyclicShiftThree X X' Y Y' Z Z') ≪≫
        swapTopBlockL X X' Y Y' Z Z' =
      Iso.refl _ ≪⊗≫
        whiskerRightIso (xiAssocSyllepsisTop (Y ⊗ Z') Z X' (X ⊗ Y')) (openingsResidueTailShift X X' Y Y' Z Z') ≪⊗≫
        whiskerLeftIso (assocInv (Y ⊗ Z') (Z ⊗ X') (X ⊗ Y') ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 (X ⊗ Y')) ≫ assoc ((Y ⊗ Z') ⊗ Z) X' (X ⊗ Y') ≫ braid ((Y ⊗ Z') ⊗ Z) (X' ⊗ (X ⊗ Y')))
          (whiskerRightIso (assocUnit X' (X ⊗ Y') ((Y ⊗ Z') ⊗ Z)).symm ((assocInv X' X Y' ⊗ₘ 𝟙 ((Y ⊗ Z') ⊗ Z)) ≫ assoc (X' ⊗ X) Y' ((Y ⊗ Z') ⊗ Z) ≫ (𝟙 (X' ⊗ X) ⊗ₘ (assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z)))) ≪⊗≫
        Iso.refl _ := by
  ext
  simp only [swapTopBlockL, cyclicShiftBraidL_eq_xi_syllepsis, xiAssocSyllepsisTop, threeBlockXiIsoA, bicategoricalIsoComp,
    Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end Cattrace.BraidedMonoidalBicategory
