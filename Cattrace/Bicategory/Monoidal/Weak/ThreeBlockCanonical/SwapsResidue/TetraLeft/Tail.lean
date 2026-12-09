import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue.BraidCancel
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraLeft.XiSyllepsisDefs

/-!
# The left tetrahedron T1 of (Σ): the inert tail

DAG node `lem_three_block_swaps_residue_tetra_left`, part `TetraLeft/Tail` (G2 hand t1, 2026-12-02). Source: Campbell–Ponto, proof of
Proposition 6.11, Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111). Letters as in `SwapsResidue.Halves`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

section Sandwich

variable {C : Type u} [Bicategory.{w, v} C]

/-- **The sandwich cancellation, on the right** (generic; the mirror of `whisker_sandwich_cancel`): a 2-cell `θ` acting on the segment
before a word `h` that an invertible bookkeeping cell `τ : k ≫ m ≅ h` splits is carried across the splitting unchanged —
`s ◁ τ⁻¹ ; (θ ▷ k) ▷ m ; t ◁ τ = θ ▷ h` (`whisker_exchange`, then `τ⁻¹ ; τ = 𝟙`). -/
theorem whisker_sandwich_cancel_right {P Q M R : C} {s t : P ⟶ Q} (θ : s ⟶ t) {k : Q ⟶ M} {m : M ⟶ R} {h : Q ⟶ R}
    (τ : k ≫ m ≅ h) :
    s ◁ τ.inv ≫ (α_ s k m).inv ≫ (θ ▷ k) ▷ m ≫ (α_ t k m).hom ≫ t ◁ τ.hom = θ ▷ h := by
  calc _ = (s ◁ τ.inv ≫ θ ▷ (k ≫ m)) ≫ t ◁ τ.hom := by bicategory
    _ = (θ ▷ h ≫ t ◁ τ.inv) ≫ t ◁ τ.hom := by rw [whisker_exchange]
    _ = _ := by rw [Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]

end Sandwich

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

variable (X X' Y Y' Z Z' : B)

/-- The word after the closing associators `xiAssocSyllepsisClose By Z X' Bx` in the first-block form of the shift:
`((U_X' ⊗ a•_{Bx,Y,Z'}) ⊗ U_Z) ⊙ (a•_{X',V,Z'} ⊗ U_Z) ⊙ a_{X'⊗V,Z',Z} ⊙ (φ ⊗ U_{Ez}) ⊙ a_{Ex,Ey,Ez}` (the last five factors of the
source of `swapsResidueLinkLeftTail`). No cell of the left tetrahedron acts on it. -/
abbrev swapsResidueTetraLeftInert : (X' ⊗ ((X ⊗ Y') ⊗ (Y ⊗ Z'))) ⊗ Z ⟶ (X' ⊗ X) ⊗ ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)) :=
  ((𝟙 X' ⊗ₘ assocInv (X ⊗ Y') Y Z') ⊗ₘ 𝟙 Z) ≫ (assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫ assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z ≫ ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)

/-- **The tail cell of T1**: the closing associators `(U_X' ⊗ a•_{Bx,By,Z}) ⊙ a•_{X',Bx⊗By,Z}` followed by the inert word are the tail
`openingsResidueTailShift` of `cyclicShiftThree X X' Y Y' Z Z'` after its braiding — the naturality of `a•` at `(U_X', a•_{Bx,Y,Z'}, U_Z)`
(inverse), `tensorLeftComp` and the landed cell `rebracketPostA ≪≫ rebracketPostB` (the third, fourth and fifth factors of
`swapsResidueLinkLeftTail`; the last factor of `cyclicShiftThreeFirstIso X X' Y Y' Z Z'`). -/
def swapsResidueTetraLeftTailIso :
    xiAssocSyllepsisClose (Y ⊗ Z') Z X' (X ⊗ Y') ≫ swapsResidueTetraLeftInert X X' Y Y' Z Z' ≅ openingsResidueTailShift X X' Y Y' Z Z' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') (Y ⊗ Z') Z)
      (whiskerRightIso (assocInvNat (𝟙 X') (assocInv (X ⊗ Y') Y Z') (𝟙 Z)).symm ((assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫ assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z ≫ ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    whiskerRightIso (tensorLeftComp X' (assocInv (X ⊗ Y') (Y ⊗ Z') Z) (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z))
      (openingsResidueFirstTail X X' Y Y' Z Z') ≪⊗≫
    (rebracketPostA X' X Y' Y Z' Z ≪≫ rebracketPostB X' X Y' Y Z' Z) ≪⊗≫
    Iso.refl _

end Cattrace.BraidedMonoidalBicategory
