import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# A zigzag as a swap: the unit inverse on the first two of three letters is the counit on the last two

DAG node `lem_three_block_swaps_residue_tetra_mid` (region S5 of the residue (Σ)), part `TetraMid/XiCoreLRZigzag` of `TetraMid/XiCoreLR`
(`threeBlockXi_assocBot_coreLR`): G3 hand GR for G2 (text protocol), 2026-12-02. Generic, in any bicategory: for `s : a ⟶ b`, `t : b ⟶ a` with a
unit `η : 𝟙 a ≅ s ≫ t` and a counit `ε : t ≫ s ≅ 𝟙 b` satisfying the left triangle identity, the two ways of removing a pair from the word
`s t s` agree — `η⁻¹` on the first two letters, `ε` on the last two. In `TetraMid/XiCoreLR` it is used twice: at `a_{B,C⊗D,A} ⊣ a•_{B,C⊗D,A}`
(`assocUnit_assocCounit_left`) and at `a_{B,C,D} ⊗ U_A ⊣ a•_{B,C,D} ⊗ U_A` (`whiskerRightEquiv_assocUnit_assocCounit_left`). The statement is
written as the chains of that module are (explicit ends, coherence glue between atoms), so that it rewrites them as it stands.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

variable {C : Type u} [Bicategory.{w, v} C]

/-- For an adjoint equivalence datum `(s, t, η, ε)` with the left triangle identity: on the word `s ≫ t ≫ s`, removing the first two letters by
the unit inverse equals removing the last two by the counit. Proof: insert `η⁻¹ ; η` in front of the counit and use the triangle identity. -/
theorem xiCoreLR_zigzag_swap {a b : C} {s : a ⟶ b} {t : b ⟶ a} (η : 𝟙 a ≅ s ≫ t) (ε : t ≫ s ≅ 𝟙 b)
    (tri : η.hom ▷ s ≫ (α_ s t s).hom ≫ s ◁ ε.hom = (λ_ s).hom ≫ (ρ_ s).inv) :
    𝟙 (s ≫ t ≫ s) ⊗≫ η.inv ▷ s ⊗≫ 𝟙 (s) = 𝟙 (s ≫ t ≫ s) ⊗≫ s ◁ ε.hom ⊗≫ 𝟙 (s) := by
  symm
  calc _ = 𝟙 (s ≫ t ≫ s) ⊗≫ (η.inv ≫ η.hom) ▷ s ⊗≫ s ◁ ε.hom ⊗≫ 𝟙 (s) := by
        rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 (s ≫ t ≫ s) ⊗≫ η.inv ▷ s ⊗≫ (η.hom ▷ s ≫ (α_ s t s).hom ≫ s ◁ ε.hom) ⊗≫ 𝟙 (s) := by
        bicategory
    _ = 𝟙 (s ≫ t ≫ s) ⊗≫ η.inv ▷ s ⊗≫ ((λ_ s).hom ≫ (ρ_ s).inv) ⊗≫ 𝟙 (s) := by
        rw [tri]
    _ = _ := by
        bicategory

end BraidedMonoidalBicategory

end Cattrace
