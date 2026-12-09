import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region5t
import Cattrace.Bicategory.AdjunctionTriangle

/-!
# BRK-A′: the slide across `a•` is the mate of the slide across `a`

Brick for Stage 3 of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand LA, 2026-11-18; CS's word of 12:4xZ through the lead: the `a•`-slides
of the M-path as a MATE lemma, not a second axiom instance). The naturality 2-cell of the braiding at `(U_S, a•_{Y,Z,W})` is the naturality at
`(U_S, a_{Y,Z,W})` inverted and dressed by the adjoint equivalence `a_{Y,Z,W} ⊣ a•_{Y,Z,W}` (`assocUnit`, `assocCounit`) under the two whiskers:
the unit of `a ⊗ U_S ⊣ a• ⊗ U_S` (`whiskerRightEquivUnit (assocUnit Y Z W) S`) inserted behind, the slide `(braidNat (𝟙 S) (assoc Y Z W))⁻¹` on the
middle pair, the counit of `U_S ⊗ a ⊣ U_S ⊗ a•` (`whiskerLeftEquivCounit S (assocCounit Y Z W)`) cancelling in front. With it BRK-A
(`braid_slide_assoc_eq_blocks`) covers both orientations of the associator slides.

Proof (words): the landed fully weak mate lemma `braidNat_inv_eq_vmate_weak` (CyclicShiftSyllepsisMate/Region5t, G1 hand CR): for an adjoint
equivalence `e ⊣ e'` with unit `ηe`, counit `εe` and the left triangle identity, `braidNat (𝟙 Z) e' = vmate (whiskerLeftEquivCounit Z εe)
(whiskerRightEquivUnit ηe Z) (braidNat (𝟙 Z) e)`; its content is the pseudonaturality of `b` at the counit `εe` (`braidNat_natural`), the
composite split through the tensorators (`braidNat_tensorLeftComp_hom`, the N2 content) and `braidNat_id_id_hom` (the identity naturality), read
through `eq_vmate_of_whiskerRight`. Instantiate at `e = a_{Y,Z,W}`, `e' = a•_{Y,Z,W}`, `ηe = assocUnit`, `εe = assocCounit`, whose left triangle
is `((assocEquiv B).app (Y, Z, W)).adj.left_triangle_explicit` (`Cattrace.Bicategory.AdjunctionTriangle`); then `vmate_hom` writes the mate
out as `r⁻¹ ; (e' ⊙ t) ◁ η ; a⁻¹ ; ((a ; e' ◁ n⁻¹ ; a⁻¹ ; ε ▷ s ; l) ▷ y')`, and `bicategory` regroups it into the `⊗≫` chain stated.
Binder `[BraidedMonoidalBicategoryStructWeak B]` (no hexagon, no axiom beyond the pseudonaturality of `b`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- **BRK-A′.** `braidNat (𝟙 S) a•_{Y,Z,W}` is `(braidNat (𝟙 S) a_{Y,Z,W})⁻¹` dressed by the unit of `a ⊗ U_S ⊣ a• ⊗ U_S` behind and the counit of
`U_S ⊗ a ⊣ U_S ⊗ a•` in front. Statement only. -/
theorem braid_slide_assocInv_eq_mate (S Y Z W : B) :
    (braidNat (𝟙 S) (assocInv Y Z W)).hom =
    (𝟙 _ ⊗≫
        ((𝟙 S ⊗ₘ assocInv Y Z W) ≫ braid S ((Y ⊗ Z) ⊗ W)) ◁ (whiskerRightEquivUnit (assocUnit Y Z W) S).hom ⊗≫
        (𝟙 S ⊗ₘ assocInv Y Z W) ◁ ((braidNat (𝟙 S) (assoc Y Z W)).inv ▷ (assocInv Y Z W ⊗ₘ 𝟙 S)) ⊗≫
        (whiskerLeftEquivCounit S (assocCounit Y Z W)).hom ▷ (braid S (Y ⊗ (Z ⊗ W)) ≫ (assocInv Y Z W ⊗ₘ 𝟙 S)) ⊗≫
        𝟙 _ :
        (𝟙 S ⊗ₘ assocInv Y Z W) ≫ braid S ((Y ⊗ Z) ⊗ W) ⟶
          braid S (Y ⊗ (Z ⊗ W)) ≫ (assocInv Y Z W ⊗ₘ 𝟙 S)) := by
  rw [braidNat_inv_eq_vmate_weak S (assocUnit Y Z W) (assocCounit Y Z W)
      ((assocEquiv B).app (Y, Z, W)).adj.left_triangle_explicit, vmate_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
